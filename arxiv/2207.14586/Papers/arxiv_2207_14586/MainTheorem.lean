module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunter Waldron, "Bijective Approaches for
   Schmidt-Type Theorems", arXiv:2207.14586, https://arxiv.org/abs/2207.14586. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Papers.arxiv_2207_14586.GeneratingFunctions

/-!
# Main Three-Variable Generating Function Identity

Proof of the three-variable $(z, s, q)$ Schmidt-type generating function identity for Hunter
Waldron, *Bijective Approaches for Schmidt-Type Theorems* (`arXiv:2207.14586v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2207.14586».fPoly`, `Papers.«arxiv-2207.14586».fPoly_zero`,
  `Papers.«arxiv-2207.14586».fPoly_recurrence`: fixed-first-row series $f_n(q, s)$ and its
  $q$-binomial recurrence in `MvPowerSeries (Fin 2) R`.
- `Papers.«arxiv-2207.14586».mainSeriesOne`,
  `Papers.«arxiv-2207.14586».mainSeriesOne_mul_qPochhammer`,
  `Papers.«arxiv-2207.14586».mainSeriesOne_mul_prod_range`,
  `Papers.«arxiv-2207.14586».mainSeriesOne_mul_tprod`,
  `Papers.«arxiv-2207.14586».mainSeriesOne_eq_invOfUnit`: series $F(s, q, z)$ for $r = 1$,
  functional equation, $N$-fold iteration, and infinite product identity.
- `Papers.«arxiv-2207.14586».mainSeries`, `Papers.«arxiv-2207.14586».summable_mainSeries`,
  `Papers.«arxiv-2207.14586».mainSeries_mul_qPochhammer_sub_one`,
  `Papers.«arxiv-2207.14586».main_theorem_mul_eq_one`,
  `Papers.«arxiv-2207.14586».main_theorem_eq_invOfUnit`: general $(t, r)$ series $F_r(s, q, z)$,
  row-splitting reduction, and main infinite $q$-Pochhammer product identity.
- `Papers.«arxiv-2207.14586».mainSeriesOne_iter_erratum_counterexample`: genuine-carrier
  counterexample for the intermediate $N$-fold iteration upper index in Section 4, eq. (28).

## Source correspondence

- `arXiv:2207.14586v1`, Section 1 (Theorem 1.10, `\label{theorem:main}`) & Section 4
  (`\subsection*{Proof of the main result}`): recurrence for $f_n(q, s)$, functional equation
  and $N$-fold iteration for $F(s, q, z)$, and row-splitting reduction for $F_r(s, q, z)$.

## Formalization notes

- Section 4, eq. (28) (`final_draft.tex`, line 732): iterating $F(s, q, z) = (sqz; s)_t^{-1}
  F(s, q, s^t q z)$ $N$ times is displayed with upper product index $\prod_{n=0}^N$ (having
  $N + 1$ factors) alongside $F(s, q, s^{Nt} q^N z)$, instead of $\prod_{n=0}^{N-1}$. At
  $t = 1, N = 1$, multiplying $F(s, q, z)$ by $\prod_{n=0}^1 (s^{n+1} q^{n+1} z; s)_1$
  disagrees with $F(s, q, sqz)$ at $z^1 s^2 q^2$, witnessed by
  `Papers.«arxiv-2207.14586».mainSeriesOne_iter_erratum_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2207_14586

open scoped BigOperators Finset
open _root_.MvPowerSeries _root_.MvPowerSeries.WithPiTopology

/-! ### Continuity and Cauchy product helpers for `MvPowerSeries` -/

private lemma continuous_subst_of_constantCoeff_zero {σ τ R : Type*} [Finite σ] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {a : σ → _root_.MvPowerSeries τ R}
    (ha0 : ∀ i, constantCoeff (a i) = 0) :
    Continuous (subst a : _root_.MvPowerSeries σ R → _root_.MvPowerSeries τ R) := by
  classical
  cases nonempty_fintype σ; have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  suffices hcoeff : ∀ e : τ →₀ ℕ,
      Continuous (fun g : _root_.MvPowerSeries σ R ↦ coeff e (subst a g)) by
    rw [continuous_iff_continuousAt]; intro f; rw [ContinuousAt, tendsto_iff_coeff_tendsto]
    exact fun e ↦ (hcoeff e).continuousAt
  intro e
  let D : Finset (σ →₀ ℕ) := (Fintype.piFinset fun _ : σ ↦ Finset.range (e.degree + 1)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding
  have hzero : ∀ (g : _root_.MvPowerSeries σ R) (d : σ →₀ ℕ), d ∉ D →
      coeff d g • coeff e (d.prod fun s k ↦ (a s) ^ k) = 0 := fun g d hd ↦ by
    have hnot : ¬ ∀ s : σ, d s < e.degree + 1 := fun hall ↦ hd <| Finset.mem_map.mpr
      ⟨fun s ↦ d s, Fintype.mem_piFinset.mpr fun s ↦ Finset.mem_range.mpr (hall s), by ext; simp⟩
    push Not at hnot; obtain ⟨s, hs⟩ := hnot
    have hs_mem : s ∈ d.support := Finsupp.mem_support_iff.mpr (by omega)
    have hord : ((∑ i ∈ d.support, d i : ℕ) : ℕ∞) ≤ (∏ i ∈ d.support, (a i) ^ (d i)).order := by
      rw [Nat.cast_sum]; refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (le_order_prod _ _)
      have h1 : 1 ≤ (a i).order := one_le_order_iff_constCoeff_eq_zero.mpr (ha0 i)
      calc (d i : ℕ∞) = d i • (1 : ℕ∞) := by simp [nsmul_eq_mul]
        _ ≤ d i • (a i).order := by gcongr
        _ ≤ ((a i) ^ (d i)).order := le_order_pow _
    have hlt : (e.degree : ℕ∞) < (d.prod fun i k ↦ (a i) ^ k).order := by
      rw [Finsupp.prod]
      exact (ENat.natCast_lt_natCast.mpr (lt_of_lt_of_le (by omega)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hs_mem))).trans_le hord
    rw [coeff_of_lt_order hlt, smul_zero]
  have heq : (fun g : _root_.MvPowerSeries σ R ↦ coeff e (subst a g)) =
      fun g ↦ ∑ d ∈ D, coeff d g * coeff e (d.prod fun s k ↦ (a s) ^ k) := by
    ext g; rw [coeff_subst ha g e, finsum_eq_sum_of_support_subset _ (s := D) (fun d hd ↦ ?_)]
    · simp [smul_eq_mul]
    · rw [Finset.mem_coe]; by_contra hnot; exact hd (hzero g d hnot)
  rw [heq]; exact continuous_finsetSum D fun d _ ↦ (continuous_coeff R d).mul continuous_const
private lemma hasSum_subst_of_constantCoeff_zero {α σ τ R : Type*} [Finite σ] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {a : σ → _root_.MvPowerSeries τ R}
    (ha0 : ∀ i, constantCoeff (a i) = 0) {f : α → _root_.MvPowerSeries σ R} (hf : Summable f) :
    HasSum (fun x ↦ subst a (f x)) (subst a (∑' x, f x)) :=
  ((continuous_subst_of_constantCoeff_zero ha0).tendsto _ |>.comp hf.hasSum).congr fun _ ↦ by
    have ha := hasSubst_of_constantCoeff_zero ha0
    simp only [Function.comp_apply, ← substAlgHom_apply ha, map_sum]
private lemma summable_subst_of_constantCoeff_zero {α σ τ R : Type*} [Finite σ] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {a : σ → _root_.MvPowerSeries τ R}
    (ha0 : ∀ i, constantCoeff (a i) = 0) {f : α → _root_.MvPowerSeries σ R} (hf : Summable f) :
    Summable (fun x ↦ subst a (f x)) := ⟨_, hasSum_subst_of_constantCoeff_zero ha0 hf⟩
private lemma subst_tsum_of_constantCoeff_zero {α σ τ R : Type*} [Finite σ] [CommRing R]
    [TopologicalSpace R] [T2Space R] [IsTopologicalRing R] {a : σ → _root_.MvPowerSeries τ R}
    (ha0 : ∀ i, constantCoeff (a i) = 0) {f : α → _root_.MvPowerSeries σ R} (hf : Summable f) :
    subst a (∑' x, f x) = ∑' x, subst a (f x) :=
  (hasSum_subst_of_constantCoeff_zero ha0 hf).tsum_eq.symm
private lemma subst_tprod_of_constantCoeff_zero {σ τ R : Type*} [Finite σ] [CommRing R]
    [TopologicalSpace R] [T2Space R] [IsTopologicalRing R] {a : σ → _root_.MvPowerSeries τ R}
    (ha0 : ∀ i, constantCoeff (a i) = 0) {g : ℕ → _root_.MvPowerSeries σ R}
    (hg : Multipliable g) : subst a (∏' n, g n) = ∏' n, subst a (g n) := by
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  have hp : HasProd (fun n ↦ subst a (g n)) (subst a (∏' n, g n)) :=
    ((continuous_subst_of_constantCoeff_zero ha0).tendsto _ |>.comp hg.hasProd).congr
      fun _ ↦ by simp only [Function.comp_apply, ← substAlgHom_apply ha, map_prod]
  exact hp.tprod_eq.symm
private lemma subst_qBinom_of_constantCoeff_zero {σ τ R : Type*} [Finite σ] [CommRing R]
    {a : σ → _root_.MvPowerSeries τ R} (ha0 : ∀ i, constantCoeff (a i) = 0)
    (q : _root_.MvPowerSeries σ R) (n k : ℕ) :
    subst a (QAnalogue.qBinom q n k) = QAnalogue.qBinom (subst a q) n k := by
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply ha] using
    QAnalogue.map_qBinom (substAlgHom (R := R) ha).toRingHom q n k
private lemma subst_qPochhammer_of_constantCoeff_zero {σ τ R : Type*} [Finite σ] [CommRing R]
    {a : σ → _root_.MvPowerSeries τ R} (ha0 : ∀ i, constantCoeff (a i) = 0)
    (u q : _root_.MvPowerSeries σ R) (n : ℕ) :
    subst a (QAnalogue.qPochhammer u q n) = QAnalogue.qPochhammer (subst a u) (subst a q) n := by
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  simp only [QAnalogue.qPochhammer_def, ← substAlgHom_apply ha, map_prod, map_sub, map_one,
    map_mul, map_pow]
private def prod_add_fiber_equiv {α β σ : Type*} [DecidableEq σ]
    (e₁ : α → σ →₀ ℕ) (e₂ : β → σ →₀ ℕ) (d : σ →₀ ℕ) :
    { p : α × β // e₁ p.1 + e₂ p.2 = d } ≃
      Σ q : Finset.antidiagonal d, { a : α // e₁ a = q.1.1 } × { b : β // e₂ b = q.1.2 } :=
  ⟨fun ⟨⟨a, b⟩, h⟩ ↦ ⟨⟨(e₁ a, e₂ b), Finset.mem_antidiagonal.mpr h⟩, ⟨a, rfl⟩, ⟨b, rfl⟩⟩,
   fun ⟨q, a, b⟩ ↦ ⟨(a.1, b.1), by rw [a.2, b.2, Finset.mem_antidiagonal.mp q.2]⟩,
   fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ ↦ rfl⟩
private lemma finite_prod_add_fiber {α β σ : Type*} {e₁ : α → σ →₀ ℕ} {e₂ : β → σ →₀ ℕ}
    (h₁ : ∀ d, Finite { a // e₁ a = d }) (h₂ : ∀ d, Finite { b // e₂ b = d }) (d : σ →₀ ℕ) :
    Finite { p : α × β // e₁ p.1 + e₂ p.2 = d } := by
  classical
  have : ∀ q : Finset.antidiagonal d,
      Finite ({ a : α // e₁ a = q.1.1 } × { b : β // e₂ b = q.1.2 }) := fun q ↦ by
    have := h₁ q.1.1; have := h₂ q.1.2; infer_instance
  exact Finite.of_equiv _ (prod_add_fiber_equiv e₁ e₂ d).symm
private lemma tsum_monomial_prod_eq_mul {α β σ R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {e₁ : α → σ →₀ ℕ} {e₂ : β → σ →₀ ℕ}
    (h₁ : ∀ d, Finite { a // e₁ a = d }) (h₂ : ∀ d, Finite { b // e₂ b = d }) :
    (∑' p : α × β, monomial (e₁ p.1 + e₂ p.2) (1 : R)) =
      (∑' a : α, monomial (e₁ a) (1 : R)) * (∑' b : β, monomial (e₂ b) (1 : R)) := by
  classical
  ext d; let _ := @Fintype.ofFinite _ (finite_prod_add_fiber h₁ h₂ d)
  rw [MvPowerSeries.coeff_tsum_monomial_of_finite_fiber (finite_prod_add_fiber h₁ h₂)
    (fun _ ↦ (1 : R)) d, coeff_mul]
  let ftypeA := fun x : σ →₀ ℕ ↦ Fintype.ofFinite { a : α // e₁ a = x }
  let ftypeB := fun y : σ →₀ ℕ ↦ Fintype.ofFinite { b : β // e₂ b = y }
  let _ : ∀ q : Finset.antidiagonal d,
      Fintype ({ a : α // e₁ a = q.1.1 } × { b : β // e₂ b = q.1.2 }) :=
    fun q ↦ @instFintypeProd _ _ (ftypeA q.1.1) (ftypeB q.1.2)
  rw [Fintype.sum_equiv (prod_add_fiber_equiv e₁ e₂ d) _ (fun _ ↦ (1 : R)) (fun _ ↦ rfl),
    Fintype.sum_sigma, ← Finset.sum_coe_sort (Finset.antidiagonal d)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let _ := ftypeA q.1.1; let _ := ftypeB q.1.2
  rw [MvPowerSeries.coeff_tsum_monomial_of_finite_fiber h₁ (fun _ ↦ (1 : R)) q.1.1,
    MvPowerSeries.coeff_tsum_monomial_of_finite_fiber h₂ (fun _ ↦ (1 : R)) q.1.2]
  change (∑ _p : { a : α // e₁ a = q.1.1 } × { b : β // e₂ b = q.1.2 }, (1 : R)) = _
  rw [Fintype.sum_prod_type]; simp
private lemma summable_of_coeff_zero_gt {σ R : Type*} [CommSemiring R] [TopologicalSpace R]
    {A : ℕ → _root_.MvPowerSeries σ R} (i : σ)
    (hA : ∀ (e : σ →₀ ℕ) (n : ℕ), e i < n → coeff e (A n) = 0) : Summable A := by
  rw [summable_iff_summable_coeff]; intro e
  refine summable_of_hasFiniteSupport <| (Set.finite_Iic (e i)).subset fun n hn ↦ ?_
  rw [Set.mem_Iic]; by_contra! hgt; exact hn (hA e n hgt)
private lemma coeff_tsum_eq_sum_range_of_coeff_zero_gt {σ R : Type*} [CommSemiring R]
    [TopologicalSpace R] [T2Space R] {A : ℕ → _root_.MvPowerSeries σ R} (i : σ)
    (hA : ∀ (e : σ →₀ ℕ) (n : ℕ), e i < n → coeff e (A n) = 0)
    (e : σ →₀ ℕ) {M : ℕ} (hM : e i < M) :
    coeff e (∑' n, A n) = ∑ n ∈ Finset.range M, coeff e (A n) := by
  rw [← ((summable_of_coeff_zero_gt i hA).hasSum.map (coeff e) (continuous_coeff R e)).tsum_eq]
  exact tsum_eq_sum fun n hn ↦ hA e n (hM.trans_le (not_lt.mp (Finset.mem_range.not.mp hn)))
private lemma coeff_mul_congr_of_le {σ R : Type*} [CommSemiring R]
    {f₁ f₂ g₁ g₂ : _root_.MvPowerSeries σ R} {d : σ →₀ ℕ}
    (hf : ∀ e ≤ d, coeff e f₁ = coeff e f₂) (hg : ∀ e ≤ d, coeff e g₁ = coeff e g₂) :
    coeff d (f₁ * g₁) = coeff d (f₂ * g₂) := by
  classical
  rw [coeff_mul, coeff_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hle := (Finset.mem_antidiagonal.mp hp).le
  rw [hf p.1 ((le_add_right le_rfl).trans hle), hg p.2 ((le_add_left le_rfl).trans hle)]
private lemma coeff_tprod_eq_range_of_lt {σ R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {g : ℕ → _root_.MvPowerSeries σ R} (i : σ)
    (hg : ∀ (e : σ →₀ ℕ) (n : ℕ), e i < n → coeff e (g n - 1) = 0)
    {d e : σ →₀ ℕ} (he : e ≤ d) {K : ℕ} (hK : d i < K) :
    coeff e (∏' n, g n) = coeff e (∏ n ∈ Finset.range K, g n) :=
  MvPowerSeries.coeff_tprod_of_coeff_eventually_zero
    (fun e' ↦ ⟨e' i + 1, fun _ hn ↦ hg e' _ (by omega)⟩) (K := K)
    fun e' he' n hn ↦ hg e' n (by have := (he'.trans he) i; omega)
private lemma tsum_cauchy_of_coeff_zero_gt {σ R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {A B : ℕ → _root_.MvPowerSeries σ R} (i : σ)
    (hA : ∀ (e : σ →₀ ℕ) (n : ℕ), e i < n → coeff e (A n) = 0)
    (hB : ∀ (e : σ →₀ ℕ) (n : ℕ), e i < n → coeff e (B n) = 0) :
    (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), A k * B (n - k)) =
      (∑' k : ℕ, A k) * (∑' m : ℕ, B m) := by
  classical
  have hAB : ∀ (e : σ →₀ ℕ) (k m : ℕ), e i < k + m → coeff e (A k * B m) = 0 := fun e k m h ↦ by
    rw [coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum : p.1 i + p.2 i = e i := by rw [← Finsupp.add_apply, Finset.mem_antidiagonal.mp hp]
    rcases lt_or_ge (p.1 i) k with h1 | h1 <;> [rw [hA p.1 k h1, zero_mul];
      rw [hB p.2 m (by omega), mul_zero]]
  have hC : ∀ (e : σ →₀ ℕ) (n : ℕ), e i < n →
      coeff e (∑ k ∈ Finset.range (n + 1), A k * B (n - k)) = 0 := fun e n hn ↦ by
    rw [map_sum]
    exact Finset.sum_eq_zero fun k hk ↦ hAB e k (n - k) (by have := Finset.mem_range.mp hk; omega)
  ext d; let K := d i
  rw [coeff_tsum_eq_sum_range_of_coeff_zero_gt i hC d (M := 2 * K + 1) (by omega),
    coeff_mul_congr_of_le (f₂ := ∑ k ∈ Finset.range (K + 1), A k)
      (g₂ := ∑ m ∈ Finset.range (K + 1), B m)
      (fun e he ↦ by rw [coeff_tsum_eq_sum_range_of_coeff_zero_gt i hA e (M := K + 1)
        (by have := he i; omega), map_sum])
      (fun e he ↦ by rw [coeff_tsum_eq_sum_range_of_coeff_zero_gt i hB e (M := K + 1)
        (by have := he i; omega), map_sum]),
    Finset.sum_mul_sum, map_sum]; simp_rw [map_sum]
  let S₂ : Finset (Σ n : ℕ, ℕ) := (Finset.range (2 * K + 1)).sigma fun n ↦ Finset.range (n + 1)
  rw [← Finset.sum_sigma (Finset.range (2 * K + 1)) (fun n ↦ Finset.range (n + 1))
      (fun x ↦ coeff d (A x.2 * B (x.1 - x.2))),
    ← Finset.sum_product' (Finset.range (K + 1)) (Finset.range (K + 1))
      (fun k m ↦ coeff d (A k * B m)),
    ← (Finset.sum_image (f := fun y : ℕ × ℕ ↦ coeff d (A y.1 * B y.2)) (s := S₂)
      (g := fun x ↦ (x.2, x.1 - x.2)) fun ⟨n₁, k₁⟩ h₁ ⟨n₂, k₂⟩ h₂ heq ↦ by
        simp only [Finset.mem_coe, S₂, Finset.mem_sigma, Finset.mem_range] at h₁ h₂
        dsimp only at heq; simp only [Prod.mk.injEq] at heq
        exact Sigma.ext (by dsimp only; omega) (heq_of_eq heq.1))]
  symm; refine Finset.sum_subset (fun y hy ↦ ?_) (fun y hy hnot ↦ ?_)
  · simp only [Finset.mem_product, Finset.mem_range] at hy; rw [Finset.mem_image]
    exact ⟨⟨y.1 + y.2, y.1⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩,
      Prod.ext rfl (by dsimp only; omega)⟩
  · rw [Finset.mem_image] at hy; obtain ⟨⟨n, k⟩, hnk, rfl⟩ := hy
    simp only [S₂, Finset.mem_sigma, Finset.mem_range] at hnk
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hnot
    exact hAB d k (n - k) (by omega)
private lemma coeff_mul_X_pow_eq_zero_of_lt {σ R : Type*} [CommSemiring R]
    (g : _root_.MvPowerSeries σ R) (i : σ) {e : σ →₀ ℕ} {k : ℕ} (hk : e i < k) :
    coeff e (g * (X i) ^ k) = 0 := by
  classical
  rw [coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp2 : p.2 i ≤ e i := by
    have : p.1 i + p.2 i = e i := by rw [← Finsupp.add_apply, Finset.mem_antidiagonal.mp hp]
    omega
  rw [X_pow_eq, coeff_monomial, ite_eq_right_iff.mpr, mul_zero]
  intro heq; rw [heq] at hp2; simp at hp2; omega

/-! ### Part 1: Recurrence and functional equation for `r = 1` -/

/-- Fixed-first-row generating series $f_n(q, s)$ in `MvPowerSeries (Fin 2) R` with `s = X 0` and
`q = X 1`. -/
noncomputable def fPoly {R : Type*} [CommRing R] [TopologicalSpace R] (t n : ℕ) :
    _root_.MvPowerSeries (Fin 2) R :=
  ∑' lam : { lam : _root_.YoungDiagram // lam.rowLen 0 = n },
    (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.card *
      (X 1) ^ YoungDiagram.schmidtWeight t 1 lam.1
/-- Explicit series expansion of `fPoly`. -/
theorem fPoly_def {R : Type*} [CommRing R] [TopologicalSpace R] (t n : ℕ) :
    fPoly (R := R) t n = ∑' lam : { lam : _root_.YoungDiagram // lam.rowLen 0 = n },
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.card *
        (X 1) ^ YoungDiagram.schmidtWeight t 1 lam.1 := rfl
private lemma finite_fiber_of_card_le {α σ : Type*} {φ : α → _root_.YoungDiagram}
    (hφ : Function.Injective φ) {e : α → σ →₀ ℕ} (i : σ) (hle : ∀ x, (φ x).card ≤ e x i)
    (d : σ →₀ ℕ) : Finite { x : α // e x = d } := by
  have := YoungDiagram.finite_card_le (d i)
  exact Finite.of_injective
    (fun x : { x : α // e x = d } ↦ (⟨φ x.1, (hle x.1).trans_eq
      (congrArg (fun f : σ →₀ ℕ ↦ f i) x.2)⟩ : { μ // μ.card ≤ d i }))
    fun _ _ h ↦ Subtype.ext (hφ (congrArg Subtype.val h))
private lemma finite_fPoly_fiber (t n : ℕ) (d : Fin 2 →₀ ℕ) :
    Finite { lam : { lam : _root_.YoungDiagram // lam.rowLen 0 = n } //
      Finsupp.single 0 lam.1.card + Finsupp.single 1 (YoungDiagram.schmidtWeight t 1 lam.1) = d } :=
  finite_fiber_of_card_le Subtype.val_injective 0 (fun _ ↦ by simp) d
private lemma summable_fPoly {R : Type*} [CommRing R] [TopologicalSpace R] (t n : ℕ) :
    Summable fun lam : { lam : _root_.YoungDiagram // lam.rowLen 0 = n } ↦
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.card *
        (X 1) ^ YoungDiagram.schmidtWeight t 1 lam.1 :=
  (MvPowerSeries.summable_monomial_of_finite_fiber (finite_fPoly_fiber t n)
    (fun _ ↦ (1 : R))).congr fun _ ↦ by simp [X_pow_eq, monomial_mul_monomial]

/-- At first-row length `0`, `fPoly t 0 = 1`. -/
@[simp] theorem fPoly_zero {R : Type*} [CommRing R] [TopologicalSpace R] (t : ℕ) :
    fPoly (R := R) t 0 = 1 := by
  rw [fPoly_def, tsum_eq_single ⟨⊥, by simp⟩ fun ⟨lam, h0⟩ hne ↦ absurd (Subtype.ext <|
    _root_.YoungDiagram.rowLen_injective <| funext fun i ↦ (_root_.YoungDiagram.rowLen_bot i).symm ▸
      Nat.eq_zero_of_le_zero ((lam.rowLen_anti 0 i (Nat.zero_le i)).trans_eq h0)) hne]
  have hbot_card : (⊥ : _root_.YoungDiagram).card = 0 := by simp [_root_.YoungDiagram.card]
  simp [hbot_card]

private def rowLenZeroEquivSigmaRowLenT (t n : ℕ) :
    { lam : _root_.YoungDiagram // lam.rowLen 0 = n } ≃ Σ k : Fin (n + 1),
      { lam : _root_.YoungDiagram // lam.rowLen 0 = n ∧ lam.rowLen t = k.1 } :=
  ⟨fun lam ↦ ⟨⟨lam.1.rowLen t, Nat.lt_succ_of_le
    ((lam.1.rowLen_anti 0 t (Nat.zero_le t)).trans_eq lam.2)⟩, ⟨lam.1, lam.2, rfl⟩⟩,
   fun p ↦ ⟨p.2.1, p.2.2.1⟩, fun _ ↦ rfl,
   fun ⟨⟨_, _⟩, ⟨_, _, ht'⟩⟩ ↦ by dsimp only at ht' ⊢; subst ht'; rfl⟩
private def rowLenZeroAndTEquivRectProd {t n k : ℕ} (ht : 1 ≤ t) (hk : k ≤ n) :
    { lam : _root_.YoungDiagram // lam.rowLen 0 = n ∧ lam.rowLen t = k } ≃
      { μ : _root_.YoungDiagram // μ.rowLen 0 ≤ n - k ∧ μ.colLen 0 ≤ t - 1 } ×
        { τ : _root_.YoungDiagram // τ.rowLen 0 = k } :=
  have hν0 : ∀ lam : { lam : _root_.YoungDiagram // lam.rowLen 0 = n ∧ lam.rowLen t = k },
      (YoungDiagram.splitAtRowEquiv t k ⟨lam.1, lam.2.2⟩).1.1.rowLen 0 = n - k := fun lam ↦ by
    have h0 := YoungDiagram.rowLen_zero_splitAtRowEquiv (R := t) (n := k) ⟨lam.1, lam.2.2⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)] at h0
    have := lam.2.1; change lam.1.rowLen 0 = _ + k at h0; omega
  { toFun lam :=
      let p := YoungDiagram.splitAtRowEquiv t k ⟨lam.1, lam.2.2⟩
      (⟨p.1.1.eraseFirstRow, by rw [_root_.YoungDiagram.rowLen_eraseFirstRow]; exact
        (p.1.1.rowLen_anti 0 1 (Nat.zero_le 1)).trans_eq (hν0 lam),
        by rw [_root_.YoungDiagram.colLen_eraseFirstRow]; have := p.1.2; omega⟩, p.2)
    invFun q :=
      let ν : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ t } := ⟨q.1.1.insertRow (n - k), by
        rw [_root_.YoungDiagram.colLen_insertRow]; split_ifs <;> have := q.1.2.2 <;> omega⟩
      let lam := (YoungDiagram.splitAtRowEquiv t k).symm (ν, q.2)
      ⟨lam.1, by
        rw [YoungDiagram.rowLen_splitAtRowEquiv_symm_lt (ν, q.2) ht]
        change (q.1.1.insertRow (n - k)).rowLen 0 + k = n
        rw [_root_.YoungDiagram.rowLen_insertRow_zero_of_le q.1.2.1]; omega, lam.2⟩
    left_inv lam := by
      apply Subtype.ext; dsimp only
      let p := YoungDiagram.splitAtRowEquiv t k ⟨lam.1, lam.2.2⟩
      have hins : p.1.1.eraseFirstRow.insertRow (n - k) = p.1.1 := by
        rw [← hν0 lam]; exact _root_.YoungDiagram.insertRow_eraseFirstRow p.1.1
      have hpair : (⟨p.1.1.eraseFirstRow.insertRow (n - k), by rw [hins]; exact p.1.2⟩, p.2) = p :=
        Prod.ext (Subtype.ext hins) rfl
      exact congrArg (Subtype.val : { ν : _root_.YoungDiagram // ν.rowLen t = k } → _)
        (congrArg (YoungDiagram.splitAtRowEquiv t k).symm hpair |>.trans
          ((YoungDiagram.splitAtRowEquiv t k).symm_apply_apply ⟨lam.1, lam.2.2⟩))
    right_inv := fun ⟨μ, τ⟩ ↦ by
      let ν : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ t } := ⟨μ.1.insertRow (n - k), by
        rw [_root_.YoungDiagram.colLen_insertRow]; split_ifs <;> have := μ.2.2 <;> omega⟩
      have happ := (YoungDiagram.splitAtRowEquiv t k).apply_symm_apply (ν, τ)
      ext1
      · ext1; change (YoungDiagram.splitAtRowEquiv t k
          ((YoungDiagram.splitAtRowEquiv t k).symm (ν, τ))).1.1.eraseFirstRow = μ.1
        rw [happ]; exact _root_.YoungDiagram.eraseFirstRow_insertRow_of_rowLen_zero_le μ.2.1
      · change (YoungDiagram.splitAtRowEquiv t k
          ((YoungDiagram.splitAtRowEquiv t k).symm (ν, τ))).2 = τ; rw [happ] }

/-- Recurrence for $f_n(q, s)$: for `1 ≤ t` and `n : ℕ`, decomposing diagrams with
`lam.rowLen 0 = n` by `k = lam.rowLen t ≤ n` expresses `fPoly t n` in terms of `fPoly t k` and
$q$-binomial coefficients. -/
theorem fPoly_recurrence {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    fPoly (R := R) t n = (X 1 * X 0) ^ n * ∑ k ∈ Finset.range (n + 1),
      (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ (k * (t - 1)) *
        QAnalogue.qBinom (X 0) (n - k + t - 1) (t - 1) * fPoly t k := by
  let g : { lam : _root_.YoungDiagram // lam.rowLen 0 = n } → _root_.MvPowerSeries (Fin 2) R :=
    fun lam ↦ (X 0) ^ lam.1.card * (X 1) ^ YoungDiagram.schmidtWeight t 1 lam.1
  have hsumm' := ((rowLenZeroEquivSigmaRowLenT t n).symm.summable_iff).mpr
    (summable_fPoly (R := R) t n)
  have hfib : ∀ k : Fin (n + 1),
      Summable fun lam : { lam : _root_.YoungDiagram // lam.rowLen 0 = n ∧ lam.rowLen t = k.1 } ↦
        (g ∘ (rowLenZeroEquivSigmaRowLenT t n).symm) ⟨k, lam⟩ := fun k ↦
    (MvPowerSeries.summable_monomial_of_finite_fiber
      (finite_fiber_of_card_le (φ := Subtype.val) Subtype.val_injective
        (e := fun lam : { lam : _root_.YoungDiagram // lam.rowLen 0 = n ∧ lam.rowLen t = k.1 } ↦
          Finsupp.single (0 : Fin 2) lam.1.card +
            Finsupp.single 1 (YoungDiagram.schmidtWeight t 1 lam.1)) 0 (fun _ ↦ by simp))
      (fun _ ↦ (1 : R))).congr fun lam ↦ by
        change monomial _ _ = (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.card *
          (X 1) ^ YoungDiagram.schmidtWeight t 1 lam.1; simp [X_pow_eq, monomial_mul_monomial]
  rw [fPoly_def, ← (rowLenZeroEquivSigmaRowLenT t n).symm.tsum_eq]
  change ∑' c, (g ∘ (rowLenZeroEquivSigmaRowLenT t n).symm) c = _
  rw [Summable.tsum_sigma' hfib hsumm', tsum_fintype, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨k, hk_lt⟩ _ ↦ ?_
  have hk : k ≤ n := Nat.lt_succ_iff.mp hk_lt
  let Rect := { μ : _root_.YoungDiagram // μ.rowLen 0 ≤ n - k ∧ μ.colLen 0 ≤ t - 1 }
  let Tail := { τ : _root_.YoungDiagram // τ.rowLen 0 = k }
  let eR : Rect → Fin 2 →₀ ℕ := fun μ ↦ Finsupp.single 0 μ.1.card
  let eT : Tail → Fin 2 →₀ ℕ := fun τ ↦
    Finsupp.single 0 τ.1.card + Finsupp.single 1 (YoungDiagram.schmidtWeight t 1 τ.1)
  rw [← (rowLenZeroAndTEquivRectProd ht hk).symm.tsum_eq]
  have hterm : ∀ q : Rect × Tail, (g ∘ (rowLenZeroEquivSigmaRowLenT t n).symm)
      ⟨⟨k, hk_lt⟩, (rowLenZeroAndTEquivRectProd ht hk).symm q⟩ =
      (X 1 * X 0) ^ n * (X 0) ^ (k * (t - 1)) * monomial (eR q.1 + eT q.2) (1 : R) :=
    fun ⟨μ, τ⟩ ↦ by
      let ν : { ν : _root_.YoungDiagram // ν.colLen 0 ≤ t } := ⟨μ.1.insertRow (n - k), by
        rw [_root_.YoungDiagram.colLen_insertRow]; split_ifs <;> have := μ.2.2 <;> omega⟩
      let lam := (YoungDiagram.splitAtRowEquiv t k).symm (ν, τ)
      have hsplit := (YoungDiagram.splitAtRowEquiv t k).apply_symm_apply (ν, τ)
      have hcard_lam : lam.1.card = n + k * (t - 1) + μ.1.card + τ.1.card := by
        have hc := YoungDiagram.card_splitAtRowEquiv lam; rw [hsplit] at hc; dsimp only at hc
        have h1 := _root_.YoungDiagram.card_eraseFirstRow_add_rowLen_zero ν.1
        rw [_root_.YoungDiagram.eraseFirstRow_insertRow_of_rowLen_zero_le μ.2.1,
          _root_.YoungDiagram.rowLen_insertRow_zero_of_le μ.2.1] at h1
        have : t * k = k + k * (t - 1) := by
          conv_lhs => rw [show t = 1 + (t - 1) from by omega, Nat.add_mul, one_mul, Nat.mul_comm]
        omega
      have hsch :
          YoungDiagram.schmidtWeight t 1 lam.1 = n + YoungDiagram.schmidtWeight t 1 τ.1 := by
        rw [YoungDiagram.schmidtWeight_one_eq_rowLen_zero_add ht lam.1,
          YoungDiagram.rowLen_splitAtRowEquiv_symm_lt (ν, τ) ht,
          ← YoungDiagram.splitAtRowEquiv_snd_eq_dropRows lam, hsplit]; dsimp only
        dsimp only [ν]
        have := _root_.YoungDiagram.rowLen_insertRow_zero_of_le μ.2.1; omega
      change (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ lam.1.card *
        (X 1) ^ YoungDiagram.schmidtWeight t 1 lam.1 = _
      rw [hcard_lam, hsch]; simp only [mul_pow, X_pow_eq, monomial_mul_monomial, one_mul]
      exact congrArg (monomial · (1 : R)) (Finsupp.ext fun i ↦ by
        fin_cases i <;> simp [eR, eT, add_assoc, add_left_comm, add_comm])
  simp_rw [hterm]
  have hprod_sum : Summable (fun q : Rect × Tail ↦ monomial (eR q.1 + eT q.2) (1 : R)) :=
    MvPowerSeries.summable_monomial_of_finite_fiber
      (finite_prod_add_fiber (fun _ ↦ Finite.of_fintype _) (finite_fPoly_fiber t k)) _
  rw [Summable.tsum_mul_left
      ((X 1 * X 0 : _root_.MvPowerSeries (Fin 2) R) ^ n * (X 0) ^ (k * (t - 1))) hprod_sum,
    tsum_monomial_prod_eq_mul (fun _ ↦ Finite.of_fintype _) (finite_fPoly_fiber t k),
    tsum_fintype, show (∑ μ : Rect, monomial (eR μ) (1 : R)) =
        QAnalogue.qBinom (X 0) (n - k + t - 1) (t - 1) from by
      simp_rw [eR, ← X_pow_eq]; rw [MvPowerSeries.sum_rect_eq_qBinom (n - k) (t - 1) (X 0),
        show n - k + (t - 1) = n - k + t - 1 from by omega],
    show (∑' τ : Tail, monomial (eT τ) (1 : R)) = fPoly t k from by
      rw [fPoly_def]; exact tsum_congr fun _ ↦ by simp [eT, X_pow_eq, monomial_mul_monomial]]
  ring

/-- Three-variable generating series $F_r(s, q, z)$ in `MvPowerSeries (Fin 3) R` with `z = X 0`,
`s = X 1`, and `q = X 2`. -/
noncomputable def mainSeries {R : Type*} [CommRing R] [TopologicalSpace R] (t r : ℕ) :
    _root_.MvPowerSeries (Fin 3) R :=
  ∑' lam : _root_.YoungDiagram, (X 0 : _root_.MvPowerSeries (Fin 3) R) ^ lam.rowLen 0 *
    (X 1) ^ lam.card * (X 2) ^ YoungDiagram.schmidtWeight t r lam
/-- Explicit series expansion of `mainSeries`. -/
theorem mainSeries_def {R : Type*} [CommRing R] [TopologicalSpace R] (t r : ℕ) :
    mainSeries (R := R) t r = ∑' lam : _root_.YoungDiagram,
      (X 0 : _root_.MvPowerSeries (Fin 3) R) ^ lam.rowLen 0 *
        (X 1) ^ lam.card * (X 2) ^ YoungDiagram.schmidtWeight t r lam := rfl
/-- Three-variable generating series $F(s, q, z) = F_1(s, q, z)$ in `MvPowerSeries (Fin 3) R` with
`z = X 0`, `s = X 1`, and `q = X 2`. -/
noncomputable def mainSeriesOne {R : Type*} [CommRing R] [TopologicalSpace R] (t : ℕ) :
    _root_.MvPowerSeries (Fin 3) R :=
  ∑' lam : _root_.YoungDiagram, (X 0 : _root_.MvPowerSeries (Fin 3) R) ^ lam.rowLen 0 *
    (X 1) ^ lam.card * (X 2) ^ YoungDiagram.schmidtWeight t 1 lam
/-- Explicit series expansion of `mainSeriesOne`. -/
theorem mainSeriesOne_def {R : Type*} [CommRing R] [TopologicalSpace R] (t : ℕ) :
    mainSeriesOne (R := R) t = ∑' lam : _root_.YoungDiagram,
      (X 0 : _root_.MvPowerSeries (Fin 3) R) ^ lam.rowLen 0 *
        (X 1) ^ lam.card * (X 2) ^ YoungDiagram.schmidtWeight t 1 lam := rfl
/-- At `r = 1`, `mainSeries t 1` agrees with `mainSeriesOne t`. -/
@[simp] theorem mainSeries_one {R : Type*} [CommRing R] [TopologicalSpace R] (t : ℕ) :
    mainSeries (R := R) t 1 = mainSeriesOne t := rfl
/-- Summability of the defining series of `mainSeries t r`. -/
theorem summable_mainSeries {R : Type*} [CommRing R] [TopologicalSpace R] (t r : ℕ) :
    Summable fun lam : _root_.YoungDiagram ↦
      (X 0 : _root_.MvPowerSeries (Fin 3) R) ^ lam.rowLen 0 *
        (X 1) ^ lam.card * (X 2) ^ YoungDiagram.schmidtWeight t r lam :=
  (MvPowerSeries.summable_monomial_of_finite_fiber (finite_fiber_of_card_le Function.injective_id
    (e := fun lam : _root_.YoungDiagram ↦ Finsupp.single (0 : Fin 3) (lam.rowLen 0) +
      Finsupp.single 1 lam.card + Finsupp.single 2 (YoungDiagram.schmidtWeight t r lam))
    1 (fun _ ↦ by simp)) (fun _ ↦ (1 : R))).congr fun _ ↦ by simp [X_pow_eq, monomial_mul_monomial]
private def youngDiagramEquivSigmaRowLenZero :
    _root_.YoungDiagram ≃ Σ n : ℕ, { lam : _root_.YoungDiagram // lam.rowLen 0 = n } :=
  ⟨fun lam ↦ ⟨lam.rowLen 0, ⟨lam, rfl⟩⟩, fun p ↦ p.2.1, fun _ ↦ rfl,
    fun ⟨_, ⟨_, h⟩⟩ ↦ by subst h; rfl⟩

/-- Decomposition $F(s, q, z) = \sum_{n=0}^\infty f_n(q, s) z^n$ in `MvPowerSeries (Fin 3) R`. -/
theorem mainSeriesOne_eq_tsum_fPoly {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] (t : ℕ) :
    mainSeriesOne (R := R) t = ∑' n : ℕ,
      subst ![(X 1 : _root_.MvPowerSeries (Fin 3) R), X 2] (fPoly (R := R) t n) *
        (X 0 : _root_.MvPowerSeries (Fin 3) R) ^ n := by
  let ψ : Fin 2 → _root_.MvPowerSeries (Fin 3) R := ![X 1, X 2]
  have h0 : ∀ i : Fin 2, constantCoeff (ψ i) = 0 := fun i ↦ by fin_cases i <;> simp [ψ]
  have ha : HasSubst ψ := hasSubst_of_constantCoeff_zero h0
  let g : _root_.YoungDiagram → _root_.MvPowerSeries (Fin 3) R := fun lam ↦
    (X 0) ^ lam.rowLen 0 * (X 1) ^ lam.card * (X 2) ^ YoungDiagram.schmidtWeight t 1 lam
  have hsumm' := (youngDiagramEquivSigmaRowLenZero.symm.summable_iff).mpr
    (summable_mainSeries (R := R) t 1)
  have hfib : ∀ n : ℕ, Summable fun lam : { lam : _root_.YoungDiagram // lam.rowLen 0 = n } ↦
      (g ∘ youngDiagramEquivSigmaRowLenZero.symm) ⟨n, lam⟩ := fun n ↦
    (MvPowerSeries.summable_monomial_of_finite_fiber
      (finite_fiber_of_card_le Subtype.val_injective
        (e := fun lam : { lam : _root_.YoungDiagram // lam.rowLen 0 = n } ↦
          Finsupp.single (0 : Fin 3) (lam.1.rowLen 0) + Finsupp.single 1 lam.1.card +
            Finsupp.single 2 (YoungDiagram.schmidtWeight t 1 lam.1)) 1 (fun _ ↦ by simp))
      (fun _ ↦ (1 : R))).congr fun lam ↦ by
        change monomial _ _ = (X 0 : _root_.MvPowerSeries (Fin 3) R) ^ lam.1.rowLen 0 *
          (X 1) ^ lam.1.card * (X 2) ^ YoungDiagram.schmidtWeight t 1 lam.1
        simp [X_pow_eq, monomial_mul_monomial]
  rw [mainSeriesOne_def, ← youngDiagramEquivSigmaRowLenZero.symm.tsum_eq]
  change ∑' c, (g ∘ youngDiagramEquivSigmaRowLenZero.symm) c = _
  rw [Summable.tsum_sigma' hfib hsumm']; refine tsum_congr fun n ↦ ?_
  change (∑' lam : { lam : _root_.YoungDiagram // lam.rowLen 0 = n },
      (g ∘ youngDiagramEquivSigmaRowLenZero.symm) ⟨n, lam⟩) = subst ψ (fPoly (R := R) t n) * X 0 ^ n
  rw [fPoly_def, subst_tsum_of_constantCoeff_zero h0 (summable_fPoly t n),
    ← (summable_subst_of_constantCoeff_zero h0 (summable_fPoly (R := R) t n)).tsum_mul_right
      ((X 0 : _root_.MvPowerSeries (Fin 3) R) ^ n)]; refine tsum_congr fun lam ↦ ?_
  change (X 0 : _root_.MvPowerSeries (Fin 3) R) ^ lam.1.rowLen 0 *
    (X 1) ^ lam.1.card * (X 2) ^ YoungDiagram.schmidtWeight t 1 lam.1 = _
  rw [lam.2, subst_mul ha, subst_pow ha, subst_pow ha, subst_X ha, subst_X ha]
  simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Functional equation for $F(s, q, z)$: for `1 ≤ t`,
`F(s, q, z) * (s q z; s)_t = F(s, q, s^t q z)`. -/
theorem mainSeriesOne_mul_qPochhammer {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] {t : ℕ} (ht : 1 ≤ t) :
    mainSeriesOne (R := R) t * QAnalogue.qPochhammer (X 1 * X 2 * X 0) (X 1) t =
      subst ![(X 1 : _root_.MvPowerSeries (Fin 3) R) ^ t * X 2 * X 0, X 1, X 2]
        (mainSeriesOne (R := R) t) := by
  let ψ : Fin 2 → _root_.MvPowerSeries (Fin 3) R := ![X 1, X 2]
  have h0_2 : ∀ i : Fin 2, constantCoeff (ψ i) = 0 := fun i ↦ by fin_cases i <;> simp [ψ]
  have ha2 : HasSubst ψ := hasSubst_of_constantCoeff_zero h0_2
  let φ : Fin 3 → _root_.MvPowerSeries (Fin 3) R := ![X 1 ^ t * X 2 * X 0, X 1, X 2]
  have h0_φ : ∀ i : Fin 3, constantCoeff (φ i) = 0 := fun i ↦ by fin_cases i <;> simp [φ]
  have haφ : HasSubst φ := hasSubst_of_constantCoeff_zero h0_φ
  let u : _root_.MvPowerSeries (Fin 3) R := X 1 * X 2 * X 0
  let A : ℕ → _root_.MvPowerSeries (Fin 3) R := fun k ↦
    (X 1) ^ (k * (t - 1)) * subst ψ (fPoly (R := R) t k) * u ^ k
  let B : ℕ → _root_.MvPowerSeries (Fin 3) R := fun m ↦
    QAnalogue.qBinom (X 1) (m + t - 1) (t - 1) * u ^ m
  have hA0 : ∀ (e : Fin 3 →₀ ℕ) (k : ℕ), e 0 < k → coeff e (A k) = 0 := fun e k hk ↦ by
    rw [show A k = ((X 1) ^ (k * (t - 1)) * subst ψ (fPoly (R := R) t k) * (X 1 * X 2) ^ k) *
      (X 0) ^ k from by dsimp [A, u]; rw [mul_pow]; ring]
    exact coeff_mul_X_pow_eq_zero_of_lt _ 0 hk
  have hB0 : ∀ (e : Fin 3 →₀ ℕ) (m : ℕ), e 0 < m → coeff e (B m) = 0 := fun e m hm ↦ by
    rw [show B m = (QAnalogue.qBinom (X 1) (m + t - 1) (t - 1) * (X 1 * X 2) ^ m) *
      (X 0) ^ m from by dsimp [B, u]; rw [mul_pow]; ring]
    exact coeff_mul_X_pow_eq_zero_of_lt _ 0 hm
  have hcauchy : mainSeriesOne (R := R) t = (∑' k, A k) * (∑' m, B m) := by
    rw [mainSeriesOne_eq_tsum_fPoly t, ← tsum_cauchy_of_coeff_zero_gt 0 hA0 hB0]
    refine tsum_congr fun n ↦ ?_
    change subst ψ (fPoly (R := R) t n) * (X 0) ^ n = _
    rw [fPoly_recurrence ht n, subst_mul ha2, subst_pow ha2, subst_mul ha2, subst_X ha2,
      subst_X ha2]; simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsum_sub : subst ψ (∑ k ∈ Finset.range (n + 1),
          (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ (k * (t - 1)) *
            QAnalogue.qBinom (X 0) (n - k + t - 1) (t - 1) * fPoly (R := R) t k) =
        ∑ k ∈ Finset.range (n + 1), (X 1 : _root_.MvPowerSeries (Fin 3) R) ^ (k * (t - 1)) *
          QAnalogue.qBinom (X 1) (n - k + t - 1) (t - 1) * subst ψ (fPoly (R := R) t k) := by
      simp only [← substAlgHom_apply ha2, map_sum, map_mul, map_pow]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [ψ, substAlgHom_apply ha2, subst_X ha2, subst_qBinom_of_constantCoeff_zero h0_2]
    rw [hsum_sub, mul_right_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hu_split : (X 2 * X 1 : _root_.MvPowerSeries (Fin 3) R) ^ n * (X 0) ^ n =
        u ^ k * u ^ (n - k) := by
      rw [← pow_add, show k + (n - k) = n from by omega]; dsimp [u]; rw [mul_pow, mul_pow]; ring
    dsimp [A, B]; rw [hu_split]; ring
  have hA_eq : (∑' k, A k) = subst φ (mainSeriesOne (R := R) t) := by
    rw [mainSeriesOne_eq_tsum_fPoly t]
    have hterm_summ : Summable fun k : ℕ ↦
        subst ψ (fPoly (R := R) t k) * (X 0 : _root_.MvPowerSeries (Fin 3) R) ^ k :=
      summable_of_coeff_zero_gt 0 fun _ _ hk ↦ coeff_mul_X_pow_eq_zero_of_lt _ 0 hk
    change (∑' k, A k) = subst φ (∑' k, subst ψ (fPoly (R := R) t k) * (X 0) ^ k)
    rw [subst_tsum_of_constantCoeff_zero h0_φ hterm_summ]; refine tsum_congr fun k ↦ ?_
    have hψφ : (fun i : Fin 2 ↦ subst φ (ψ i)) = ψ := by
      ext i; fin_cases i <;> simp [φ, ψ, subst_X haφ]
    rw [subst_mul haφ, subst_pow haφ, subst_X haφ, subst_comp_subst_apply ha2 haφ, hψφ]
    dsimp [A, u, φ]
    have hpow : (X 1 : _root_.MvPowerSeries (Fin 3) R) ^ (k * (t - 1)) * (X 1 * X 2 * X 0) ^ k =
        (X 1 ^ t * X 2 * X 0) ^ k := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul]
      have hexp : k * (t - 1) + k = t * k := by
        conv_rhs => rw [show t = (t - 1) + 1 from by omega, Nat.add_mul, one_mul, Nat.mul_comm]
      rw [← hexp, pow_add]; ring
    rw [mul_right_comm, hpow, mul_comm]
  have hu_vanish : ∀ d : Fin 3 →₀ ℕ, ∃ N, ∀ m ≥ N, coeff d (u ^ m) = 0 := fun d ↦
    ⟨d 0 + 1, fun m hm ↦ by
      rw [show u ^ m = (X 1 * X 2) ^ m * (X 0) ^ m from by dsimp [u]; rw [mul_pow]]
      exact coeff_mul_X_pow_eq_zero_of_lt _ 0 (by omega)⟩
  conv_lhs => rw [hcauchy]
  rw [mul_assoc, MvPowerSeries.hasSum_qBinom_mul_pow_mul_qPochhammer t ht hu_vanish, mul_one, hA_eq]

/-- **$N$-fold iteration of the functional equation for $F(s, q, z)$**. -/
theorem mainSeriesOne_mul_prod_range {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] {t : ℕ} (ht : 1 ≤ t) (N : ℕ) :
    mainSeriesOne (R := R) t * ∏ n ∈ Finset.range N, QAnalogue.qPochhammer
        ((X 1 : _root_.MvPowerSeries (Fin 3) R) ^ (n * t + 1) * (X 2) ^ (n + 1) * X 0) (X 1) t =
      subst ![(X 1 : _root_.MvPowerSeries (Fin 3) R) ^ (N * t) * (X 2) ^ N * X 0, X 1, X 2]
        (mainSeriesOne (R := R) t) := by
  induction N with
  | zero =>
    have hX : (![(X 1 : _root_.MvPowerSeries (Fin 3) R) ^ (0 * t) * (X 2) ^ 0 * X 0, X 1, X 2] :
        Fin 3 → _root_.MvPowerSeries (Fin 3) R) = X := by ext i; fin_cases i <;> simp
    rw [Finset.prod_range_zero, mul_one, hX, subst_self]; rfl
  | succ N ih =>
    let φN : Fin 3 → _root_.MvPowerSeries (Fin 3) R := ![X 1 ^ (N * t) * X 2 ^ N * X 0, X 1, X 2]
    let φ1 : Fin 3 → _root_.MvPowerSeries (Fin 3) R := ![X 1 ^ t * X 2 * X 0, X 1, X 2]
    have h0N : ∀ i, constantCoeff (φN i) = 0 := fun i ↦ by fin_cases i <;> simp [φN]
    have haN : HasSubst φN := hasSubst_of_constantCoeff_zero h0N
    have h01 : ∀ i, constantCoeff (φ1 i) = 0 := fun i ↦ by fin_cases i <;> simp [φ1]
    have ha1 : HasSubst φ1 := hasSubst_of_constantCoeff_zero h01
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    have hpoch : QAnalogue.qPochhammer
        ((X 1 : _root_.MvPowerSeries (Fin 3) R) ^ (N * t + 1) * (X 2) ^ (N + 1) * X 0) (X 1) t =
      subst (R := R) φN
        (QAnalogue.qPochhammer ((X 1 : _root_.MvPowerSeries (Fin 3) R) * X 2 * X 0) (X 1) t) := by
      rw [subst_qPochhammer_of_constantCoeff_zero h0N]; congr 1
      · rw [subst_mul haN, subst_mul haN, subst_X haN, subst_X haN, subst_X haN,
          show φN 0 = X 1 ^ (N * t) * X 2 ^ N * X 0 from rfl, show φN 1 = X 1 from rfl,
          show φN 2 = X 2 from rfl, pow_succ', pow_add, pow_one]; ring
      · simp [subst_X haN, φN]
    change subst φN (mainSeriesOne (R := R) t) * _ = _
    rw [hpoch, ← subst_mul haN, mainSeriesOne_mul_qPochhammer ht, subst_comp_subst_apply ha1 haN]
    congr 1; funext i; fin_cases i
    · dsimp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [show φ1 0 = X 1 ^ t * X 2 * X 0 from rfl, subst_mul haN, subst_mul haN, subst_pow haN,
        subst_X haN, subst_X haN, subst_X haN, show φN 0 = X 1 ^ (N * t) * X 2 ^ N * X 0 from rfl,
        show φN 1 = X 1 from rfl, show φN 2 = X 2 from rfl, Nat.add_one_mul, pow_add, pow_succ']
      ring
    · simp [φ1, φN, subst_X haN]
    · simp [φ1, φN, subst_X haN]

private lemma coeff_qPochhammer_sub_one_eq_zero_of_lt {σ R : Type*} [CommRing R]
    {u s : _root_.MvPowerSeries σ R} {e : σ →₀ ℕ}
    (hu : ∀ (P : _root_.MvPowerSeries σ R) (k : ℕ), coeff e (P * (u * s ^ k)) = 0) :
    ∀ m : ℕ, coeff e (QAnalogue.qPochhammer u s m - 1) = 0
  | 0 => by simp
  | m + 1 => by
    rw [show QAnalogue.qPochhammer u s (m + 1) - 1 =
      (QAnalogue.qPochhammer u s m - 1) - QAnalogue.qPochhammer u s m * (u * s ^ m) from by
        rw [QAnalogue.qPochhammer_succ_right]; ring,
      map_sub, coeff_qPochhammer_sub_one_eq_zero_of_lt hu m, hu _ m, sub_zero]
private lemma coeff_main_factor_sub_one_eq_zero {R : Type*} [CommRing R] (t r : ℕ)
    {e : Fin 3 →₀ ℕ} {n : ℕ} (hn : e 2 ≤ n) :
    coeff e (QAnalogue.qPochhammer
      ((X 1 : _root_.MvPowerSeries (Fin 3) R) ^ (n * t + r) * (X 2) ^ (n + 1) * X 0)
      (X 1) t - 1) = 0 :=
  coeff_qPochhammer_sub_one_eq_zero_of_lt (fun P k ↦ by
    rw [show P * (((X 1 : _root_.MvPowerSeries (Fin 3) R) ^ (n * t + r) *
        (X 2) ^ (n + 1) * X 0) * (X 1) ^ k) =
      (P * (X 1) ^ (n * t + r + k) * X 0) * (X 2) ^ (n + 1) from by rw [pow_add]; ring]
    exact coeff_mul_X_pow_eq_zero_of_lt _ 2 (by omega)) t

/-- Infinite product identity for `mainSeriesOne`: for `1 ≤ t`,
`mainSeriesOne t * ∏' n, (s^{n t + 1} q^{n + 1} z; s)_t = 1`. -/
theorem mainSeriesOne_mul_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] {t : ℕ} (ht : 1 ≤ t) :
    mainSeriesOne (R := R) t * ∏' n : ℕ, QAnalogue.qPochhammer
      ((X 1 : _root_.MvPowerSeries (Fin 3) R) ^ (n * t + 1) * (X 2) ^ (n + 1) * X 0) (X 1) t =
      1 := by
  let g : ℕ → _root_.MvPowerSeries (Fin 3) R := fun n ↦
    QAnalogue.qPochhammer ((X 1) ^ (n * t + 1) * (X 2) ^ (n + 1) * X 0) (X 1) t
  ext d; let N := d 2 + 1
  rw [coeff_mul_congr_of_le (fun _ _ ↦ rfl)
      (fun e he ↦ coeff_tprod_eq_range_of_lt (g := g) 2
        (fun _ _ hn ↦ coeff_main_factor_sub_one_eq_zero t 1 hn.le) he (Nat.lt_succ_self _)),
    mainSeriesOne_mul_prod_range ht N]
  let φN : Fin 3 → _root_.MvPowerSeries (Fin 3) R := ![X 1 ^ (N * t) * X 2 ^ N * X 0, X 1, X 2]
  have h0N : ∀ i, constantCoeff (φN i) = 0 := fun i ↦ by fin_cases i <;> simp [φN]
  have haN : HasSubst φN := hasSubst_of_constantCoeff_zero h0N
  change coeff d (subst φN (mainSeriesOne (R := R) t)) = coeff d 1
  rw [mainSeriesOne_def, subst_tsum_of_constantCoeff_zero h0N (summable_mainSeries t 1),
    ← ((summable_subst_of_constantCoeff_zero h0N (summable_mainSeries (R := R) t 1)).hasSum.map
      (coeff d) (continuous_coeff R d)).tsum_eq,
    tsum_eq_single (⊥ : _root_.YoungDiagram) fun lam hne ↦ ?_]
  · have hbot_card : (⊥ : _root_.YoungDiagram).card = 0 := by simp [_root_.YoungDiagram.card]
    dsimp only [Function.comp_apply]
    simp only [_root_.YoungDiagram.rowLen_bot, hbot_card, YoungDiagram.schmidtWeight_bot,
      pow_zero, mul_one]
    rw [show subst φN (1 : _root_.MvPowerSeries (Fin 3) R) = 1 from by
      rw [← substAlgHom_apply haN, map_one]]
  · have hpos : 1 ≤ lam.rowLen 0 := by
      by_contra hlt; apply hne; refine _root_.YoungDiagram.rowLen_injective <| funext fun i ↦ ?_
      rw [_root_.YoungDiagram.rowLen_bot]
      exact Nat.eq_zero_of_le_zero ((lam.rowLen_anti 0 i (Nat.zero_le i)).trans (by omega))
    change coeff d (subst φN _) = 0
    rw [subst_mul haN, subst_mul haN, subst_pow haN, subst_pow haN, subst_pow haN,
      subst_X haN, subst_X haN, subst_X haN,
      show φN 0 = X 1 ^ (N * t) * X 2 ^ N * X 0 from rfl,
      show φN 1 = X 1 from rfl, show φN 2 = X 2 from rfl,
      show ((X 1 : _root_.MvPowerSeries (Fin 3) R) ^ (N * t) * (X 2) ^ N * X 0) ^ lam.rowLen 0 *
        (X 1) ^ lam.card * (X 2) ^ YoungDiagram.schmidtWeight t 1 lam =
        ((X 1) ^ (N * t * lam.rowLen 0 + lam.card) * (X 0) ^ lam.rowLen 0) *
          (X 2) ^ (N * lam.rowLen 0 + YoungDiagram.schmidtWeight t 1 lam) from by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add]; ring]
    have := Nat.le_mul_of_pos_right N hpos; exact coeff_mul_X_pow_eq_zero_of_lt _ 2 (by omega)

/-- Inverse form of the `r = 1` main identity `mainSeriesOne_mul_tprod`. -/
theorem mainSeriesOne_eq_invOfUnit {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] {t : ℕ} (ht : 1 ≤ t) :
    mainSeriesOne (R := R) t = invOfUnit (∏' n : ℕ, QAnalogue.qPochhammer
      ((X 1 : _root_.MvPowerSeries (Fin 3) R) ^ (n * t + 1) * (X 2) ^ (n + 1) * X 0)
      (X 1) t) 1 := by
  refine MvPowerSeries.eq_invOfUnit_of_mul_eq_one (mainSeriesOne_mul_tprod ht)
    (MvPowerSeries.constantCoeff_tprod_eq_one fun _ ↦ ?_)
  rw [QAnalogue.qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp

/-! ### Part 2: Row-splitting at `r ≥ 1` and the main generating function identity -/

private def splitAtRowAllEquiv (R₀ : ℕ) :
    _root_.YoungDiagram ≃ { ν : _root_.YoungDiagram // ν.colLen 0 ≤ R₀ } × _root_.YoungDiagram where
  toFun lam := (⟨YoungDiagram.splitUpper R₀ (lam.rowLen R₀) lam,
    _root_.YoungDiagram.colLen_zero_ofRowLensFin_le _ _⟩, _root_.YoungDiagram.dropRows R₀ lam)
  invFun q := YoungDiagram.splitJoin R₀ (q.2.rowLen 0) q.1.1 q.2 rfl
  left_inv lam := _root_.YoungDiagram.rowLen_injective <| funext fun i ↦ by
    dsimp only; rw [YoungDiagram.rowLen_splitJoin]; split_ifs with hR
    · rw [YoungDiagram.rowLen_splitUpper, ite_eq_left_iff.mpr fun h ↦ absurd hR h,
        _root_.YoungDiagram.rowLen_dropRows, add_zero]
      have := lam.rowLen_anti i R₀ hR.le; omega
    · rw [_root_.YoungDiagram.rowLen_dropRows, Nat.add_sub_of_le (not_lt.mp hR)]
  right_inv := fun ⟨⟨ν, hν⟩, τ⟩ ↦ by
    have hR0 : (YoungDiagram.splitJoin R₀ (τ.rowLen 0) ν τ rfl).rowLen R₀ = τ.rowLen 0 := by
      rw [YoungDiagram.rowLen_splitJoin]; simp
    ext1
    · ext1; refine _root_.YoungDiagram.rowLen_injective <| funext fun i ↦ ?_
      dsimp only; rw [hR0, YoungDiagram.rowLen_splitUpper]; split_ifs with hi
      · rw [YoungDiagram.rowLen_splitJoin, ite_eq_left_iff.mpr fun h ↦ absurd hi h]; omega
      · exact (_root_.YoungDiagram.rowLen_eq_zero_of_colLen_le (hν.trans (not_lt.mp hi))).symm
    · refine _root_.YoungDiagram.rowLen_injective <| funext fun i ↦ ?_
      dsimp only; rw [_root_.YoungDiagram.rowLen_dropRows, YoungDiagram.rowLen_splitJoin]
      split_ifs with hi <;> [omega; simp]

/-- Row-splitting reduction: for `1 ≤ t` and `1 ≤ r`,
`F_r(s, q, z) * (s z; s)_{r - 1} = F(s, q, s^{r - 1} z)`. -/
theorem mainSeries_mul_qPochhammer_sub_one {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r) :
    mainSeries (R := R) t r * QAnalogue.qPochhammer (X 1 * X 0) (X 1) (r - 1) =
      subst ![(X 1 : _root_.MvPowerSeries (Fin 3) R) ^ (r - 1) * X 0, X 1, X 2]
        (mainSeriesOne (R := R) t) := by
  rcases eq_or_lt_of_le hr with rfl | hr_gt
  · have hX : (![(X 1 : _root_.MvPowerSeries (Fin 3) R) ^ (1 - 1) * X 0, X 1, X 2] :
        Fin 3 → _root_.MvPowerSeries (Fin 3) R) = X := by ext i; fin_cases i <;> simp
    rw [Nat.sub_self, QAnalogue.qPochhammer_zero, mul_one, mainSeries_one, hX, subst_self]; rfl
  · let Upper := { ν : _root_.YoungDiagram // ν.colLen 0 ≤ r - 1 }
    let e₁ : Upper → Fin 3 →₀ ℕ :=
      fun ν ↦ Finsupp.single 0 (ν.1.rowLen 0) + Finsupp.single 1 ν.1.card
    let e₂ : _root_.YoungDiagram → Fin 3 →₀ ℕ := fun τ ↦
      Finsupp.single 0 (τ.rowLen 0) + Finsupp.single 1 ((r - 1) * τ.rowLen 0 + τ.card) +
        Finsupp.single 2 (YoungDiagram.schmidtWeight t 1 τ)
    have hfin₁ : ∀ d : Fin 3 →₀ ℕ, Finite { ν : Upper // e₁ ν = d } :=
      finite_fiber_of_card_le Subtype.val_injective 1 (fun _ ↦ by simp [e₁])
    have hfin₂ : ∀ d : Fin 3 →₀ ℕ, Finite { τ : _root_.YoungDiagram // e₂ τ = d } :=
      finite_fiber_of_card_le Function.injective_id 1 (fun _ ↦ by simp [e₂])
    have hsplit_sum : mainSeries (R := R) t r = (∑' ν : Upper, monomial (e₁ ν) (1 : R)) *
        (∑' τ : _root_.YoungDiagram, monomial (e₂ τ) (1 : R)) := by
      rw [mainSeries_def, ← (splitAtRowAllEquiv (r - 1)).symm.tsum_eq,
        ← tsum_monomial_prod_eq_mul hfin₁ hfin₂]; refine tsum_congr fun ⟨ν, τ⟩ ↦ ?_
      let lam := (YoungDiagram.splitAtRowEquiv (r - 1) (τ.rowLen 0)).symm (ν, ⟨τ, rfl⟩)
      have hpair := (YoungDiagram.splitAtRowEquiv (r - 1) (τ.rowLen 0)).apply_symm_apply
        (ν, ⟨τ, rfl⟩)
      have hl0 : lam.1.rowLen 0 = ν.1.rowLen 0 + τ.rowLen 0 := by
        have h0 := YoungDiagram.rowLen_zero_splitAtRowEquiv lam
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), hpair] at h0; exact h0
      have hcard : lam.1.card = ν.1.card + ((r - 1) * τ.rowLen 0 + τ.card) := by
        have hc := YoungDiagram.card_splitAtRowEquiv lam; rw [hpair] at hc; dsimp only at hc; omega
      have hsch : YoungDiagram.schmidtWeight t r lam.1 = YoungDiagram.schmidtWeight t 1 τ := by
        rw [← YoungDiagram.schmidtWeight_dropRows_sub_one ht hr lam.1,
          ← YoungDiagram.splitAtRowEquiv_snd_eq_dropRows lam, hpair]
      change (X 0 : _root_.MvPowerSeries (Fin 3) R) ^ lam.1.rowLen 0 *
        (X 1) ^ lam.1.card * (X 2) ^ YoungDiagram.schmidtWeight t r lam.1 = _
      rw [hl0, hcard, hsch]
      have hexp : Finsupp.single 0 (ν.1.rowLen 0 + τ.rowLen 0) +
          Finsupp.single 1 (ν.1.card + ((r - 1) * τ.rowLen 0 + τ.card)) +
          Finsupp.single 2 (YoungDiagram.schmidtWeight t 1 τ) = e₁ ν + e₂ τ := by
        ext i; fin_cases i <;> simp [e₁, e₂, add_assoc, add_left_comm, add_comm]
      simp only [X_pow_eq, monomial_mul_monomial, one_mul, hexp]
    have hupper_mul : (∑' ν : Upper, monomial (e₁ ν) (1 : R)) *
        QAnalogue.qPochhammer (X 1 * X 0) (X 1) (r - 1) = 1 := by
      let ψ : Fin 2 → _root_.MvPowerSeries (Fin 3) R := ![X 0, X 1]
      have h0ψ : ∀ i, constantCoeff (ψ i) = 0 := fun i ↦ by fin_cases i <;> simp [ψ]
      have haψ : HasSubst ψ := hasSubst_of_constantCoeff_zero h0ψ
      have hcol := congrArg (subst ψ)
        (MvPowerSeries.hasSum_colLen_le_mul_qPochhammer (R := R) (r - 1))
      have hsumm_col : Summable fun ν : Upper ↦
          (X 0 : _root_.MvPowerSeries (Fin 2) R) ^ ν.1.rowLen 0 * (X 1) ^ ν.1.card :=
        (MvPowerSeries.summable_monomial_of_finite_fiber
          (finite_fiber_of_card_le Subtype.val_injective
            (e := fun ν : Upper ↦ Finsupp.single (0 : Fin 2) (ν.1.rowLen 0) +
              Finsupp.single 1 ν.1.card) 1 (fun _ ↦ by simp))
          (fun _ ↦ (1 : R))).congr fun _ ↦ by simp [X_pow_eq, monomial_mul_monomial]
      rw [subst_mul haψ, subst_tsum_of_constantCoeff_zero h0ψ hsumm_col,
        subst_qPochhammer_of_constantCoeff_zero h0ψ,
        show subst ψ (1 : _root_.MvPowerSeries (Fin 2) R) = 1 from by
          rw [← substAlgHom_apply haψ, map_one]] at hcol
      convert hcol using 2
      · refine tsum_congr fun ν ↦ ?_
        rw [subst_mul haψ, subst_pow haψ, subst_pow haψ, subst_X haψ, subst_X haψ,
          show ψ 0 = X 0 from rfl, show ψ 1 = X 1 from rfl]
        simp [e₁, X_pow_eq, monomial_mul_monomial]
      · simp [ψ, subst_mul haψ, subst_X haψ]
    have hlower : (∑' τ : _root_.YoungDiagram, monomial (e₂ τ) (1 : R)) =
        subst ![(X 1 : _root_.MvPowerSeries (Fin 3) R) ^ (r - 1) * X 0, X 1, X 2]
          (mainSeriesOne (R := R) t) := by
      let φr : Fin 3 → _root_.MvPowerSeries (Fin 3) R := ![X 1 ^ (r - 1) * X 0, X 1, X 2]
      have h0r : ∀ i, constantCoeff (φr i) = 0 := fun i ↦ by fin_cases i <;> simp [φr]
      have har : HasSubst φr := hasSubst_of_constantCoeff_zero h0r
      change _ = subst φr (mainSeriesOne (R := R) t)
      rw [mainSeriesOne_def, subst_tsum_of_constantCoeff_zero h0r (summable_mainSeries t 1)]
      refine tsum_congr fun τ ↦ ?_
      rw [subst_mul har, subst_mul har, subst_pow har, subst_pow har, subst_pow har,
        subst_X har, subst_X har, subst_X har, show φr 0 = X 1 ^ (r - 1) * X 0 from rfl,
        show φr 1 = X 1 from rfl, show φr 2 = X 2 from rfl,
        show ((X 1 : _root_.MvPowerSeries (Fin 3) R) ^ (r - 1) * X 0) ^ τ.rowLen 0 *
          (X 1) ^ τ.card * (X 2) ^ YoungDiagram.schmidtWeight t 1 τ =
          (X 0) ^ τ.rowLen 0 * (X 1) ^ ((r - 1) * τ.rowLen 0 + τ.card) *
            (X 2) ^ YoungDiagram.schmidtWeight t 1 τ from by
          rw [mul_pow, ← pow_mul, pow_add]; ring]
      simp [e₂, X_pow_eq, monomial_mul_monomial]
    rw [hsplit_sum, mul_right_comm, hupper_mul, one_mul, hlower]

/-- **Main Three-Variable Generating Function Identity**: for `1 ≤ t` and `1 ≤ r`,
`F_r(s, q, z) * (s z; s)_{r - 1} * ∏_{n = 0}^∞ (s^{n t + r} q^{n + 1} z; s)_t = 1`. -/
theorem main_theorem_mul_eq_one {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r) :
    mainSeries (R := R) t r * QAnalogue.qPochhammer (X 1 * X 0) (X 1) (r - 1) *
      ∏' n : ℕ, QAnalogue.qPochhammer
        ((X 1 : _root_.MvPowerSeries (Fin 3) R) ^ (n * t + r) * (X 2) ^ (n + 1) * X 0) (X 1) t =
      1 := by
  rw [mainSeries_mul_qPochhammer_sub_one ht hr]
  let φr : Fin 3 → _root_.MvPowerSeries (Fin 3) R := ![X 1 ^ (r - 1) * X 0, X 1, X 2]
  have h0r : ∀ i, constantCoeff (φr i) = 0 := fun i ↦ by fin_cases i <;> simp [φr]
  have har : HasSubst φr := hasSubst_of_constantCoeff_zero h0r
  let g1 : ℕ → _root_.MvPowerSeries (Fin 3) R := fun n ↦
    QAnalogue.qPochhammer ((X 1) ^ (n * t + 1) * (X 2) ^ (n + 1) * X 0) (X 1) t
  have hg1 : Multipliable g1 := (MvPowerSeries.hasProd_of_coeff_eventually_zero fun e ↦
    ⟨e 2, fun _ hn ↦ coeff_main_factor_sub_one_eq_zero t 1 hn⟩).multipliable
  have hsub := congrArg (subst φr) (mainSeriesOne_mul_tprod (R := R) ht)
  rw [subst_mul har, subst_tprod_of_constantCoeff_zero h0r hg1,
    show subst φr (1 : _root_.MvPowerSeries (Fin 3) R) = 1 from by
      rw [← substAlgHom_apply har, map_one]] at hsub
  convert hsub using 2; refine tprod_congr fun n ↦ ?_
  dsimp [g1]; rw [subst_qPochhammer_of_constantCoeff_zero h0r]; congr 1
  · rw [subst_mul har, subst_mul har, subst_pow har, subst_pow har, subst_X har, subst_X har,
      subst_X har, show φr 0 = X 1 ^ (r - 1) * X 0 from rfl, show φr 1 = X 1 from rfl,
      show φr 2 = X 2 from rfl, show n * t + r = (n * t + 1) + (r - 1) from by omega, pow_add]
    ring
  · simp [φr, subst_X har]

/-- **Main Three-Variable Generating Function Identity (inverse form)**: for `1 ≤ t` and `1 ≤ r`,
`mainSeries t r` equals the formal inverse of
`(s z; s)_{r - 1} * ∏_{n = 0}^∞ (s^{n t + r} q^{n + 1} z; s)_t`. -/
theorem main_theorem_eq_invOfUnit {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r) :
    mainSeries (R := R) t r = invOfUnit (QAnalogue.qPochhammer (X 1 * X 0) (X 1) (r - 1) *
      ∏' n : ℕ, QAnalogue.qPochhammer
        ((X 1 : _root_.MvPowerSeries (Fin 3) R) ^ (n * t + r) * (X 2) ^ (n + 1) * X 0)
        (X 1) t) 1 := by
  refine MvPowerSeries.eq_invOfUnit_of_mul_eq_one
    (by rw [← mul_assoc]; exact main_theorem_mul_eq_one ht hr) ?_
  rw [map_mul, show constantCoeff (QAnalogue.qPochhammer
      ((X 1 : _root_.MvPowerSeries (Fin 3) R) * X 0) (X 1) (r - 1)) = 1 from by
        rw [QAnalogue.qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp,
    MvPowerSeries.constantCoeff_tprod_eq_one fun _ ↦ by
      rw [QAnalogue.qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp,
    one_mul]

/-- Genuine-carrier counterexample witnessing that the `N`-fold iteration product for
`mainSeriesOne` at `t = 1, N = 1` over `Finset.range (1 + 1)` disagrees with the
`s * q * z` substitution. -/
theorem mainSeriesOne_iter_erratum_counterexample :
    mainSeriesOne (R := ℤ) 1 * (∏ n ∈ Finset.range (1 + 1), QAnalogue.qPochhammer
        ((X 1 : _root_.MvPowerSeries (Fin 3) ℤ) ^ (n * 1 + 1) * (X 2) ^ (n + 1) * X 0)
        (X 1) 1) ≠
      subst ![(X 1 : _root_.MvPowerSeries (Fin 3) ℤ) ^ (1 * 1) * (X 2) ^ 1 * X 0, X 1, X 2]
        (mainSeriesOne (R := ℤ) 1) := by
  intro heq
  let P : _root_.MvPowerSeries (Fin 3) ℤ :=
    subst ![(X 1 : _root_.MvPowerSeries (Fin 3) ℤ) ^ (1 * 1) * (X 2) ^ 1 * X 0, X 1, X 2]
      (mainSeriesOne (R := ℤ) 1)
  have h1 := mainSeriesOne_mul_prod_range (R := ℤ) (t := 1) le_rfl 1
  change _ = P at h1
  rw [Finset.prod_range_succ, ← mul_assoc, h1, QAnalogue.qPochhammer_one] at heq
  let d : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2 + Finsupp.single 2 2
  have hd : (X 1 : _root_.MvPowerSeries (Fin 3) ℤ) ^ (1 * 1 + 1) * (X 2) ^ (1 + 1) * X 0 =
      monomial d 1 := by
    rw [show (X 1 : _root_.MvPowerSeries (Fin 3) ℤ) ^ (1 * 1 + 1) * (X 2) ^ (1 + 1) * X 0 =
      X 0 * (X 1) ^ 2 * (X 2) ^ 2 from by ring, X_pow_eq, X_pow_eq, X_def]
    simp [d, monomial_mul_monomial]
  change P * (1 - _) = P at heq
  rw [hd, mul_sub, mul_one, sub_eq_self] at heq
  have hconst_main : constantCoeff (mainSeriesOne (R := ℤ) 1) = 1 := by
    have ht1 := congrArg constantCoeff (mainSeriesOne_mul_tprod (R := ℤ) (t := 1) le_rfl)
    rw [map_mul, map_one, MvPowerSeries.constantCoeff_tprod_eq_one fun _ ↦ by
      rw [QAnalogue.qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp,
      mul_one] at ht1
    exact ht1
  have hconst_P : constantCoeff P = 1 := by
    have hc1 := congrArg constantCoeff h1
    rw [map_mul, hconst_main, one_mul, Finset.prod_range_one, QAnalogue.qPochhammer_def,
      map_prod] at hc1
    simpa using hc1.symm
  have hcoeff_eq : coeff d (P * monomial d (1 : ℤ)) = constantCoeff P := by
    classical
    rw [coeff_mul, Finset.sum_eq_single (0, d)]
    · rw [coeff_zero_eq_constantCoeff, coeff_monomial_same, mul_one]
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      have hp2 : p.2 ≠ d := fun h2 ↦ hne (Prod.ext (by
        have := hp; rw [h2] at this; exact add_right_cancel (this.trans (zero_add d).symm)) h2)
      rw [coeff_monomial_ne hp2, mul_zero]
    · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (zero_add d)) hmem
  have h0 := congrArg (coeff d) heq
  rw [map_zero, hcoeff_eq, hconst_P] at h0
  exact one_ne_zero h0

/-- Double-product expansion of the infinite $q$-Pochhammer product in `main_theorem_mul_eq_one`
via `QAnalogue.qPochhammer_def`. -/
theorem main_theorem_double_tprod_eq {R : Type*} [CommRing R] [TopologicalSpace R] (t r : ℕ) :
    (∏' n : ℕ, QAnalogue.qPochhammer
      ((X 1 : _root_.MvPowerSeries (Fin 3) R) ^ (n * t + r) * (X 2) ^ (n + 1) * X 0)
      (X 1) t) =
      ∏' n : ℕ, ∏ j ∈ Finset.range t,
        (1 - (X 1 : _root_.MvPowerSeries (Fin 3) R) ^ (n * t + r + j) *
          (X 2) ^ (n + 1) * X 0) := by
  refine tprod_congr fun n ↦ ?_
  rw [QAnalogue.qPochhammer_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [show ((X 1 : _root_.MvPowerSeries (Fin 3) R) ^ (n * t + r) * (X 2) ^ (n + 1) * X 0) *
      (X 1) ^ j =
      (X 1 : _root_.MvPowerSeries (Fin 3) R) ^ (n * t + r + j) * (X 2) ^ (n + 1) * X 0 from by
    rw [pow_add]; ring]

/-- **Main Three-Variable Generating Function Identity (double-product form)**: for `1 ≤ t` and
`1 ≤ r`, `F_r(s, q, z) * (s z; s)_{r - 1} * ∏_{n = 0}^∞ ∏_{j = 0}^{t - 1}
(1 - s^{n t + r + j} q^{n + 1} z) = 1`. -/
theorem main_theorem_double_tprod_mul_eq_one {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r) :
    mainSeries (R := R) t r * QAnalogue.qPochhammer (X 1 * X 0) (X 1) (r - 1) *
      (∏' n : ℕ, ∏ j ∈ Finset.range t,
        (1 - (X 1 : _root_.MvPowerSeries (Fin 3) R) ^ (n * t + r + j) *
          (X 2) ^ (n + 1) * X 0)) =
      1 := by
  rw [← main_theorem_double_tprod_eq]
  exact main_theorem_mul_eq_one ht hr

/-- Concrete non-trivial instantiation witness of `main_theorem_mul_eq_one` over `ℤ` (with
discrete topology) at `t = 3, r = 4`, together with
`constantCoeff (mainSeries (R := ℤ) 3 4) = 1`. -/
theorem main_theorem_witness :
    mainSeries (R := ℤ) 3 4 * QAnalogue.qPochhammer (X 1 * X 0) (X 1) 3 *
      (∏' n : ℕ, QAnalogue.qPochhammer
        ((X 1 : _root_.MvPowerSeries (Fin 3) ℤ) ^ (n * 3 + 4) * (X 2) ^ (n + 1) * X 0)
        (X 1) 3) = 1 ∧
      constantCoeff (mainSeries (R := ℤ) 3 4) = 1 := by
  have hmul : mainSeries (R := ℤ) 3 4 * QAnalogue.qPochhammer (X 1 * X 0) (X 1) 3 *
      (∏' n : ℕ, QAnalogue.qPochhammer
        ((X 1 : _root_.MvPowerSeries (Fin 3) ℤ) ^ (n * 3 + 4) * (X 2) ^ (n + 1) * X 0)
        (X 1) 3) = 1 :=
    main_theorem_mul_eq_one (R := ℤ) (t := 3) (r := 4) (by omega) (by omega)
  refine ⟨hmul, ?_⟩
  have hconst := congrArg constantCoeff hmul
  rw [map_mul, map_mul, map_one,
    show constantCoeff (QAnalogue.qPochhammer
        ((X 1 : _root_.MvPowerSeries (Fin 3) ℤ) * X 0) (X 1) 3) = 1 from by
      rw [QAnalogue.qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp,
    MvPowerSeries.constantCoeff_tprod_eq_one fun _ ↦ by
      rw [QAnalogue.qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp,
    mul_one, mul_one] at hconst
  exact hconst

end Papers.arxiv_2207_14586
