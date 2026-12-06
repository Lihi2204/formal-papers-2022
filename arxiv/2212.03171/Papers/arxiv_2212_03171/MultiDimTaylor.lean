module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
André Pedroso Kowacs, "Exponential Taylor Series", arXiv:2212.03171 (v5),
https://arxiv.org/abs/2212.03171. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2212_03171.MultiDimOperators
public import Papers.arxiv_2212_03171.OneDimTaylor

/-!
# Multi-Dimensional Exponential Taylor Theorem (`arXiv:2212.03171v5`)

This module establishes the multivariable $\lambda$-exponential Taylor expansion with explicit
coordinate-box remainder bounds for `arXiv:2212.03171v5` (Theorem 3; Corollary 2, the
two-dimensional benchmark witness, and Example 4 live in `MultiDimConvergence.lean`).

## Main declarations

- `bddAbove_norm_multiExpDeriv_coordBox`: `BddAbove` guard for
  $\{|D^{\lambda,(\gamma)} a(y)| : y \in Q(x, \tilde{x})\}$ when $Q(x, \tilde{x}) \subseteq U$,
  $U \subseteq \mathbb{R}^n$ is open, $a \in C^k(U)$, and $|\gamma| \le k$.
- `norm_sub_expTaylorMultiPoly_le_of_coordBox_subset`,
  `norm_sub_expTaylorMultiPoly_le_pi`, `exists_expTaylorMultiRemainder`: multivariable
  $\lambda$-exponential Taylor remainder bound on general open domains containing $Q(x, \tilde{x})$
  and on products of open intervals $U_1 \times \dots \times U_n$.

## Source correspondence

- `main.tex` (`arXiv:2212.03171v5`):
  - Theorem 3 (lines 211–280): `bddAbove_norm_multiExpDeriv_coordBox`,
    `norm_sub_expTaylorMultiPoly_le_of_coordBox_subset`,
    `norm_sub_expTaylorMultiPoly_le_pi`, `exists_expTaylorMultiRemainder`.
-/

namespace Papers.arxiv_2212_03171

public section

open Filter Finset Function Set
open scoped ContDiff Topology

/-! ### 1. Boundedness guard on coordinate boxes -/

section CoordBoxGuard

/-- For an open set $U \subseteq \mathbb{R}^n$, $a \in C^k(U)$, $|\gamma| \le k$, and
$Q(x, \tilde{x}) \subseteq U$, the set $\{|D^{\lambda,(\gamma)} a(y)| : y \in Q(x, \tilde{x})\}$ is
bounded above. -/
theorem bddAbove_norm_multiExpDeriv_coordBox {n k : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {a : (Fin n → ℝ) → ℂ} (ha : ContDiffOn ℝ k a U) (lam : ℂ) {γ : MultiIndex n}
    (hγ : γ.degree ≤ k) {x xTilde : Fin n → ℝ} (hsub : coordBox x xTilde ⊆ U) :
    BddAbove ((fun y ↦ ‖multiExpDeriv lam γ a y‖) '' coordBox x xTilde) := by
  have hcont : ContinuousOn (fun y ↦ ‖multiExpDeriv lam γ a y‖) (coordBox x xTilde) :=
    continuous_norm.comp_continuousOn
      ((contDiffOn_multiExpDeriv ha hU lam hγ).continuousOn.mono hsub)
  exact ((isCompact_coordBox x xTilde).image_of_continuousOn hcont).bddAbove

end CoordBoxGuard

/-! ### 2. Multi-dimensional exponential Taylor remainder estimate -/

section MultiDimTaylorTheorem

private lemma contDiff_snoc_left {n : ℕ} (t : ℝ) :
    ContDiff ℝ ∞ (fun y' : Fin n → ℝ ↦ (Fin.snoc y' t : Fin (n + 1) → ℝ)) := by
  rw [contDiff_pi]
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simpa only [Fin.snoc_last] using contDiff_const
  · intro j
    simpa only [Fin.snoc_castSucc] using contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j

private lemma contDiff_snoc_right {n : ℕ} (x' : Fin n → ℝ) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ (Fin.snoc x' s : Fin (n + 1) → ℝ)) := by
  rw [contDiff_pi]
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simpa only [Fin.snoc_last] using contDiff_fun_id
  · intro j
    simpa only [Fin.snoc_castSucc] using contDiff_const

private lemma norm_sub_init_le_snoc {n : ℕ} (x' xTilde' : Fin n → ℝ) (t tTilde : ℝ) :
    ‖x' - xTilde'‖ ≤
      ‖(Fin.snoc x' t : Fin (n + 1) → ℝ) - (Fin.snoc xTilde' tTilde : Fin (n + 1) → ℝ)‖ := by
  let d : Fin (n + 1) → ℝ :=
    (Fin.snoc x' t : Fin (n + 1) → ℝ) - (Fin.snoc xTilde' tTilde : Fin (n + 1) → ℝ)
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg d)]
  intro i
  have hi : (x' - xTilde') i = d i.castSucc := by simp [d]
  rw [hi]
  exact norm_le_pi_norm d i.castSucc

private lemma abs_sub_last_le_snoc {n : ℕ} (x' xTilde' : Fin n → ℝ) (t tTilde : ℝ) :
    |t - tTilde| ≤
      ‖(Fin.snoc x' t : Fin (n + 1) → ℝ) - (Fin.snoc xTilde' tTilde : Fin (n + 1) → ℝ)‖ := by
  let d : Fin (n + 1) → ℝ :=
    (Fin.snoc x' t : Fin (n + 1) → ℝ) - (Fin.snoc xTilde' tTilde : Fin (n + 1) → ℝ)
  have hlast : |t - tTilde| = ‖d (Fin.last n)‖ := by simp [d, Real.norm_eq_abs]
  rw [hlast]
  exact norm_le_pi_norm d (Fin.last n)

private lemma inv_pred_factorial_le_div_factorial {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (1 : ℝ) / ((m - 1).factorial : ℝ) ≤ (N : ℝ) / (m.factorial : ℝ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm1
  rw [Nat.add_sub_cancel]
  have hr_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr r.factorial_pos
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
  have hfac : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rw [hfac, div_le_div_iff₀ hr_pos (mul_pos hr1_pos hr_pos)]
  have hle : ((r + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
  nlinarith

private lemma sub_expTaylorMultiPoly_snoc_bound {n k N : ℕ} {U : Set (Fin (n + 1) → ℝ)}
    (hU : IsOpen U) {a : (Fin (n + 1) → ℝ) → ℂ} (ha : ContDiffOn ℝ k a U) {lam : ℂ}
    (hlam : lam ≠ 0) (hNk : N ≤ k) {x' xTilde' : Fin n → ℝ} {t tTilde : ℝ}
    (hsub : coordBox (Fin.snoc x' t) (Fin.snoc xTilde' tTilde) ⊆ U) :
    ∃ R₁ : ℂ,
      a (Fin.snoc x' t) -
          expTaylorMultiPoly lam N a (Fin.snoc xTilde' tTilde) (Fin.snoc x' t) =
        R₁ + (a (Fin.snoc x' t) -
          expTaylorMultiPoly lam N (fun y' ↦ a (Fin.snoc y' t)) xTilde' x') ∧
      ‖R₁‖ ≤
        ‖lam‖ * (∑ γ' ∈ multiDegLtFinset n N,
          ((N : ℝ) / (MultiIndex.factorial
            (Fin.snoc γ' (N - γ'.degree) : MultiIndex (n + 1)) : ℝ)) *
            sSup ((fun y ↦ ‖multiExpDeriv lam (Fin.snoc γ' (N - γ'.degree)) a y‖) ''
              coordBox (Fin.snoc x' t) (Fin.snoc xTilde' tTilde))) *
          expModulusSup lam ‖(Fin.snoc x' t : Fin (n + 1) → ℝ) - Fin.snoc xTilde' tTilde‖ ^
            (N - 1) *
          ‖(Fin.snoc x' t : Fin (n + 1) → ℝ) - Fin.snoc xTilde' tTilde‖ := by
  set xFull : Fin (n + 1) → ℝ := Fin.snoc x' t
  set xTildeFull : Fin (n + 1) → ℝ := Fin.snoc xTilde' tTilde
  let a_t : (Fin n → ℝ) → ℂ := fun y' ↦ a (Fin.snoc y' t)
  let I : Set ℝ := (fun s : ℝ ↦ (Fin.snoc xTilde' s : Fin (n + 1) → ℝ)) ⁻¹' U
  have hIo : IsOpen I := (contDiff_snoc_right xTilde').continuous.isOpen_preimage _ hU
  have hI_sub : Set.uIcc tTilde t ⊆ I := fun s hs ↦
    hsub (snoc_mem_coordBox (right_mem_coordBox x' xTilde') (Set.uIcc_comm t tTilde ▸ hs))
  have htTilde_U : xTildeFull ∈ U := hI_sub Set.left_mem_uIcc
  let fSlice : MultiIndex n → ℝ → ℂ := fun γ' s ↦
    multiExpDeriv lam (Fin.snoc γ' 0) a (Fin.snoc xTilde' s)
  have hfSlice_cd : ∀ γ' ∈ multiDegLtFinset n N,
      ContDiffOn ℝ ((k - γ'.degree : ℕ)) (fSlice γ') I := by
    intro γ' hγ'
    have hdeg : MultiIndex.degree (Fin.snoc γ' 0 : MultiIndex (n + 1)) ≤ k := by
      rw [mem_multiDegLtFinset] at hγ'; rw [multiIndex_degree_snoc]; omega
    have hcd : ContDiffOn ℝ ((k - γ'.degree : ℕ)) (multiExpDeriv lam (Fin.snoc γ' 0) a) U := by
      simpa only [multiIndex_degree_snoc, Nat.add_zero] using
        contDiffOn_multiExpDeriv ha hU lam hdeg
    exact hcd.comp ((contDiff_snoc_right xTilde').contDiffOn.of_le (by simp)) fun _ hs ↦ hs
  have h1d_eq : ∀ γ' ∈ multiDegLtFinset n N,
      fSlice γ' t = expTaylorPoly lam (N - γ'.degree) (fSlice γ') tTilde t +
        expTaylorRemainder lam (N - γ'.degree) (fSlice γ') t tTilde := fun γ' hγ' ↦ by
    have hlt : γ'.degree < N := mem_multiDegLtFinset.mp hγ'
    exact eq_expTaylorPoly_add_expTaylorRemainder_of_uIcc_subset hIo (hfSlice_cd γ' hγ') hlam
      (by omega) (by omega) hI_sub
  let R₁ : ℂ := ∑ γ' ∈ multiDegLtFinset n N,
    (1 / (γ'.factorial : ℂ)) * expTaylorRemainder lam (N - γ'.degree) (fSlice γ') t tTilde *
      expSubOneMonomial lam (x' - xTilde') γ'
  have hpoly_decomp : expTaylorMultiPoly lam N a_t xTilde' x' =
      expTaylorMultiPoly lam N a xTildeFull xFull + R₁ := by
    rw [expTaylorMultiPoly_def, expTaylorMultiPoly_def, sum_multiDegLtFinset_succ,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ' hγ' ↦ ?_
    rw [expTaylorMultiTerm_def, ← multiExpDeriv_snoc_zero_apply lam γ' a xTilde' t]
    change (1 / (γ'.factorial : ℂ)) * fSlice γ' t * expSubOneMonomial lam (x' - xTilde') γ' = _
    rw [h1d_eq γ' hγ', mul_add, add_mul]; congr 1
    rw [expTaylorPoly_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < N - γ'.degree := Finset.mem_range.mp hj
    have hγ'_lt : γ'.degree < N := mem_multiDegLtFinset.mp hγ'
    rw [expTaylorTerm_def,
      iterExpDeriv_multiExpDeriv_snoc_zero hU lam γ' ha (by omega) htTilde_U,
      expTaylorMultiTerm_def, multiIndex_factorial_snoc, Nat.cast_mul]
    have hmon := expSubOneMonomial_sub_snoc lam x' xTilde' t tTilde γ' j
    dsimp only [xFull, xTildeFull]; rw [hmon]; ring
  let eps : ℝ := expModulusSup lam ‖xFull - xTildeFull‖
  have heps_init : expModulusSup lam ‖x' - xTilde'‖ ≤ eps :=
    expModulusSup_mono lam (norm_nonneg _) (norm_sub_init_le_snoc x' xTilde' t tTilde)
  have heps_last : expModulusSup lam |t - tTilde| ≤ eps :=
    expModulusSup_mono lam (abs_nonneg _) (abs_sub_last_le_snoc x' xTilde' t tTilde)
  have habs_last : |t - tTilde| ≤ ‖xFull - xTildeFull‖ :=
    abs_sub_last_le_snoc x' xTilde' t tTilde
  let boxSup : MultiIndex (n + 1) → ℝ := fun γ ↦
    sSup ((fun y ↦ ‖multiExpDeriv lam γ a y‖) '' coordBox xFull xTildeFull)
  refine ⟨R₁, by linear_combination hpoly_decomp, ?_⟩
  have hterm_le : ∀ γ' ∈ multiDegLtFinset n N,
      ‖(1 / (γ'.factorial : ℂ)) * expTaylorRemainder lam (N - γ'.degree) (fSlice γ') t tTilde *
        expSubOneMonomial lam (x' - xTilde') γ'‖ ≤
        ‖lam‖ * (((N : ℝ) / (MultiIndex.factorial
          (Fin.snoc γ' (N - γ'.degree) : MultiIndex (n + 1)) : ℝ)) *
          boxSup (Fin.snoc γ' (N - γ'.degree))) * eps ^ (N - 1) * ‖xFull - xTildeFull‖ := by
    intro γ' hγ'
    have hγ'_lt : γ'.degree < N := mem_multiDegLtFinset.mp hγ'
    let m : ℕ := N - γ'.degree
    have hm1 : 1 ≤ m := by omega
    have hdeg_snoc : MultiIndex.degree (Fin.snoc γ' m : MultiIndex (n + 1)) ≤ k := by
      rw [multiIndex_degree_snoc]; omega
    have h1d_rem := norm_expTaylorRemainder_le_expModulusSup_of_uIcc_subset hIo
      (hfSlice_cd γ' hγ') lam hm1 (by omega : m ≤ k - γ'.degree) hI_sub
    have hsup_slice : sSup ((fun ξ : ℝ ↦ ‖iterExpDeriv lam m (fSlice γ') ξ‖) ''
        openSegment ℝ tTilde t) ≤ boxSup (Fin.snoc γ' m) := by
      refine csSup_le ((openSegment_nonempty tTilde t).image _) ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      have hξ_uIcc : ξ ∈ Set.uIcc tTilde t :=
        closure_openSegment_real tTilde t ▸ subset_closure hξ
      have hsnoc_box : Fin.snoc xTilde' ξ ∈ coordBox xFull xTildeFull :=
        snoc_mem_coordBox (right_mem_coordBox x' xTilde') (Set.uIcc_comm t tTilde ▸ hξ_uIcc)
      dsimp only
      rw [iterExpDeriv_multiExpDeriv_snoc_zero hU lam γ' ha (by omega) (hsub hsnoc_box)]
      exact le_csSup (bddAbove_norm_multiExpDeriv_coordBox hU ha lam hdeg_snoc hsub)
        ⟨Fin.snoc xTilde' ξ, hsnoc_box, rfl⟩
    have hfac_bound : (1 / (γ'.factorial : ℝ)) * (1 / ((m - 1).factorial : ℝ)) ≤
        (N : ℝ) / (MultiIndex.factorial (Fin.snoc γ' m : MultiIndex (n + 1)) : ℝ) :=
      (mul_le_mul_of_nonneg_left (inv_pred_factorial_le_div_factorial hm1 (by omega : m ≤ N))
        (by positivity)).trans_eq (by rw [multiIndex_factorial_snoc, Nat.cast_mul]; ring)
    have hmon_bound : ‖expSubOneMonomial lam (x' - xTilde') γ'‖ ≤ eps ^ γ'.degree :=
      (norm_expSubOneMonomial_le lam (x' - xTilde') γ').trans
        (pow_le_pow_left₀ (expModulusSup_nonneg lam (norm_nonneg _)) heps_init γ'.degree)
    have heps_m_le : expModulusSup lam |t - tTilde| ^ (m - 1) ≤ eps ^ (m - 1) :=
      pow_le_pow_left₀ (expModulusSup_nonneg lam (abs_nonneg _)) heps_last (m - 1)
    obtain ⟨ξ₀, hξ₀⟩ := openSegment_nonempty tTilde t
    have hsup1_nonneg : 0 ≤ sSup ((fun ξ : ℝ ↦ ‖iterExpDeriv lam m (fSlice γ') ξ‖) ''
        openSegment ℝ tTilde t) :=
      (norm_nonneg _).trans (le_csSup (bddAbove_norm_iterExpDeriv_openSegment hIo
        (hfSlice_cd γ' hγ') lam (by omega) hI_sub) ⟨ξ₀, hξ₀, rfl⟩)
    have hbox_nonneg : 0 ≤ boxSup (Fin.snoc γ' m) :=
      (norm_nonneg _).trans (le_csSup
        (bddAbove_norm_multiExpDeriv_coordBox hU ha lam hdeg_snoc hsub)
        ⟨xFull, left_mem_coordBox xFull xTildeFull, rfl⟩)
    have heps_t_nonneg : 0 ≤ expModulusSup lam |t - tTilde| ^ (m - 1) :=
      pow_nonneg (expModulusSup_nonneg lam (abs_nonneg _)) (m - 1)
    have heps_nonneg : 0 ≤ eps := expModulusSup_nonneg lam (norm_nonneg _)
    rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    calc
      (1 / (γ'.factorial : ℝ)) * ‖expTaylorRemainder lam m (fSlice γ') t tTilde‖ *
          ‖expSubOneMonomial lam (x' - xTilde') γ'‖
          ≤ (1 / (γ'.factorial : ℝ)) * ((‖lam‖ / ((m - 1).factorial : ℝ)) *
              sSup ((fun ξ : ℝ ↦ ‖iterExpDeriv lam m (fSlice γ') ξ‖) '' openSegment ℝ tTilde t) *
              expModulusSup lam |t - tTilde| ^ (m - 1) * |t - tTilde|) * eps ^ γ'.degree := by
            gcongr
      _ = ‖lam‖ * ((1 / (γ'.factorial : ℝ)) * (1 / ((m - 1).factorial : ℝ))) *
            sSup ((fun ξ : ℝ ↦ ‖iterExpDeriv lam m (fSlice γ') ξ‖) '' openSegment ℝ tTilde t) *
            expModulusSup lam |t - tTilde| ^ (m - 1) * |t - tTilde| * eps ^ γ'.degree := by ring
      _ ≤ ‖lam‖ * ((N : ℝ) / (MultiIndex.factorial (Fin.snoc γ' m : MultiIndex (n + 1)) : ℝ)) *
            boxSup (Fin.snoc γ' m) * eps ^ (m - 1) * ‖xFull - xTildeFull‖ * eps ^ γ'.degree := by
            gcongr
      _ = ‖lam‖ * (((N : ℝ) / (MultiIndex.factorial (Fin.snoc γ' m : MultiIndex (n + 1)) : ℝ)) *
            boxSup (Fin.snoc γ' m)) * (eps ^ (m - 1) * eps ^ γ'.degree) *
            ‖xFull - xTildeFull‖ := by ring
      _ = ‖lam‖ * (((N : ℝ) / (MultiIndex.factorial (Fin.snoc γ' m : MultiIndex (n + 1)) : ℝ)) *
            boxSup (Fin.snoc γ' m)) * eps ^ (N - 1) * ‖xFull - xTildeFull‖ := by
            rw [← pow_add, show (m - 1) + γ'.degree = N - 1 by omega]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm_le).trans_eq
    (by rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]))

/-- Multi-dimensional $\lambda$-exponential Taylor remainder bound on an open set
$U \subseteq \mathbb{R}^n$ containing the closed coordinate box $Q(x, \tilde{x})$: for
$a \in C^k(U)$, $\lambda \neq 0$, and $1 \le N \le k$,
$|a(x) - P_N(x)| \le |\lambda| \left(\sum_{|\gamma| = N} \frac{N}{\gamma!}
\sup_{y \in Q(x, \tilde{x})} |D^{\lambda,(\gamma)} a(y)|\right)
\epsilon(\lambda, \|x - \tilde{x}\|_\infty)^{N - 1} \|x - \tilde{x}\|_\infty$. -/
theorem norm_sub_expTaylorMultiPoly_le_of_coordBox_subset {n k : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {a : (Fin n → ℝ) → ℂ} (ha : ContDiffOn ℝ k a U) {lam : ℂ} (hlam : lam ≠ 0)
    {N : ℕ} (hN1 : 1 ≤ N) (hNk : N ≤ k) {x xTilde : Fin n → ℝ}
    (hsub : coordBox x xTilde ⊆ U) :
    ‖a x - expTaylorMultiPoly lam N a xTilde x‖ ≤
      ‖lam‖ *
        (∑ γ ∈ multiDegEqFinset n N,
          ((N : ℝ) / (γ.factorial : ℝ)) *
            sSup ((fun y ↦ ‖multiExpDeriv lam γ a y‖) '' coordBox x xTilde)) *
        expModulusSup lam ‖x - xTilde‖ ^ (N - 1) * ‖x - xTilde‖ := by
  induction n with
  | zero =>
    have hx_eq : x = xTilde := Subsingleton.elim x xTilde
    have hN_ne : N ≠ 0 := by omega
    rw [expTaylorMultiPoly_zero_dim, ite_eq_right hN_ne, hx_eq, sub_self, norm_zero,
      sub_self, norm_zero, mul_zero]
  | succ n ih =>
    obtain ⟨x', t, rfl⟩ : ∃ (x' : Fin n → ℝ) (t : ℝ), Fin.snoc x' t = x :=
      ⟨Fin.init x, x (Fin.last n), Fin.snoc_init_self x⟩
    obtain ⟨xTilde', tTilde, rfl⟩ :
        ∃ (xTilde' : Fin n → ℝ) (tTilde : ℝ), Fin.snoc xTilde' tTilde = xTilde :=
      ⟨Fin.init xTilde, xTilde (Fin.last n), Fin.snoc_init_self xTilde⟩
    set xFull : Fin (n + 1) → ℝ := Fin.snoc x' t
    set xTildeFull : Fin (n + 1) → ℝ := Fin.snoc xTilde' tTilde
    let U' : Set (Fin n → ℝ) := (fun y' : Fin n → ℝ ↦ (Fin.snoc y' t : Fin (n + 1) → ℝ)) ⁻¹' U
    have hU' : IsOpen U' := (contDiff_snoc_left t).continuous.isOpen_preimage _ hU
    have hbox_U' : coordBox x' xTilde' ⊆ U' := fun y' hy' ↦
      hsub (snoc_mem_coordBox hy' Set.left_mem_uIcc)
    let a_t : (Fin n → ℝ) → ℂ := fun y' ↦ a (Fin.snoc y' t)
    have ha_t : ContDiffOn ℝ k a_t U' :=
      ha.comp ((contDiff_snoc_left t).contDiffOn.of_le (by simp)) fun _ hy ↦ hy
    obtain ⟨R₁, hrem_decomp, hpartA⟩ :=
      sub_expTaylorMultiPoly_snoc_bound hU ha hlam hNk hsub
    have hnorm_init : ‖x' - xTilde'‖ ≤ ‖xFull - xTildeFull‖ :=
      norm_sub_init_le_snoc x' xTilde' t tTilde
    let eps : ℝ := expModulusSup lam ‖xFull - xTildeFull‖
    have heps_nonneg : 0 ≤ eps := expModulusSup_nonneg lam (norm_nonneg _)
    have heps_init : expModulusSup lam ‖x' - xTilde'‖ ≤ eps :=
      expModulusSup_mono lam (norm_nonneg _) hnorm_init
    let boxSup : MultiIndex (n + 1) → ℝ := fun γ ↦
      sSup ((fun y ↦ ‖multiExpDeriv lam γ a y‖) '' coordBox xFull xTildeFull)
    have hboxSup_nonneg : ∀ γ : MultiIndex (n + 1), γ.degree ≤ k → 0 ≤ boxSup γ := fun γ hγ ↦
      (norm_nonneg _).trans (le_csSup
        (bddAbove_norm_multiExpDeriv_coordBox hU ha lam hγ hsub)
        ⟨xFull, left_mem_coordBox xFull xTildeFull, rfl⟩)
    have hpartB : ‖a_t x' - expTaylorMultiPoly lam N a_t xTilde' x'‖ ≤
        ‖lam‖ * (∑ γ' ∈ multiDegEqFinset n N,
          ((N : ℝ) / (MultiIndex.factorial (Fin.snoc γ' 0 : MultiIndex (n + 1)) : ℝ)) *
            boxSup (Fin.snoc γ' 0)) * eps ^ (N - 1) * ‖xFull - xTildeFull‖ := by
      have hih := ih hU' ha_t hbox_U'
      have hsum_le : ∑ γ' ∈ multiDegEqFinset n N,
          ((N : ℝ) / (γ'.factorial : ℝ)) *
            sSup ((fun y' ↦ ‖multiExpDeriv lam γ' a_t y'‖) '' coordBox x' xTilde') ≤
          ∑ γ' ∈ multiDegEqFinset n N,
            ((N : ℝ) / (MultiIndex.factorial (Fin.snoc γ' 0 : MultiIndex (n + 1)) : ℝ)) *
              boxSup (Fin.snoc γ' 0) := by
        refine Finset.sum_le_sum fun γ' hγ' ↦ ?_
        have hγ'_eq : γ'.degree = N := mem_multiDegEqFinset.mp hγ'
        have hdeg_le : MultiIndex.degree (Fin.snoc γ' 0 : MultiIndex (n + 1)) ≤ k := by
          rw [multiIndex_degree_snoc]; omega
        rw [show MultiIndex.factorial (Fin.snoc γ' 0 : MultiIndex (n + 1)) = γ'.factorial by
          rw [multiIndex_factorial_snoc, Nat.factorial_zero, mul_one]]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine csSup_le ((nonempty_coordBox x' xTilde').image _) ?_
        rintro _ ⟨y', hy', rfl⟩
        have hsnoc_box : Fin.snoc y' t ∈ coordBox xFull xTildeFull :=
          snoc_mem_coordBox hy' Set.left_mem_uIcc
        dsimp only
        rw [← multiExpDeriv_snoc_zero_apply]
        exact le_csSup (bddAbove_norm_multiExpDeriv_coordBox hU ha lam hdeg_le hsub)
          ⟨Fin.snoc y' t, hsnoc_box, rfl⟩
      have hpow_le : expModulusSup lam ‖x' - xTilde'‖ ^ (N - 1) ≤ eps ^ (N - 1) :=
        pow_le_pow_left₀ (expModulusSup_nonneg lam (norm_nonneg _)) heps_init (N - 1)
      have hsum_nonneg : 0 ≤ ∑ γ' ∈ multiDegEqFinset n N,
          ((N : ℝ) / (MultiIndex.factorial (Fin.snoc γ' 0 : MultiIndex (n + 1)) : ℝ)) *
            boxSup (Fin.snoc γ' 0) := by
        refine Finset.sum_nonneg fun γ' hγ' ↦ ?_
        have hγ'_eq : γ'.degree = N := mem_multiDegEqFinset.mp hγ'
        have hfac_nn : (0 : ℝ) ≤
            (N : ℝ) / (MultiIndex.factorial (Fin.snoc γ' 0 : MultiIndex (n + 1)) : ℝ) := by
          positivity
        exact mul_nonneg hfac_nn (hboxSup_nonneg _ (by rw [multiIndex_degree_snoc]; omega))
      have heps_init_pow_nonneg : 0 ≤ expModulusSup lam ‖x' - xTilde'‖ ^ (N - 1) :=
        pow_nonneg (expModulusSup_nonneg lam (norm_nonneg _)) (N - 1)
      exact hih.trans (by gcongr)
    rw [hrem_decomp]
    calc
      ‖R₁ + (a_t x' - expTaylorMultiPoly lam N a_t xTilde' x')‖
          ≤ ‖R₁‖ + ‖a_t x' - expTaylorMultiPoly lam N a_t xTilde' x'‖ := norm_add_le _ _
      _ ≤ ‖lam‖ * (∑ γ' ∈ multiDegLtFinset n N,
            ((N : ℝ) / (MultiIndex.factorial
              (Fin.snoc γ' (N - γ'.degree) : MultiIndex (n + 1)) : ℝ)) *
              boxSup (Fin.snoc γ' (N - γ'.degree))) * eps ^ (N - 1) * ‖xFull - xTildeFull‖ +
            ‖lam‖ * (∑ γ' ∈ multiDegEqFinset n N,
              ((N : ℝ) / (MultiIndex.factorial (Fin.snoc γ' 0 : MultiIndex (n + 1)) : ℝ)) *
                boxSup (Fin.snoc γ' 0)) * eps ^ (N - 1) * ‖xFull - xTildeFull‖ :=
          add_le_add hpartA hpartB
      _ = ‖lam‖ *
            ((∑ γ' ∈ multiDegLtFinset n N,
                ((N : ℝ) / (MultiIndex.factorial
                  (Fin.snoc γ' (N - γ'.degree) : MultiIndex (n + 1)) : ℝ)) *
                  boxSup (Fin.snoc γ' (N - γ'.degree))) +
              (∑ γ' ∈ multiDegEqFinset n N,
                ((N : ℝ) / (MultiIndex.factorial (Fin.snoc γ' 0 : MultiIndex (n + 1)) : ℝ)) *
                  boxSup (Fin.snoc γ' 0))) *
            eps ^ (N - 1) * ‖xFull - xTildeFull‖ := by ring
      _ = ‖lam‖ * (∑ γ ∈ multiDegEqFinset (n + 1) N,
            ((N : ℝ) / (γ.factorial : ℝ)) * boxSup γ) * eps ^ (N - 1) * ‖xFull - xTildeFull‖ := by
          rw [← sum_multiDegEqFinset_succ n N
            (fun γ : MultiIndex (n + 1) ↦ ((N : ℝ) / (γ.factorial : ℝ)) * boxSup γ)]

private lemma isOpen_univ_pi_fin {n : ℕ} {U : Fin n → Set ℝ} (hUo : ∀ i, IsOpen (U i)) :
    IsOpen (Set.pi Set.univ U) :=
  isOpen_set_pi Set.finite_univ fun i _ ↦ hUo i

private lemma coordBox_subset_univ_pi {n : ℕ} {U : Fin n → Set ℝ}
    (hUc : ∀ i, OrdConnected (U i)) {x xTilde : Fin n → ℝ}
    (hx : x ∈ Set.pi Set.univ U) (hxTilde : xTilde ∈ Set.pi Set.univ U) :
    coordBox x xTilde ⊆ Set.pi Set.univ U := fun _ hy i _ ↦
  (hUc i).uIcc_subset (hx i trivial) (hxTilde i trivial) (mem_coordBox_iff.mp hy i)

/-- Multi-dimensional $\lambda$-exponential Taylor remainder bound on a product of open intervals
$U_1 \times \dots \times U_n \subseteq \mathbb{R}^n$: for $a \in C^k(U_1 \times \dots \times U_n)$,
$\lambda \neq 0$, $1 \le N \le k$, and $x, \tilde{x} \in U_1 \times \dots \times U_n$,
$|a(x) - P_N(x)| \le |\lambda| \left(\sum_{|\gamma| = N} \frac{N}{\gamma!}
\sup_{y \in Q(x, \tilde{x})} |D^{\lambda,(\gamma)} a(y)|\right)
\epsilon(\lambda, \|x - \tilde{x}\|_\infty)^{N - 1} \|x - \tilde{x}\|_\infty$. -/
theorem norm_sub_expTaylorMultiPoly_le_pi {n k : ℕ} {U : Fin n → Set ℝ}
    (hUo : ∀ i, IsOpen (U i)) (hUc : ∀ i, OrdConnected (U i))
    {a : (Fin n → ℝ) → ℂ} (ha : ContDiffOn ℝ k a (Set.pi Set.univ U)) {lam : ℂ} (hlam : lam ≠ 0)
    {N : ℕ} (hN1 : 1 ≤ N) (hNk : N ≤ k) {x xTilde : Fin n → ℝ}
    (hx : x ∈ Set.pi Set.univ U) (hxTilde : xTilde ∈ Set.pi Set.univ U) :
    ‖a x - expTaylorMultiPoly lam N a xTilde x‖ ≤
      ‖lam‖ *
        (∑ γ ∈ multiDegEqFinset n N,
          ((N : ℝ) / (γ.factorial : ℝ)) *
            sSup ((fun y ↦ ‖multiExpDeriv lam γ a y‖) '' coordBox x xTilde)) *
        expModulusSup lam ‖x - xTilde‖ ^ (N - 1) * ‖x - xTilde‖ :=
  norm_sub_expTaylorMultiPoly_le_of_coordBox_subset (isOpen_univ_pi_fin hUo) ha hlam hN1 hNk
    (coordBox_subset_univ_pi hUc hx hxTilde)

/-- Decomposition form of the multivariable $\lambda$-exponential Taylor expansion on a product of
open intervals $U_1 \times \dots \times U_n \subseteq \mathbb{R}^n$: there exists a remainder
$R_N \in \mathbb{C}$ such that $a(x) = P_N(x) + R_N$ and $|R_N|$ satisfies the coordinate-box
modulus estimate. -/
theorem exists_expTaylorMultiRemainder {n k : ℕ} {U : Fin n → Set ℝ}
    (hUo : ∀ i, IsOpen (U i)) (hUc : ∀ i, OrdConnected (U i))
    {a : (Fin n → ℝ) → ℂ} (ha : ContDiffOn ℝ k a (Set.pi Set.univ U)) {lam : ℂ} (hlam : lam ≠ 0)
    {N : ℕ} (hN1 : 1 ≤ N) (hNk : N ≤ k) {x xTilde : Fin n → ℝ}
    (hx : x ∈ Set.pi Set.univ U) (hxTilde : xTilde ∈ Set.pi Set.univ U) :
    ∃ R : ℂ, a x = expTaylorMultiPoly lam N a xTilde x + R ∧
      ‖R‖ ≤
        ‖lam‖ *
          (∑ γ ∈ multiDegEqFinset n N,
            ((N : ℝ) / (γ.factorial : ℝ)) *
              sSup ((fun y ↦ ‖multiExpDeriv lam γ a y‖) '' coordBox x xTilde)) *
          expModulusSup lam ‖x - xTilde‖ ^ (N - 1) * ‖x - xTilde‖ :=
  ⟨a x - expTaylorMultiPoly lam N a xTilde x, by ring,
    norm_sub_expTaylorMultiPoly_le_pi hUo hUc ha hlam hN1 hNk hx hxTilde⟩

end MultiDimTaylorTheorem

end

end Papers.arxiv_2212_03171
