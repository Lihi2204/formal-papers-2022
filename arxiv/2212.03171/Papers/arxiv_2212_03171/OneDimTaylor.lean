module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
André Pedroso Kowacs, "Exponential Taylor Series", arXiv:2212.03171 (v1),
https://arxiv.org/abs/2212.03171. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2212_03171.Operators

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Exponential Taylor Formula and Periodic Modulus Bounds (`arXiv:2212.03171v1`)

This module establishes the one-dimensional $\lambda$-exponential Taylor expansion with explicit
integral remainder, supremum bounds over open line segments and exponential modulus balls, and
periodicity and trigonometric modulus estimates for $\lambda = 2\pi i / T$ from
`arXiv:2212.03171v1` (Theorem 1 and periodic/modulus remarks; Corollary 1 and boundary sharpness
at $T / 6$ live in `OneDimConvergence.lean`).

## Main declarations

- `openSegment_nonempty`, `bddAbove_norm_iterExpDeriv_openSegment`,
  `bddAbove_norm_iterExpDeriv_mul_openSegment`,
  `sSup_pow_norm_exp_sub_one_eq_expModulusSup_pow`: nonemptiness and `BddAbove` guards for
  suprema over open segments $[[x_0, x]]$, and commutation of `sSup` with natural powers on
  symmetric intervals $[-r, r]$.
- `eq_expTaylorPoly_add_expTaylorRemainder_of_uIcc_subset`,
  `norm_expTaylorRemainder_le_sSup_openSegment_of_uIcc_subset`,
  `norm_expTaylorRemainder_le_expModulusSup_of_uIcc_subset`,
  `eq_expTaylorPoly_add_expTaylorRemainder`, `norm_expTaylorRemainder_le_sSup_openSegment`,
  `norm_expTaylorRemainder_le_expModulusSup`, `expTaylor_oneDim`: one-dimensional exponential
  Taylor expansion $a(x) = P_N(x) + R_N(x, x_0)$ and explicit remainder norm estimates on compact
  subintervals and open intervals.
- `periodic_expTaylorPoly_two_pi_I_div`, `expTaylorRemainder_add_period`,
  `periodic_expTaylorRemainder_two_pi_I_div`, `norm_exp_two_pi_I_div_mul_sub_one_eq`,
  `norm_exp_two_pi_I_div_mul_sub_one_le_two`, `norm_exp_two_pi_I_div_mul_sub_one_lt_one`,
  `expModulusSup_two_pi_I_div_lt_one`: $T$-periodicity of the exponential Taylor polynomial and
  remainder for $\lambda = 2\pi i / T$, exact identity
  $|e^{(2\pi i / T)\eta} - 1| = 2|\sin(\pi\eta / T)|$, global bound $\le 2$, and strict bound
  $< 1$ for $|\eta| < |T| / 6$.

## Source correspondence

- `main.tex` (`arXiv:2212.03171v1`):
  - Theorem 1 (`\label{teo1}`, lines 47–72): `openSegment_nonempty`,
    `bddAbove_norm_iterExpDeriv_openSegment`, `bddAbove_norm_iterExpDeriv_mul_openSegment`,
    `sSup_pow_norm_exp_sub_one_eq_expModulusSup_pow`,
    `eq_expTaylorPoly_add_expTaylorRemainder_of_uIcc_subset`,
    `norm_expTaylorRemainder_le_sSup_openSegment_of_uIcc_subset`,
    `norm_expTaylorRemainder_le_expModulusSup_of_uIcc_subset`,
    `eq_expTaylorPoly_add_expTaylorRemainder`, `norm_expTaylorRemainder_le_sSup_openSegment`,
    `norm_expTaylorRemainder_le_expModulusSup`, `expTaylor_oneDim`.
  - Periodic and modulus remarks (line 74): `periodic_expTaylorPoly_two_pi_I_div`,
    `expTaylorRemainder_add_period`, `periodic_expTaylorRemainder_two_pi_I_div`,
    `norm_exp_two_pi_I_div_mul_sub_one_eq`, `norm_exp_two_pi_I_div_mul_sub_one_le_two`,
    `norm_exp_two_pi_I_div_mul_sub_one_lt_one`, `expModulusSup_two_pi_I_div_lt_one`.
-/

namespace Papers.arxiv_2212_03171

public section

open Filter Finset Function Set
open scoped ContDiff Topology

/-! ### 1. Open-segment nonemptiness and `sSup` boundedness guards -/

section SegmentAndModulusGuards

/-- The open line segment $[[x_0, x]] \subseteq \mathbb{R}$ is nonempty for all
$x_0, x \in \mathbb{R}$. -/
theorem openSegment_nonempty (x₀ x : ℝ) : (openSegment ℝ x₀ x).Nonempty := by
  refine ⟨(1 - (1 / 2 : ℝ)) • x₀ + (1 / 2 : ℝ) • x, mem_openSegment_iff_Ioo.mpr ?_⟩
  exact ⟨1 / 2, by norm_num, rfl⟩

private lemma bddAbove_image_openSegment_of_continuousOn {g : ℝ → ℝ} {x₀ x : ℝ}
    (hg : ContinuousOn g (Set.uIcc x₀ x)) : BddAbove (g '' openSegment ℝ x₀ x) := by
  have hsub : openSegment ℝ x₀ x ⊆ Set.uIcc x₀ x :=
    closure_openSegment_real x₀ x ▸ subset_closure
  exact (isCompact_uIcc.image_of_continuousOn hg).bddAbove.mono (Set.image_mono hsub)

private lemma le_sSup_image_openSegment_of_continuousOn {g : ℝ → ℝ} {x₀ x : ℝ}
    (hg : ContinuousOn g (Set.uIcc x₀ x)) {ξ : ℝ} (hξ : ξ ∈ Set.uIcc x₀ x) :
    g ξ ≤ sSup (g '' openSegment ℝ x₀ x) := by
  have hbdd := bddAbove_image_openSegment_of_continuousOn hg
  have hg_cl : ContinuousOn g (closure (openSegment ℝ x₀ x)) := by rwa [closure_openSegment_real]
  have hξ' : ξ ∈ closure (openSegment ℝ x₀ x) := by rwa [closure_openSegment_real]
  exact closure_minimal (fun _ hy ↦ le_csSup hbdd hy) isClosed_Iic
    (hg_cl.image_closure ⟨ξ, hξ', rfl⟩)

/-- For an open set $I \subseteq \mathbb{R}$, $a \in C^k(I)$, $N \le k$, and
$[x_0 \wedge x, x_0 \vee x] \subseteq I$, the set
$\{|D^{\lambda,(N)} a(\xi)| : \xi \in [[x_0, x]]\}$ is bounded above. -/
theorem bddAbove_norm_iterExpDeriv_openSegment {I : Set ℝ} (hIo : IsOpen I)
    {k : ℕ} {a : ℝ → ℂ} (ha : ContDiffOn ℝ k a I) (lam : ℂ) {N : ℕ} (hNk : N ≤ k)
    {x₀ x : ℝ} (hsub : Set.uIcc x₀ x ⊆ I) :
    BddAbove ((fun ξ : ℝ ↦ ‖iterExpDeriv lam N a ξ‖) '' openSegment ℝ x₀ x) :=
  bddAbove_image_openSegment_of_continuousOn
    (continuous_norm.comp_continuousOn
      ((contDiffOn_iterExpDeriv ha hIo lam hNk).continuousOn.mono hsub))

/-- For an open set $I \subseteq \mathbb{R}$, $a \in C^k(I)$, $N \le k$, and
$[x_0 \wedge x, x_0 \vee x] \subseteq I$, the set
$\{|D^{\lambda,(N)} a(\xi)\, (e^{\lambda(x - \xi)} - 1)^{N - 1}| : \xi \in [[x_0, x]]\}$ is
bounded above. -/
theorem bddAbove_norm_iterExpDeriv_mul_openSegment {I : Set ℝ} (hIo : IsOpen I)
    {k : ℕ} {a : ℝ → ℂ} (ha : ContDiffOn ℝ k a I) (lam : ℂ) {N : ℕ} (hNk : N ≤ k)
    {x₀ x : ℝ} (hsub : Set.uIcc x₀ x ⊆ I) :
    BddAbove ((fun ξ : ℝ ↦
      ‖iterExpDeriv lam N a ξ * (Complex.exp (lam * (x - ξ)) - 1) ^ (N - 1)‖) ''
        openSegment ℝ x₀ x) := by
  have hcont_d := (contDiffOn_iterExpDeriv ha hIo lam hNk).continuousOn.mono hsub
  have hcont_e : Continuous (fun ξ : ℝ ↦ (Complex.exp (lam * (x - ξ)) - 1) ^ (N - 1)) := by fun_prop
  exact bddAbove_image_openSegment_of_continuousOn
    (continuous_norm.comp_continuousOn (hcont_d.mul hcont_e.continuousOn))

/-- For $r \ge 0$ and $N \ge 1$, the supremum of $|e^{\lambda \eta} - 1|^{N - 1}$ over
$\eta \in [-r, r]$ equals $\epsilon(\lambda, r)^{N - 1}$. -/
theorem sSup_pow_norm_exp_sub_one_eq_expModulusSup_pow (lam : ℂ) {r : ℝ} (hr : 0 ≤ r)
    {N : ℕ} (hN : 1 ≤ N) :
    sSup ((fun η : ℝ ↦ ‖Complex.exp (lam * η) - 1‖ ^ (N - 1)) '' Set.Icc (-r) r) =
      expModulusSup lam r ^ (N - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [Nat.add_sub_cancel]
  have hne : (Set.Icc (-r) r).Nonempty := ⟨0, by linarith, hr⟩
  have hcont_f : Continuous (fun η : ℝ ↦ ‖Complex.exp (lam * η) - 1‖) := by fun_prop
  have hbdd_pow : BddAbove ((fun η : ℝ ↦ ‖Complex.exp (lam * η) - 1‖ ^ m) '' Set.Icc (-r) r) :=
    (isCompact_Icc.image (hcont_f.pow m)).bddAbove
  apply le_antisymm
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨η, hη, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_exp_sub_one_le_expModulusSup lam hη) m
  · obtain ⟨η₀, hη₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont_f.continuousOn
    have hle_sup : expModulusSup lam r ≤ ‖Complex.exp (lam * η₀) - 1‖ :=
      (expModulusSup_le_iff lam hr).mpr fun z hz ↦ hmax hz
    calc
      expModulusSup lam r ^ m ≤ ‖Complex.exp (lam * η₀) - 1‖ ^ m :=
        pow_le_pow_left₀ (expModulusSup_nonneg lam hr) hle_sup m
      _ ≤ sSup ((fun η : ℝ ↦ ‖Complex.exp (lam * η) - 1‖ ^ m) '' Set.Icc (-r) r) :=
        le_csSup hbdd_pow ⟨η₀, hη₀, rfl⟩

end SegmentAndModulusGuards

/-! ### 2. One-dimensional exponential Taylor expansion and remainder estimates -/

section OneDimTaylorTheorem

private lemma hasDerivAt_exp_sub_one_pow (lam : ℂ) (x t : ℝ) (m : ℕ) :
    HasDerivAt (fun s : ℝ ↦ (Complex.exp (lam * (x - s)) - 1) ^ (m + 1))
      (((m + 1 : ℕ) : ℂ) * (Complex.exp (lam * (x - t)) - 1) ^ m *
        (Complex.exp (lam * (x - t)) * (-lam))) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ (x : ℂ) - (s : ℂ)) (-1 : ℂ) t :=
    ((hasDerivAt_id t).ofReal_comp.const_sub (x : ℂ)).congr_deriv (by simp)
  have hlin : HasDerivAt (fun s : ℝ ↦ lam * ((x : ℂ) - (s : ℂ))) (-lam) t :=
    (hsub.const_mul lam).congr_deriv (by ring)
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (lam * (x - s)) - 1)
      (Complex.exp (lam * (x - t)) * (-lam)) t :=
    ((Complex.hasDerivAt_exp (lam * (x - t))).comp t hlin).sub_const 1
  induction m with
  | zero =>
    simpa only [zero_add, Nat.cast_one, pow_one, pow_zero, one_mul] using hexp
  | succ m ih =>
    have hfn : (fun s : ℝ ↦ (Complex.exp (lam * (x - s)) - 1) ^ (m + 2)) =
        fun s : ℝ ↦ (Complex.exp (lam * (x - s)) - 1) ^ (m + 1) *
          (Complex.exp (lam * (x - s)) - 1) := by
      ext s; rw [pow_succ]
    rw [hfn]
    refine (ih.mul hexp).congr_deriv ?_
    rw [pow_succ]
    push_cast
    ring

private lemma hasDerivAt_expTaylorPoly_center {I : Set ℝ} (hIo : IsOpen I)
    {k : ℕ} {a : ℝ → ℂ} (ha : ContDiffOn ℝ k a I) {lam : ℂ} (hlam : lam ≠ 0)
    (n : ℕ) (hnk : n + 1 ≤ k) (x : ℝ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s : ℝ ↦ expTaylorPoly lam (n + 1) a s x)
      ((lam / (n.factorial : ℂ)) * iterExpDeriv lam (n + 1) a t *
        (Complex.exp (lam * (x - t)) - 1) ^ n) t := by
  induction n with
  | zero =>
    have hpoly : (fun s : ℝ ↦ expTaylorPoly lam 1 a s x) = a := by
      ext s; rw [expTaylorPoly_succ, expTaylorPoly_zero, zero_add, expTaylorTerm_zero]
    have hda : DifferentiableAt ℝ a t :=
      (ha.contDiffAt (hIo.mem_nhds ht)).differentiableAt (by exact_mod_cast (by omega : k ≠ 0))
    have hval : (lam / ((0 : ℕ).factorial : ℂ)) * iterExpDeriv lam 1 a t *
        (Complex.exp (lam * (x - t)) - 1) ^ 0 = deriv a t := by
      rw [iterExpDeriv_one_apply, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one]
      field_simp [hlam]
    rw [hpoly, hval]; exact hda.hasDerivAt
  | succ n ih =>
    let u : ℝ → ℂ := iterExpDeriv lam (n + 1) a
    have hu_cd : ContDiffAt ℝ ((k - (n + 1) : ℕ)) u t :=
      contDiffAt_iterExpDeriv (ha.contDiffAt (hIo.mem_nhds ht)) lam (by omega)
    have hu_diff : HasDerivAt u (deriv u t) t :=
      (hu_cd.differentiableAt (by exact_mod_cast (by omega : k - (n + 1) ≠ 0))).hasDerivAt
    have hterm : HasDerivAt (fun s : ℝ ↦ expTaylorTerm lam a s x (n + 1))
        ((1 / ((n + 1).factorial : ℂ)) *
          (deriv u t * (Complex.exp (lam * (x - t)) - 1) ^ (n + 1) +
            u t * (((n + 1 : ℕ) : ℂ) * (Complex.exp (lam * (x - t)) - 1) ^ n *
              (Complex.exp (lam * (x - t)) * (-lam))))) t := by
      have hfn : (fun s : ℝ ↦ expTaylorTerm lam a s x (n + 1)) = fun s ↦
          (1 / ((n + 1).factorial : ℂ)) * (u s * (Complex.exp (lam * (x - s)) - 1) ^ (n + 1)) := by
        ext s; rw [expTaylorTerm_def, mul_assoc]
      rw [hfn]
      exact (hu_diff.mul (hasDerivAt_exp_sub_one_pow lam x t n)).const_mul _
    have hsum : (fun s : ℝ ↦ expTaylorPoly lam (n + 2) a s x) =
        fun s ↦ expTaylorPoly lam (n + 1) a s x + expTaylorTerm lam a s x (n + 1) :=
      funext fun s ↦ expTaylorPoly_succ lam (n + 1) a s x
    rw [hsum]
    refine ((ih (by omega)).add hterm).congr_deriv ?_
    set w : ℂ := Complex.exp (lam * (x - t)) - 1 with hw_def
    have hexp_eq : Complex.exp (lam * (x - t)) = w + 1 := by simp [hw_def]
    have hfac : ((n + 1).factorial : ℂ) = ((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [iterExpDeriv_succ_apply, hexp_eq, hfac]
    change (lam / (n.factorial : ℂ)) * u t * w ^ n +
        (1 / (((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ))) *
          (deriv u t * w ^ (n + 1) + u t * (((n + 1 : ℕ) : ℂ) * w ^ n * ((w + 1) * -lam))) =
      (lam / (((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ))) *
        ((1 / lam) * deriv u t - ((n + 1 : ℕ) : ℂ) * u t) * w ^ (n + 1)
    field_simp [hlam, hn_ne, hn1_ne]; ring

private lemma convex_combination_mem_uIcc (x₀ x : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (1 - θ) * x₀ + θ * x ∈ Set.uIcc x₀ x := by
  rw [Set.mem_uIcc]
  rcases le_total x₀ x with hle | hge
  · exact Or.inl ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩
  · exact Or.inr ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩

private lemma real_div_factorial_eq (N : ℕ) (hN1 : 1 ≤ N) :
    (N : ℝ) / (N.factorial : ℝ) = 1 / ((N - 1).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN1
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rw [Nat.add_sub_cancel, hfac]
  field_simp [hm_ne, hm1_ne]

/-- One-dimensional $\lambda$-exponential Taylor formula on any closed segment
$[x_0 \wedge x, x_0 \vee x] \subseteq I$ inside an open set $I \subseteq \mathbb{R}$: for
$a \in C^k(I)$, $\lambda \neq 0$, and $1 \le N \le k$,
$a(x) = P_N(x) + R_N(x, x_0)$. -/
theorem eq_expTaylorPoly_add_expTaylorRemainder_of_uIcc_subset {I : Set ℝ} (hIo : IsOpen I)
    {k : ℕ} {a : ℝ → ℂ} (ha : ContDiffOn ℝ k a I) {lam : ℂ} (hlam : lam ≠ 0) {N : ℕ}
    (hN1 : 1 ≤ N) (hNk : N ≤ k) {x₀ x : ℝ} (hsub : Set.uIcc x₀ x ⊆ I) :
    a x = expTaylorPoly lam N a x₀ x + expTaylorRemainder lam N a x x₀ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN1
  let φ : ℝ → ℝ := fun θ ↦ (1 - θ) * x₀ + θ * x
  let G : ℝ → ℂ := fun θ ↦ expTaylorPoly lam (n + 1) a (φ θ) x
  let g : ℝ → ℂ := fun θ ↦
    iterExpDeriv lam (n + 1) a (φ θ) *
      (Complex.exp (lam * (1 - θ) * (x - x₀)) - 1) ^ n * (x - x₀)
  have hφ_mem : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, φ θ ∈ I := by
    intro θ hθ
    rw [Set.uIcc_of_le zero_le_one] at hθ
    exact hsub (convex_combination_mem_uIcc x₀ x hθ)
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G ((lam / (n.factorial : ℂ)) * g θ) θ := by
    intro θ hθ
    have hφ_deriv : HasDerivAt φ (x - x₀) θ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * x₀) (-1 * x₀) θ :=
        ((hasDerivAt_id θ).const_sub (1 : ℝ)).mul_const x₀
      have h2 : HasDerivAt (fun s : ℝ ↦ s * x) (1 * x) θ := (hasDerivAt_id θ).mul_const x
      exact (h1.add h2).congr_deriv (by ring)
    have hF_deriv := hasDerivAt_expTaylorPoly_center hIo ha hlam n hNk x (hφ_mem θ hθ)
    have hcomp := hF_deriv.scomp θ hφ_deriv
    refine hcomp.congr_deriv ?_
    have harg : lam * ((x : ℂ) - (φ θ : ℂ)) = lam * (1 - (θ : ℂ)) * ((x : ℂ) - (x₀ : ℂ)) := by
      dsimp [φ]; push_cast; ring
    rw [Complex.real_smul, Complex.ofReal_sub, harg]
    dsimp [g]
    ring
  have hcont_g : ContinuousOn (fun θ ↦ (lam / (n.factorial : ℂ)) * g θ) (Set.uIcc (0 : ℝ) 1) := by
    have hφ_cont : Continuous φ := by fun_prop
    have hd_cont : ContinuousOn (fun θ ↦ iterExpDeriv lam (n + 1) a (φ θ))
        (Set.uIcc (0 : ℝ) 1) :=
      (contDiffOn_iterExpDeriv ha hIo lam hNk).continuousOn.comp hφ_cont.continuousOn hφ_mem
    have he_cont : Continuous
        (fun θ : ℝ ↦ (Complex.exp (lam * (1 - θ) * (x - x₀)) - 1) ^ n) := by
      fun_prop
    exact continuousOn_const.mul ((hd_cont.mul he_cont.continuousOn).mul continuousOn_const)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_g.intervalIntegrable
  have hG1 : G 1 = a x := by
    have h1 : φ 1 = x := by dsimp [φ]; ring
    dsimp [G]; rw [h1, expTaylorPoly_self lam (Nat.le_add_left 1 n) a x]
  have hG0 : G 0 = expTaylorPoly lam (n + 1) a x₀ x := by
    have h0 : φ 0 = x₀ := by dsimp [φ]; ring
    dsimp [G]; rw [h0]
  rw [hG1, hG0, intervalIntegral.integral_const_mul] at hint
  dsimp only [g, φ] at hint
  rw [expTaylorRemainder_def, Nat.add_sub_cancel, hint]
  ring

/-- Open-segment supremum bound on `expTaylorRemainder` when $[x_0 \wedge x, x_0 \vee x] \subseteq
I$ inside an open set $I \subseteq \mathbb{R}$: for $a \in C^k(I)$ and $1 \le N \le k$,
$|R_N(x, x_0)| \le |\lambda| \frac{N}{N!} \sup_{\xi \in [[x_0, x]]}
|D^{\lambda,(N)} a(\xi)\, (e^{\lambda(x - \xi)} - 1)^{N - 1}|\, |x - x_0|$. -/
theorem norm_expTaylorRemainder_le_sSup_openSegment_of_uIcc_subset {I : Set ℝ} (hIo : IsOpen I)
    {k : ℕ} {a : ℝ → ℂ} (ha : ContDiffOn ℝ k a I) (lam : ℂ) {N : ℕ} (hN1 : 1 ≤ N)
    (hNk : N ≤ k) {x₀ x : ℝ} (hsub : Set.uIcc x₀ x ⊆ I) :
    ‖expTaylorRemainder lam N a x x₀‖ ≤
      ‖lam‖ * ((N : ℝ) / (N.factorial : ℝ)) *
        sSup ((fun ξ : ℝ ↦
          ‖iterExpDeriv lam N a ξ * (Complex.exp (lam * (x - ξ)) - 1) ^ (N - 1)‖) ''
            openSegment ℝ x₀ x) *
        |x - x₀| := by
  let M : ℝ := sSup ((fun ξ : ℝ ↦
    ‖iterExpDeriv lam N a ξ * (Complex.exp (lam * (x - ξ)) - 1) ^ (N - 1)‖) ''
      openSegment ℝ x₀ x)
  have hcont_d : ContinuousOn (iterExpDeriv lam N a) (Set.uIcc x₀ x) :=
    (contDiffOn_iterExpDeriv ha hIo lam hNk).continuousOn.mono hsub
  have hcont_e : Continuous (fun ξ : ℝ ↦ (Complex.exp (lam * (x - ξ)) - 1) ^ (N - 1)) := by
    fun_prop
  have hcont_prod : ContinuousOn
      (fun ξ : ℝ ↦ ‖iterExpDeriv lam N a ξ * (Complex.exp (lam * (x - ξ)) - 1) ^ (N - 1)‖)
      (Set.uIcc x₀ x) :=
    continuous_norm.comp_continuousOn (hcont_d.mul hcont_e.continuousOn)
  have hbound_int : ‖∫ θ in (0 : ℝ)..1,
      iterExpDeriv lam N a ((1 - θ) * x₀ + θ * x) *
        (Complex.exp (lam * (1 - θ) * (x - x₀)) - 1) ^ (N - 1) * (x - x₀)‖ ≤
      M * |x - x₀| := by
    have hstep := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := M * |x - x₀|) (f := fun θ : ℝ ↦
        iterExpDeriv lam N a ((1 - θ) * x₀ + θ * x) *
          (Complex.exp (lam * (1 - θ) * (x - x₀)) - 1) ^ (N - 1) * (x - x₀)) ?_
    · simpa using hstep
    · intro θ hθ
      rw [Set.uIoc_of_le zero_le_one] at hθ
      have hθ_Icc : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2⟩
      let ξ : ℝ := (1 - θ) * x₀ + θ * x
      have hξ : ξ ∈ Set.uIcc x₀ x := convex_combination_mem_uIcc x₀ x hθ_Icc
      have harg : lam * (1 - (θ : ℂ)) * ((x : ℂ) - (x₀ : ℂ)) = lam * ((x : ℂ) - (ξ : ℂ)) := by
        dsimp [ξ]; push_cast; ring
      have hle_M : ‖iterExpDeriv lam N a ξ * (Complex.exp (lam * (x - ξ)) - 1) ^ (N - 1)‖ ≤ M :=
        le_sSup_image_openSegment_of_continuousOn hcont_prod hξ
      have hnorm_sub : ‖((x : ℂ) - (x₀ : ℂ))‖ = |x - x₀| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [norm_mul, harg, hnorm_sub]
      exact mul_le_mul_of_nonneg_right hle_M (abs_nonneg _)
  have hpref : ‖lam / ((N - 1).factorial : ℂ)‖ = ‖lam‖ * ((N : ℝ) / (N.factorial : ℝ)) := by
    rw [norm_div, Complex.norm_natCast, real_div_factorial_eq N hN1, mul_one_div]
  rw [expTaylorRemainder_def, norm_mul, hpref, mul_assoc (‖lam‖ * ((N : ℝ) / (N.factorial : ℝ)))]
  exact mul_le_mul_of_nonneg_left hbound_int (by positivity)

/-- Factorized modulus-supremum bound on `expTaylorRemainder` when
$[x_0 \wedge x, x_0 \vee x] \subseteq I$ inside an open set $I \subseteq \mathbb{R}$: for
$a \in C^k(I)$ and $1 \le N \le k$,
$|R_N(x, x_0)| \le \frac{|\lambda|}{(N - 1)!} \sup_{\xi \in [[x_0, x]]} |D^{\lambda,(N)} a(\xi)|\,
\epsilon(\lambda, |x - x_0|)^{N - 1}\, |x - x_0|$. -/
theorem norm_expTaylorRemainder_le_expModulusSup_of_uIcc_subset {I : Set ℝ} (hIo : IsOpen I)
    {k : ℕ} {a : ℝ → ℂ} (ha : ContDiffOn ℝ k a I) (lam : ℂ) {N : ℕ} (hN1 : 1 ≤ N)
    (hNk : N ≤ k) {x₀ x : ℝ} (hsub : Set.uIcc x₀ x ⊆ I) :
    ‖expTaylorRemainder lam N a x x₀‖ ≤
      (‖lam‖ / ((N - 1).factorial : ℝ)) *
        sSup ((fun ξ : ℝ ↦ ‖iterExpDeriv lam N a ξ‖) '' openSegment ℝ x₀ x) *
        expModulusSup lam |x - x₀| ^ (N - 1) *
        |x - x₀| := by
  have h1 := norm_expTaylorRemainder_le_sSup_openSegment_of_uIcc_subset hIo ha lam hN1 hNk hsub
  have hbdd_d := bddAbove_norm_iterExpDeriv_openSegment hIo ha lam hNk hsub
  have hbdd_pow : BddAbove
      ((fun η : ℝ ↦ ‖Complex.exp (lam * η) - 1‖ ^ (N - 1)) ''
        Set.Icc (-|x - x₀|) |x - x₀|) := by
    have hcont : Continuous (fun η : ℝ ↦ ‖Complex.exp (lam * η) - 1‖ ^ (N - 1)) := by fun_prop
    exact (isCompact_Icc.image hcont).bddAbove
  have hsup_le : sSup ((fun ξ : ℝ ↦
        ‖iterExpDeriv lam N a ξ * (Complex.exp (lam * (x - ξ)) - 1) ^ (N - 1)‖) ''
          openSegment ℝ x₀ x) ≤
      sSup ((fun ξ : ℝ ↦ ‖iterExpDeriv lam N a ξ‖) '' openSegment ℝ x₀ x) *
        expModulusSup lam |x - x₀| ^ (N - 1) := by
    rw [← sSup_pow_norm_exp_sub_one_eq_expModulusSup_pow lam (abs_nonneg (x - x₀)) hN1]
    refine csSup_le ((openSegment_nonempty x₀ x).image _) ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    have hξ_uIcc : ξ ∈ Set.uIcc x₀ x := closure_openSegment_real x₀ x ▸ subset_closure hξ
    have habs : |x - ξ| ≤ |x - x₀| := by
      rcases le_total x₀ x with hle | hge
      · rw [Set.uIcc_of_le hle] at hξ_uIcc
        rw [abs_of_nonneg (by linarith [hξ_uIcc.2]), abs_of_nonneg (by linarith)]
        linarith [hξ_uIcc.1]
      · rw [Set.uIcc_of_ge hge] at hξ_uIcc
        rw [abs_of_nonpos (by linarith [hξ_uIcc.1]), abs_of_nonpos (by linarith)]
        linarith [hξ_uIcc.2]
    have hd_le := le_csSup hbdd_d ⟨ξ, hξ, rfl⟩
    have he_le : ‖Complex.exp (lam * (x - ξ)) - 1‖ ^ (N - 1) ≤
        sSup ((fun η : ℝ ↦ ‖Complex.exp (lam * η) - 1‖ ^ (N - 1)) ''
          Set.Icc (-|x - x₀|) |x - x₀|) := by
      simpa only [Complex.ofReal_sub] using le_csSup hbdd_pow ⟨x - ξ, abs_le.mp habs, rfl⟩
    obtain ⟨ξ₀, hξ₀⟩ := openSegment_nonempty x₀ x
    have hsup_d_nonneg := (norm_nonneg _).trans (le_csSup hbdd_d ⟨ξ₀, hξ₀, rfl⟩)
    dsimp only; rw [norm_mul, norm_pow]
    exact mul_le_mul hd_le he_le (by positivity) hsup_d_nonneg
  have hfac := real_div_factorial_eq N hN1
  refine h1.trans ?_
  calc
    ‖lam‖ * ((N : ℝ) / (N.factorial : ℝ)) *
        sSup ((fun ξ : ℝ ↦
          ‖iterExpDeriv lam N a ξ * (Complex.exp (lam * (x - ξ)) - 1) ^ (N - 1)‖) ''
            openSegment ℝ x₀ x) * |x - x₀|
        ≤ ‖lam‖ * ((N : ℝ) / (N.factorial : ℝ)) *
            (sSup ((fun ξ : ℝ ↦ ‖iterExpDeriv lam N a ξ‖) '' openSegment ℝ x₀ x) *
              expModulusSup lam |x - x₀| ^ (N - 1)) * |x - x₀| := by gcongr
    _ = (‖lam‖ / ((N - 1).factorial : ℝ)) *
          sSup ((fun ξ : ℝ ↦ ‖iterExpDeriv lam N a ξ‖) '' openSegment ℝ x₀ x) *
          expModulusSup lam |x - x₀| ^ (N - 1) * |x - x₀| := by rw [hfac]; ring

/-- One-dimensional $\lambda$-exponential Taylor expansion on an open interval $I \subseteq
\mathbb{R}$: for $a \in C^k(I)$, $\lambda \neq 0$, $1 \le N \le k$, and $x_0, x \in I$,
$a(x) = P_N(x) + R_N(x, x_0)$. -/
theorem eq_expTaylorPoly_add_expTaylorRemainder {I : Set ℝ} (hIo : IsOpen I)
    (hIc : OrdConnected I) {k : ℕ} {a : ℝ → ℂ} (ha : ContDiffOn ℝ k a I) {lam : ℂ}
    (hlam : lam ≠ 0) {N : ℕ} (hN1 : 1 ≤ N) (hNk : N ≤ k) {x₀ x : ℝ} (hx₀ : x₀ ∈ I)
    (hx : x ∈ I) :
    a x = expTaylorPoly lam N a x₀ x + expTaylorRemainder lam N a x x₀ :=
  eq_expTaylorPoly_add_expTaylorRemainder_of_uIcc_subset hIo ha hlam hN1 hNk
    (hIc.uIcc_subset hx₀ hx)

/-- Open-segment supremum bound on `expTaylorRemainder` over an open interval $I \subseteq
\mathbb{R}$ for $a \in C^k(I)$, $1 \le N \le k$, and $x_0, x \in I$. -/
theorem norm_expTaylorRemainder_le_sSup_openSegment {I : Set ℝ} (hIo : IsOpen I)
    (hIc : OrdConnected I) {k : ℕ} {a : ℝ → ℂ} (ha : ContDiffOn ℝ k a I) (lam : ℂ)
    {N : ℕ} (hN1 : 1 ≤ N) (hNk : N ≤ k) {x₀ x : ℝ} (hx₀ : x₀ ∈ I) (hx : x ∈ I) :
    ‖expTaylorRemainder lam N a x x₀‖ ≤
      ‖lam‖ * ((N : ℝ) / (N.factorial : ℝ)) *
        sSup ((fun ξ : ℝ ↦
          ‖iterExpDeriv lam N a ξ * (Complex.exp (lam * (x - ξ)) - 1) ^ (N - 1)‖) ''
            openSegment ℝ x₀ x) *
        |x - x₀| :=
  norm_expTaylorRemainder_le_sSup_openSegment_of_uIcc_subset hIo ha lam hN1 hNk
    (hIc.uIcc_subset hx₀ hx)

/-- Factorized modulus-supremum bound on `expTaylorRemainder` over an open interval $I \subseteq
\mathbb{R}$ for $a \in C^k(I)$, $1 \le N \le k$, and $x_0, x \in I$. -/
theorem norm_expTaylorRemainder_le_expModulusSup {I : Set ℝ} (hIo : IsOpen I)
    (hIc : OrdConnected I) {k : ℕ} {a : ℝ → ℂ} (ha : ContDiffOn ℝ k a I) (lam : ℂ)
    {N : ℕ} (hN1 : 1 ≤ N) (hNk : N ≤ k) {x₀ x : ℝ} (hx₀ : x₀ ∈ I) (hx : x ∈ I) :
    ‖expTaylorRemainder lam N a x x₀‖ ≤
      (‖lam‖ / ((N - 1).factorial : ℝ)) *
        sSup ((fun ξ : ℝ ↦ ‖iterExpDeriv lam N a ξ‖) '' openSegment ℝ x₀ x) *
        expModulusSup lam |x - x₀| ^ (N - 1) *
        |x - x₀| :=
  norm_expTaylorRemainder_le_expModulusSup_of_uIcc_subset hIo ha lam hN1 hNk
    (hIc.uIcc_subset hx₀ hx)

/-- Combined one-dimensional $\lambda$-exponential Taylor expansion and remainder bounds on an open
interval $I \subseteq \mathbb{R}$ for $a \in C^k(I)$, $\lambda \neq 0$, $1 \le N \le k$, and
$x_0, x \in I$. -/
theorem expTaylor_oneDim {I : Set ℝ} (hIo : IsOpen I) (hIc : OrdConnected I)
    {k : ℕ} {a : ℝ → ℂ} (ha : ContDiffOn ℝ k a I) {lam : ℂ} (hlam : lam ≠ 0)
    {N : ℕ} (hN1 : 1 ≤ N) (hNk : N ≤ k) {x₀ x : ℝ} (hx₀ : x₀ ∈ I) (hx : x ∈ I) :
    a x = expTaylorPoly lam N a x₀ x + expTaylorRemainder lam N a x x₀ ∧
      ‖expTaylorRemainder lam N a x x₀‖ ≤
        ‖lam‖ * ((N : ℝ) / (N.factorial : ℝ)) *
          sSup ((fun ξ : ℝ ↦
            ‖iterExpDeriv lam N a ξ * (Complex.exp (lam * (x - ξ)) - 1) ^ (N - 1)‖) ''
              openSegment ℝ x₀ x) *
          |x - x₀| ∧
      ‖expTaylorRemainder lam N a x x₀‖ ≤
        (‖lam‖ / ((N - 1).factorial : ℝ)) *
          sSup ((fun ξ : ℝ ↦ ‖iterExpDeriv lam N a ξ‖) '' openSegment ℝ x₀ x) *
          expModulusSup lam |x - x₀| ^ (N - 1) *
          |x - x₀| :=
  ⟨eq_expTaylorPoly_add_expTaylorRemainder hIo hIc ha hlam hN1 hNk hx₀ hx,
    norm_expTaylorRemainder_le_sSup_openSegment hIo hIc ha lam hN1 hNk hx₀ hx,
    norm_expTaylorRemainder_le_expModulusSup hIo hIc ha lam hN1 hNk hx₀ hx⟩

end OneDimTaylorTheorem

/-! ### 3. Periodicity and trigonometric modulus bounds for $\lambda = 2\pi i / T$ -/

section PeriodicAndModulusBounds

private lemma two_pi_I_div_ne_zero {T : ℝ} (hT : T ≠ 0) :
    (2 * Real.pi * Complex.I / (T : ℂ)) ≠ 0 := by
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact div_ne_zero (mul_ne_zero h2pi Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hT)

/-- For $T \neq 0$, the exponential Taylor polynomial $x \mapsto P_N(x)$ with frequency
$\lambda = 2\pi i / T$ is $T$-periodic for every $N \in \mathbb{N}$, $a : \mathbb{R} \to
\mathbb{C}$, and center $x_0 \in \mathbb{R}$. -/
theorem periodic_expTaylorPoly_two_pi_I_div {T : ℝ} (hT : T ≠ 0) (N : ℕ) (a : ℝ → ℂ) (x₀ : ℝ) :
    Function.Periodic (fun x ↦ expTaylorPoly (2 * Real.pi * Complex.I / T) N a x₀ x) T := by
  intro x; dsimp only
  have hTℂ : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  rw [expTaylorPoly_def, expTaylorPoly_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [expTaylorTerm_def, expTaylorTerm_def]
  have harg : (2 * Real.pi * Complex.I / (T : ℂ)) * (((x + T : ℝ) : ℂ) - (x₀ : ℂ)) =
      (2 * Real.pi * Complex.I / (T : ℂ)) * ((x : ℂ) - (x₀ : ℂ)) + 2 * Real.pi * Complex.I := by
    push_cast
    calc
      (2 * Real.pi * Complex.I / (T : ℂ)) * ((x : ℂ) + (T : ℂ) - (x₀ : ℂ))
          = (2 * Real.pi * Complex.I / (T : ℂ)) * ((x : ℂ) - (x₀ : ℂ)) +
              (2 * Real.pi * Complex.I / (T : ℂ)) * (T : ℂ) := by ring
      _ = (2 * Real.pi * Complex.I / (T : ℂ)) * ((x : ℂ) - (x₀ : ℂ)) +
            2 * Real.pi * Complex.I := by rw [div_mul_cancel₀ _ hTℂ]
  rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Joint translation invariance of `expTaylorRemainder`: if $a$ is $T$-periodic, then
$R_N(x + T, x_0 + T) = R_N(x, x_0)$. -/
theorem expTaylorRemainder_add_period (lam : ℂ) (N : ℕ) {a : ℝ → ℂ} {T : ℝ}
    (hper : Function.Periodic a T) (x x₀ : ℝ) :
    expTaylorRemainder lam N a (x + T) (x₀ + T) = expTaylorRemainder lam N a x x₀ := by
  rw [expTaylorRemainder_def, expTaylorRemainder_def]; congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hcomb : (1 - θ) * (x₀ + T) + θ * (x + T) = ((1 - θ) * x₀ + θ * x) + T := by ring
  have hsub : ((x + T : ℝ) : ℂ) - ((x₀ + T : ℝ) : ℂ) = (x : ℂ) - (x₀ : ℂ) := by push_cast; ring
  rw [hcomb, periodic_iterExpDeriv hper lam N ((1 - θ) * x₀ + θ * x), hsub]

/-- For $T \neq 0$, if $a \in C^k(\mathbb{R})$ is $T$-periodic and $1 \le N \le k$, then the
remainder $x \mapsto R_N(x, x_0)$ with $\lambda = 2\pi i / T$ is $T$-periodic. -/
theorem periodic_expTaylorRemainder_two_pi_I_div {T : ℝ} (hT : T ≠ 0) {k N : ℕ} {a : ℝ → ℂ}
    (ha : ContDiff ℝ k a) (hper : Function.Periodic a T) (hN1 : 1 ≤ N) (hNk : N ≤ k) (x₀ : ℝ) :
    Function.Periodic (fun x ↦ expTaylorRemainder (2 * Real.pi * Complex.I / T) N a x x₀) T := by
  intro x
  let lam : ℂ := 2 * Real.pi * Complex.I / T
  have hlam : lam ≠ 0 := two_pi_I_div_ne_zero hT
  have ha_on : ContDiffOn ℝ k a Set.univ := contDiffOn_univ.mpr ha
  have hxT := eq_expTaylorPoly_add_expTaylorRemainder isOpen_univ ordConnected_univ ha_on hlam hN1
    hNk (Set.mem_univ x₀) (Set.mem_univ (x + T))
  have hx := eq_expTaylorPoly_add_expTaylorRemainder isOpen_univ ordConnected_univ ha_on hlam hN1
    hNk (Set.mem_univ x₀) (Set.mem_univ x)
  have hpoly : expTaylorPoly lam N a x₀ (x + T) = expTaylorPoly lam N a x₀ x :=
    periodic_expTaylorPoly_two_pi_I_div hT N a x₀ x
  have hcomb := hxT.symm.trans ((hper x).trans hx)
  rw [hpoly] at hcomb; exact add_left_cancel hcomb

private lemma norm_exp_two_mul_I_sub_one (θ : ℝ) :
    ‖Complex.exp (2 * (θ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin θ| := by
  have hfac : Complex.exp (2 * (θ : ℂ) * Complex.I) - 1 = Complex.exp ((θ : ℂ) * Complex.I) *
      (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add,
      show (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 2 * (θ : ℂ) * Complex.I by ring,
      show (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
  have hsin : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I) =
      2 * (Real.sin θ : ℂ) * Complex.I := by
    have hp : Complex.exp ((θ : ℂ) * Complex.I) =
        (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      simpa only [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (θ : ℂ)
    have hm' := Complex.exp_mul_I ((-θ : ℝ) : ℂ)
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg, Complex.ofReal_neg] at hm'
    rw [hp, hm']; ring
  rw [hfac, hsin, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]

/-- Exact modulus formula $|e^{(2\pi i / T)\eta} - 1| = 2|\sin(\pi\eta / T)|$ for $T \neq 0$ and
$\eta \in \mathbb{R}$. -/
theorem norm_exp_two_pi_I_div_mul_sub_one_eq {T : ℝ} (hT : T ≠ 0) (η : ℝ) :
    ‖Complex.exp ((2 * Real.pi * Complex.I / T) * η) - 1‖ = 2 * |Real.sin (Real.pi * η / T)| := by
  have hTℂ : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have harg : (2 * Real.pi * Complex.I / (T : ℂ)) * (η : ℂ) =
      2 * ((Real.pi * η / T : ℝ) : ℂ) * Complex.I := by
    apply mul_right_cancel₀ hTℂ
    calc
      (2 * Real.pi * Complex.I / (T : ℂ)) * (η : ℂ) * (T : ℂ)
          = (2 * Real.pi * Complex.I / (T : ℂ)) * (T : ℂ) * (η : ℂ) := by ring
      _ = 2 * Real.pi * Complex.I * (η : ℂ) := by rw [div_mul_cancel₀ _ hTℂ]
      _ = 2 * (((Real.pi * η / T) * T : ℝ) : ℂ) * Complex.I := by
            rw [div_mul_cancel₀ _ hT]; push_cast; ring
      _ = 2 * ((Real.pi * η / T : ℝ) : ℂ) * Complex.I * (T : ℂ) := by push_cast; ring
  rw [harg, norm_exp_two_mul_I_sub_one]

/-- Global modulus bound $|e^{(2\pi i / T)\eta} - 1| \le 2$ for $T \neq 0$ and $\eta \in
\mathbb{R}$. -/
theorem norm_exp_two_pi_I_div_mul_sub_one_le_two {T : ℝ} (hT : T ≠ 0) (η : ℝ) :
    ‖Complex.exp ((2 * Real.pi * Complex.I / T) * η) - 1‖ ≤ 2 := by
  rw [norm_exp_two_pi_I_div_mul_sub_one_eq hT η]
  linarith [Real.abs_sin_le_one (Real.pi * η / T)]

/-- Strict modulus bound $|e^{(2\pi i / T)\eta} - 1| < 1$ whenever $T \neq 0$ and
$|\eta| < |T| / 6$. -/
theorem norm_exp_two_pi_I_div_mul_sub_one_lt_one {T : ℝ} (hT : T ≠ 0) {η : ℝ}
    (hη : |η| < |T| / 6) :
    ‖Complex.exp ((2 * Real.pi * Complex.I / T) * η) - 1‖ < 1 := by
  rw [norm_exp_two_pi_I_div_mul_sub_one_eq hT η]
  let θ : ℝ := |Real.pi * η / T|
  have hθ0 : 0 ≤ θ := abs_nonneg _
  have hθ_eq : θ = Real.pi * |η| / |T| := by
    dsimp [θ]; rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]
  have hθ_lt : θ < Real.pi / 6 := by
    rw [hθ_eq, div_lt_iff₀ (abs_pos.mpr hT)]
    linarith [mul_lt_mul_of_pos_left hη Real.pi_pos]
  have hsin_abs : |Real.sin (Real.pi * η / T)| = |Real.sin θ| := by
    dsimp [θ]
    rcases le_total 0 (Real.pi * η / T) with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, Real.sin_neg, abs_neg]
  have hsin_nonneg : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin θ < Real.sin (Real.pi / 6) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      hθ_lt
  rw [Real.sin_pi_div_six] at hsin_lt
  rw [hsin_abs, abs_of_nonneg hsin_nonneg]; linarith

/-- For $T > 0$ and $0 \le r < T / 6$, the exponential modulus supremum satisfies
$\epsilon(2\pi i / T, r) < 1$. -/
theorem expModulusSup_two_pi_I_div_lt_one {T r : ℝ} (hT : 0 < T) (hr0 : 0 ≤ r)
    (hr : r < T / 6) :
    expModulusSup (2 * Real.pi * Complex.I / T) r < 1 := by
  let f : ℝ → ℝ := fun z ↦ ‖Complex.exp ((2 * Real.pi * Complex.I / T) * z) - 1‖
  have hne : (Set.Icc (-r) r).Nonempty := ⟨0, by linarith, hr0⟩
  have hcont : Continuous f := by fun_prop
  obtain ⟨η₀, hη₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  have hle : expModulusSup (2 * Real.pi * Complex.I / T) r ≤ f η₀ :=
    (expModulusSup_le_iff (2 * Real.pi * Complex.I / T) hr0).mpr fun z hz ↦ hmax hz
  have hη₀_lt : |η₀| < |T| / 6 := by
    rw [abs_of_pos hT]
    exact (abs_le.mpr hη₀).trans_lt hr
  exact hle.trans_lt (norm_exp_two_pi_I_div_mul_sub_one_lt_one hT.ne' hη₀_lt)

end PeriodicAndModulusBounds

end

end Papers.arxiv_2212_03171
