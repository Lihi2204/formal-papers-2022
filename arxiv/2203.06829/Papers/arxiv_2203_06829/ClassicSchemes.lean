module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Ju, Xiao Li, Zhonghua Qiao,
   "Stabilized Exponential-SAV Schemes Preserving Energy Dissipation Law and Maximum Bound
   Principle for The Allen–Cahn Type Equations", arXiv:2203.06829 (arXiv:2203.06829v1),
   https://arxiv.org/abs/2203.06829, DOI: https://doi.org/10.1007/s10915-022-01921-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06829.ContinuousProblem
public import Papers.arxiv_2203_06829.SpatialDiscretization

/-!
# Space-Discrete Allen–Cahn Problem and Classic / Exponential SAV Schemes

Semidiscrete 2D periodic Allen–Cahn ODE theory and fully discrete classic SAV and exponential SAV
(ESAV) time-stepping schemes from Section 2 and Section 3 of Ju–Li–Qiao (`arXiv:2203.06829v1`):

1. **Space-discrete Allen–Cahn system**: nodal ODE trajectories on `ZMod M × ZMod M`, exact
   discrete energy dissipation law (both on value domains and globally), and the semidiscrete
   maximum bound principle via finite-dimensional exponential-barrier maximum-point analysis.
2. **Classic SAV schemes**: quadratic modified energy, first-order stabilized SAV1 scheme, and
   Crank–Nicolson second-order SAV2 predictor–corrector scheme, together with unique linear
   solvability via SPD rank-one elimination and unconditional modified-energy dissipation.
3. **Exponential SAV schemes**: logarithmic modified energy, first-order ESAV1 scheme, and
   second-order ESAV2 predictor–corrector scheme, together with positivity-guarded unique
   solvability and unconditional modified-energy dissipation.
4. **Non-vacuity and MBP failure counterexamples**: explicit spatially non-constant semidiscrete
   eigenmode witness satisfying energy dissipation and the MBP, alongside explicit double-well
   counterexamples under standard Lean axioms showing that neither classic SAV1 nor ESAV1
   preserves the discrete MBP even at the sharp threshold $\kappa = \|f'\|_{C[-\beta, \beta]}$.

## Main declarations

* **Space-discrete Allen–Cahn ODE, energy dissipation, and MBP**:
  `IsSemidiscreteAllenCahnSolution`, `isSemidiscreteAllenCahnSolution_iff`,
  `hasDerivAt_discreteAllenCahnEnergy_on_open`, `hasDerivAt_discreteAllenCahnEnergy`,
  `deriv_discreteAllenCahnEnergy_le_zero`, `discreteAllenCahnEnergy_antitone_on_open`,
  `discreteAllenCahnEnergy_antitone`, `semidiscrete_allenCahn_mbp_on_interval`,
  `semidiscrete_allenCahn_mbp`.
* **Classic SAV schemes**:
  `classicSAVModifiedEnergy`, `classicSAVModifiedEnergy_sqrt`, `IsClassicSAV1Step`,
  `existsUnique_classicSAV1Step`, `classicSAV1_modifiedEnergy_sub`,
  `classicSAV1_modifiedEnergy_le`, `IsClassicSAV2Predictor`, `existsUnique_classicSAV2Predictor`,
  `IsClassicSAV2Step`, `existsUnique_classicSAV2Step`, `classicSAV2_modifiedEnergy_sub`,
  `classicSAV2_modifiedEnergy_le`.
* **Exponential SAV schemes**:
  `esavModifiedEnergy`, `esavModifiedEnergy_exp`, `IsESAV1Step`, `existsUnique_esav1Step`,
  `esav1_modifiedEnergy_sub`, `esav1_modifiedEnergy_le`, `IsESAV2PredictorStep`,
  `isESAV2PredictorStep_iff_isESAV1Step_half`, `existsUnique_esav2PredictorStep`,
  `IsESAV2Step`, `existsUnique_esav2Step`, `esav2_modifiedEnergy_sub`,
  `esav2_modifiedEnergy_le`.
* **Non-vacuity witnesses and MBP failure counterexamples**:
  `semidiscreteEigenmode`, `isSemidiscreteAllenCahnSolution_semidiscreteEigenmode`,
  `semidiscreteEigenmode_energy_and_mbp`, `classicSAV1_doubleWell_not_mbp`,
  `esav1_doubleWell_not_mbp`.

## Source correspondence

* `sESAV_MBP_rev1.tex`:
  * Space-discrete Allen–Cahn ODE (Eq. (2.1), lines 354–360), semidiscrete energy
    dissipation (Eq. (2.2), lines 360–368), and semidiscrete MBP (lines 369–370):
    `IsSemidiscreteAllenCahnSolution`, `hasDerivAt_discreteAllenCahnEnergy_on_open`,
    `hasDerivAt_discreteAllenCahnEnergy`, `discreteAllenCahnEnergy_antitone_on_open`,
    `discreteAllenCahnEnergy_antitone`, `semidiscrete_allenCahn_mbp_on_interval`,
    `semidiscrete_allenCahn_mbp`.
  * Classic SAV schemes (Section 2.2, lines 395–473): `classicSAVModifiedEnergy`,
    `IsClassicSAV1Step`, `existsUnique_classicSAV1Step`, `classicSAV1_modifiedEnergy_sub`,
    `classicSAV1_modifiedEnergy_le`, `IsClassicSAV2Predictor`, `existsUnique_classicSAV2Predictor`,
    `IsClassicSAV2Step`, `existsUnique_classicSAV2Step`, `classicSAV2_modifiedEnergy_sub`,
    `classicSAV2_modifiedEnergy_le`.
  * Exponential SAV schemes (Section 2.3, lines 479–551): `esavModifiedEnergy`, `IsESAV1Step`,
    `existsUnique_esav1Step`, `esav1_modifiedEnergy_sub`, `esav1_modifiedEnergy_le`,
    `IsESAV2PredictorStep`, `existsUnique_esav2PredictorStep`, `IsESAV2Step`,
    `existsUnique_esav2Step`, `esav2_modifiedEnergy_sub`, `esav2_modifiedEnergy_le`.
  * Failure of the discrete maximum bound principle for classic SAV1 and ESAV1
    (Remark 3, lines 775–798): `classicSAV1_doubleWell_not_mbp`,
    `esav1_doubleWell_not_mbp`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix
open Set Filter Topology

namespace Papers.arxiv_2203_06829

/-! ### 1. Space-Discrete Allen–Cahn System, Energy Dissipation, and Semidiscrete MBP -/

section SemidiscreteAllenCahn

/-- Trajectory $u_h : \mathbb{R} \to (\mathrm{ZMod}\, M \times \mathrm{ZMod}\, M \to \mathbb{R})$
solving the space-discrete periodic Allen–Cahn ODE system
$\frac{\mathrm{d} u_h}{\mathrm{d} t} = \varepsilon^2 \Delta_h u_h + f(u_h)$ on $(0, T]$ with
initial grid state `uInit` and componentwise continuity on $[0, T]$. -/
structure IsSemidiscreteAllenCahnSolution (L T ε : ℝ) (M : ℕ) [NeZero M]
    (f : ℝ → ℝ) (uInit : ZMod M × ZMod M → ℝ)
    (u : ℝ → ZMod M × ZMod M → ℝ) : Prop where
  /-- Componentwise continuity of the grid trajectory on `[0, T]`. -/
  continuousOn : ∀ p : ZMod M × ZMod M, ContinuousOn (fun t ↦ u t p) (Set.Icc 0 T)
  /-- Initial condition $u_h(0) = u_{\mathrm{init}}$. -/
  init : u 0 = uInit
  /-- Pointwise space-discrete Allen–Cahn ODE on $(0, T]$. -/
  ode : ∀ t ∈ Set.Ioc 0 T, ∀ p : ZMod M × ZMod M,
    HasDerivAt (fun s ↦ u s p) (ε ^ 2 * discreteLaplacian L M (u t) p + f (u t p)) t

/-- Logical characterization of `IsSemidiscreteAllenCahnSolution`. -/
theorem isSemidiscreteAllenCahnSolution_iff (L T ε : ℝ) (M : ℕ) [NeZero M]
    (f : ℝ → ℝ) (uInit : ZMod M × ZMod M → ℝ) (u : ℝ → ZMod M × ZMod M → ℝ) :
    IsSemidiscreteAllenCahnSolution L T ε M f uInit u ↔
      (∀ p : ZMod M × ZMod M, ContinuousOn (fun t ↦ u t p) (Set.Icc 0 T)) ∧
        u 0 = uInit ∧
        ∀ t ∈ Set.Ioc 0 T, ∀ p : ZMod M × ZMod M,
          HasDerivAt (fun s ↦ u s p) (ε ^ 2 * discreteLaplacian L M (u t) p + f (u t p)) t :=
  ⟨fun h ↦ ⟨h.continuousOn, h.init, h.ode⟩, fun ⟨hc, hi, ho⟩ ↦ ⟨hc, hi, ho⟩⟩
private lemma discreteVecInner_discreteGrad_eq_sum {L : ℝ} {M : ℕ} [NeZero M] (hL : 0 < L)
    (v w : ZMod M × ZMod M → ℝ) :
    discreteVecInner L M (discreteGrad L M v) (discreteGrad L M w) =
      ∑ p : ZMod M × ZMod M,
        ((v (p.1 + 1, p.2) - v p) * (w (p.1 + 1, p.2) - w p) +
          (v (p.1, p.2 + 1) - v p) * (w (p.1, p.2 + 1) - w p)) := by
  have hh : meshStep L M ≠ 0 := (meshStep_pos hL).ne'
  rw [discreteVecInner_def, discreteInner_def, discreteInner_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [discreteGrad_fst, discreteGrad_fst, discreteGrad_snd, discreteGrad_snd]; field_simp [hh]
private lemma continuousOn_finset_sum_real {α : Type*} (s : Finset α) {S : Set ℝ}
    {g : α → ℝ → ℝ} (hg : ∀ a ∈ s, ContinuousOn (g a) S) :
    ContinuousOn (fun t ↦ ∑ a ∈ s, g a t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuousOn_const
  | insert a s' ha ih =>
      have hEq : (fun t ↦ ∑ b ∈ insert a s', g b t) = fun t ↦ g a t + ∑ b ∈ s', g b t :=
        funext fun _ ↦ Finset.sum_insert ha
      rw [hEq]
      exact (hg a (Finset.mem_insert_self a s')).add
        (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

/-- **Semidiscrete energy dissipation law (value-domain version)**: if $0 < L$, $F' = -f$ on a set
$U \subseteq \mathbb{R}$, and a space-discrete Allen–Cahn solution $u$ takes values in $U$ on
$(0, T]$, then at every $t \in (0, T]$ the discrete Allen–Cahn energy has exact time derivative
$-\|\varepsilon^2 \Delta_h u(t) + f(u(t))\|^2 \le 0$. -/
theorem hasDerivAt_discreteAllenCahnEnergy_on_open
    {L T ε : ℝ} {M : ℕ} [NeZero M] {U : Set ℝ} {F f : ℝ → ℝ}
    {uInit : ZMod M × ZMod M → ℝ} {u : ℝ → ZMod M × ZMod M → ℝ}
    (hL : 0 < L) (hFf : ∀ x ∈ U, HasDerivAt F (-f x) x)
    (hu : IsSemidiscreteAllenCahnSolution L T ε M f uInit u)
    (huMem : ∀ t ∈ Set.Ioc 0 T, ∀ p : ZMod M × ZMod M, u t p ∈ U)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    HasDerivAt (fun s ↦ discreteAllenCahnEnergy L M ε F (u s))
      (-(discreteL2Norm L M (fun p ↦ ε ^ 2 * discreteLaplacian L M (u t) p + f (u t p))) ^ 2)
      t := by
  let ut : ZMod M × ZMod M → ℝ := fun p ↦ ε ^ 2 * discreteLaplacian L M (u t) p + f (u t p)
  have hode : ∀ p : ZMod M × ZMod M, HasDerivAt (fun s ↦ u s p) (ut p) t := hu.ode t ht
  have hdirEq : (fun s ↦ (discreteVecL2Norm L M (discreteGrad L M (u s))) ^ 2) =
      fun s ↦ ∑ p : ZMod M × ZMod M,
        ((u s (p.1 + 1, p.2) - u s p) ^ 2 + (u s (p.1, p.2 + 1) - u s p) ^ 2) := by
    ext s
    rw [← discreteVecInner_self_eq_sq, discreteVecInner_discreteGrad_eq_sum hL (u s) (u s)]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdirDeriv : HasDerivAt
      (fun s ↦ (discreteVecL2Norm L M (discreteGrad L M (u s))) ^ 2)
      (2 * discreteVecInner L M (discreteGrad L M (u t)) (discreteGrad L M ut)) t := by
    rw [hdirEq, discreteVecInner_discreteGrad_eq_sum hL (u t) ut, Finset.mul_sum]
    refine HasDerivAt.fun_sum fun p _ ↦ ?_
    have h1 := (((hode (p.1 + 1, p.2)).sub (hode p)).pow 2).congr_deriv
      (show 2 * (u t (p.1 + 1, p.2) - u t p) ^ (2 - 1) * (ut (p.1 + 1, p.2) - ut p) =
        2 * (u t (p.1 + 1, p.2) - u t p) * (ut (p.1 + 1, p.2) - ut p) by ring)
    have h2 := (((hode (p.1, p.2 + 1)).sub (hode p)).pow 2).congr_deriv
      (show 2 * (u t (p.1, p.2 + 1) - u t p) ^ (2 - 1) * (ut (p.1, p.2 + 1) - ut p) =
        2 * (u t (p.1, p.2 + 1) - u t p) * (ut (p.1, p.2 + 1) - ut p) by ring)
    exact (h1.add h2).congr_deriv (by ring)
  have hpotEq : (fun s ↦ discretePotentialEnergy L M F (u s)) =
      fun s ↦ (meshStep L M) ^ 2 * ∑ p : ZMod M × ZMod M, F (u s p) := by
    ext s; simp [discretePotentialEnergy_def, discreteInner_def]
  have hpotDeriv : HasDerivAt (fun s ↦ discretePotentialEnergy L M F (u s))
      (-discreteInner L M (fun p ↦ f (u t p)) ut) t := by
    rw [hpotEq]
    have hsum : HasDerivAt (fun s ↦ ∑ p : ZMod M × ZMod M, F (u s p))
        (∑ p : ZMod M × ZMod M, -f (u t p) * ut p) t :=
      HasDerivAt.fun_sum fun p _ ↦ (hFf (u t p) (huMem t ht p)).comp t (hode p)
    refine (hsum.const_mul ((meshStep L M) ^ 2)).congr_deriv ?_
    rw [discreteInner_def]; simp only [neg_mul, Finset.sum_neg_distrib, mul_neg]
  have hfunEq : (fun s ↦ discreteAllenCahnEnergy L M ε F (u s)) =
      fun s ↦ (ε ^ 2 / 2) * (discreteVecL2Norm L M (discreteGrad L M (u s))) ^ 2 +
        discretePotentialEnergy L M F (u s) :=
    funext fun s ↦ discreteAllenCahnEnergy_def L M ε F (u s)
  rw [hfunEq]
  refine ((hdirDeriv.const_mul (ε ^ 2 / 2)).add hpotDeriv).congr_deriv ?_
  have hlap := discreteInner_discreteLaplacian_left L M (u t) ut
  have hutEq : ut = ε ^ 2 • discreteLaplacian L M (u t) + fun p ↦ f (u t p) := rfl
  have hnorm : discreteInner L M ut ut = (discreteL2Norm L M ut) ^ 2 :=
    discreteInner_self_eq_sq L M ut
  nth_rw 1 [hutEq] at hnorm
  rw [discreteInner_add_left, discreteInner_smul_left, hlap] at hnorm
  change (ε ^ 2 / 2) * (2 * discreteVecInner L M (discreteGrad L M (u t)) (discreteGrad L M ut)) +
      -discreteInner L M (fun p ↦ f (u t p)) ut = -(discreteL2Norm L M ut) ^ 2
  rw [← hnorm]; ring

/-- **Semidiscrete energy dissipation law**: if $0 < L$ and $F' = -f$ on $\mathbb{R}$, then along
any space-discrete Allen–Cahn solution $u$ on $[0, T]$, at every $t \in (0, T]$ the discrete
Allen–Cahn energy has exact time derivative
$-\|\varepsilon^2 \Delta_h u(t) + f(u(t))\|^2 \le 0$. -/
theorem hasDerivAt_discreteAllenCahnEnergy
    {L T ε : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uInit : ZMod M × ZMod M → ℝ} {u : ℝ → ZMod M × ZMod M → ℝ}
    (hL : 0 < L) (hFf : ∀ x : ℝ, HasDerivAt F (-f x) x)
    (hu : IsSemidiscreteAllenCahnSolution L T ε M f uInit u)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    HasDerivAt (fun s ↦ discreteAllenCahnEnergy L M ε F (u s))
      (-(discreteL2Norm L M (fun p ↦ ε ^ 2 * discreteLaplacian L M (u t) p + f (u t p))) ^ 2)
      t :=
  hasDerivAt_discreteAllenCahnEnergy_on_open (U := Set.univ) hL (fun x _ ↦ hFf x) hu
    (fun _ _ _ ↦ mem_univ _) ht

/-- Nonpositivity of the time derivative of the discrete Allen–Cahn energy on $(0, T]$. -/
theorem deriv_discreteAllenCahnEnergy_le_zero
    {L T ε : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uInit : ZMod M × ZMod M → ℝ} {u : ℝ → ZMod M × ZMod M → ℝ}
    (hL : 0 < L) (hFf : ∀ x : ℝ, HasDerivAt F (-f x) x)
    (hu : IsSemidiscreteAllenCahnSolution L T ε M f uInit u)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    deriv (fun s ↦ discreteAllenCahnEnergy L M ε F (u s)) t ≤ 0 := by
  rw [(hasDerivAt_discreteAllenCahnEnergy hL hFf hu ht).deriv]
  exact neg_nonpos.mpr (sq_nonneg _)

/-- **Value-domain semidiscrete energy monotonicity**: if $0 < L$, $F$ is continuous on $U$ with
$F' = -f$ on $U$, and $u$ is a space-discrete Allen–Cahn solution taking values in $U$ on $[0, T]$,
then $E_h(u(t_2)) \le E_h(u(t_1))$ for all $0 \le t_1 \le t_2 \le T$. -/
theorem discreteAllenCahnEnergy_antitone_on_open
    {L T ε : ℝ} {M : ℕ} [NeZero M] {U : Set ℝ} {F f : ℝ → ℝ}
    {uInit : ZMod M × ZMod M → ℝ} {u : ℝ → ZMod M × ZMod M → ℝ}
    (hL : 0 < L) (hFCont : ContinuousOn F U) (hFf : ∀ x ∈ U, HasDerivAt F (-f x) x)
    (hu : IsSemidiscreteAllenCahnSolution L T ε M f uInit u)
    (huMem : ∀ t ∈ Set.Icc 0 T, ∀ p : ZMod M × ZMod M, u t p ∈ U)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) (hle : t₁ ≤ t₂) :
    discreteAllenCahnEnergy L M ε F (u t₂) ≤ discreteAllenCahnEnergy L M ε F (u t₁) := by
  have hcont : ContinuousOn (fun s ↦ discreteAllenCahnEnergy L M ε F (u s)) (Set.Icc 0 T) := by
    have heq : (fun s ↦ discreteAllenCahnEnergy L M ε F (u s)) =
        fun s ↦ (ε ^ 2 / 2) *
          (∑ p : ZMod M × ZMod M,
            ((u s (p.1 + 1, p.2) - u s p) ^ 2 + (u s (p.1, p.2 + 1) - u s p) ^ 2)) +
          (meshStep L M) ^ 2 * ∑ p : ZMod M × ZMod M, F (u s p) * 1 := by
      ext s
      rw [discreteAllenCahnEnergy_def, ← discreteVecInner_self_eq_sq,
        discreteVecInner_discreteGrad_eq_sum hL (u s) (u s), discretePotentialEnergy_def,
        discreteInner_def]
      congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]
    refine (continuousOn_const.mul (continuousOn_finset_sum_real _ fun p _ ↦ ?_)).add
      (continuousOn_const.mul (continuousOn_finset_sum_real _ fun p _ ↦ ?_))
    · exact (((hu.continuousOn (p.1 + 1, p.2)).sub (hu.continuousOn p)).pow 2).add
        (((hu.continuousOn (p.1, p.2 + 1)).sub (hu.continuousOn p)).pow 2)
    · exact (hFCont.comp (hu.continuousOn p) fun s hs ↦ huMem s hs p).mul continuousOn_const
  have huMemIoc : ∀ t ∈ Set.Ioc 0 T, ∀ p : ZMod M × ZMod M, u t p ∈ U :=
    fun t ht p ↦ huMem t (Ioc_subset_Icc_self ht) p
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont ?_ ?_ ht₁ ht₂ hle
  · intro s hs; rw [interior_Icc] at hs
    exact (hasDerivAt_discreteAllenCahnEnergy_on_open hL hFf hu huMemIoc
      (Ioo_subset_Ioc_self hs)).differentiableAt.differentiableWithinAt
  · intro s hs; rw [interior_Icc] at hs
    rw [(hasDerivAt_discreteAllenCahnEnergy_on_open hL hFf hu huMemIoc
      (Ioo_subset_Ioc_self hs)).deriv]
    exact neg_nonpos.mpr (sq_nonneg _)

/-- **Semidiscrete energy monotonicity**: if $0 < L$ and $F' = -f$ on $\mathbb{R}$, then along any
space-discrete Allen–Cahn solution $u$ on $[0, T]$, $E_h(u(t_2)) \le E_h(u(t_1))$ for all
$0 \le t_1 \le t_2 \le T$. -/
theorem discreteAllenCahnEnergy_antitone
    {L T ε : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uInit : ZMod M × ZMod M → ℝ} {u : ℝ → ZMod M × ZMod M → ℝ}
    (hL : 0 < L) (hFf : ∀ x : ℝ, HasDerivAt F (-f x) x)
    (hu : IsSemidiscreteAllenCahnSolution L T ε M f uInit u)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) (hle : t₁ ≤ t₂) :
    discreteAllenCahnEnergy L M ε F (u t₂) ≤ discreteAllenCahnEnergy L M ε F (u t₁) :=
  discreteAllenCahnEnergy_antitone_on_open (U := Set.univ) hL
    (continuous_iff_continuousAt.mpr fun x ↦ (hFf x).continuousAt).continuousOn
    (fun x _ ↦ hFf x) hu (fun _ _ _ ↦ mem_univ _) ht₁ ht₂ hle
private lemma exists_max_on_Icc_grid {T : ℝ} {M : ℕ} [NeZero M]
    {g : ℝ → ZMod M × ZMod M → ℝ} (hne : (Set.Icc 0 T).Nonempty)
    (hg : ∀ p : ZMod M × ZMod M, ContinuousOn (fun t ↦ g t p) (Set.Icc 0 T)) :
    ∃ tStar ∈ Set.Icc 0 T, ∃ pStar : ZMod M × ZMod M,
      ∀ t ∈ Set.Icc 0 T, ∀ p : ZMod M × ZMod M, g t p ≤ g tStar pStar := by
  choose tp htpMem htpMax using fun p ↦ isCompact_Icc.exists_isMaxOn hne (hg p)
  obtain ⟨pStar, -, hpStarMax⟩ :=
    Finset.exists_max_image Finset.univ (fun p ↦ g (tp p) p) Finset.univ_nonempty
  exact ⟨tp pStar, htpMem pStar, pStar,
    fun t ht p ↦ (htpMax p ht).trans (hpStarMax p (Finset.mem_univ p))⟩
private lemma deriv_nonneg_of_max_on_Icc_left {w : ℝ → ℝ} {tStar : ℝ}
    (htStar : 0 < tStar) (hw : DifferentiableAt ℝ w tStar)
    (hmax : ∀ s ∈ Set.Icc 0 tStar, w s ≤ w tStar) :
    0 ≤ deriv w tStar := by
  refine ge_of_tendsto hw.hasDerivAt.tendsto_slope_zero_left ?_
  rw [eventually_nhdsWithin_iff]
  refine Metric.eventually_nhds_iff.mpr ⟨tStar, htStar, fun h hhDist hhNeg ↦ ?_⟩
  have hhLt : h < 0 := hhNeg
  rw [Real.dist_eq, sub_zero, abs_of_neg hhLt] at hhDist
  simp only [smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hhLt.le)
    (sub_nonpos.mpr (hmax (tStar + h) ⟨by linarith, by linarith⟩))
private lemma semidiscrete_allenCahn_upper_bound_on_interval
    {L T ε β : ℝ} {M : ℕ} [NeZero M] {U : Set ℝ} {f : ℝ → ℝ}
    {uInit : ZMod M × ZMod M → ℝ} {u : ℝ → ZMod M × ZMod M → ℝ}
    (hL : 0 < L) (hUConv : Convex ℝ U) (hUOpen : IsOpen U) (hβU : β ∈ U)
    (hf : ContDiffOn ℝ 1 f U) (hfβ : f β ≤ 0)
    (hu : IsSemidiscreteAllenCahnSolution L T ε M f uInit u)
    (huMem : ∀ t ∈ Set.Icc 0 T, ∀ p : ZMod M × ZMod M, u t p ∈ U)
    (hInit : ∀ p : ZMod M × ZMod M, uInit p ≤ β) :
    ∀ t ∈ Set.Icc 0 T, ∀ p : ZMod M × ZMod M, u t p ≤ β := by
  intro t₀ ht₀ p₀
  by_contra hgt; push Not at hgt
  have hne : (Set.Icc 0 T).Nonempty := ⟨t₀, ht₀⟩
  obtain ⟨tm, htmMem, pm, hpmMax⟩ := exists_max_on_Icc_grid hne hu.continuousOn
  let Mval := u tm pm
  have hβM : β < Mval := hgt.trans_le (hpmMax t₀ ht₀ p₀)
  have hIccSub : Set.Icc β Mval ⊆ U := by
    rw [← segment_eq_Icc hβM.le]
    exact hUConv.segment_subset hβU (huMem tm htmMem pm)
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hf.continuousOn_deriv_of_isOpen hUOpen le_rfl).mono hIccSub)
  let K := max 0 K₀
  have hfUpper : ∀ ξ ∈ Set.Icc β Mval, f ξ ≤ K * (ξ - β) := fun ξ hξ ↦ by
    have hmvt : ‖f ξ - f β‖ ≤ K * ‖ξ - β‖ :=
      (convex_Icc β Mval).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ (hf.contDiffAt (hUOpen.mem_nhds (hIccSub hz))).differentiableAt (by simp))
        (fun z hz ↦ (hK₀ z hz).trans (le_max_right 0 K₀)) ⟨le_rfl, hβM.le⟩ hξ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hξ.1)] at hmvt
    linarith [(le_abs_self (f ξ - f β)).trans hmvt]
  let v : ℝ → ZMod M × ZMod M → ℝ := fun t p ↦ Real.exp (-(K + 1) * t) * (u t p - β)
  have hvCont : ∀ p : ZMod M × ZMod M, ContinuousOn (fun t ↦ v t p) (Set.Icc 0 T) := fun p ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((hu.continuousOn p).sub continuousOn_const)
  obtain ⟨tStar, htStarMem, pStar, hpStarMax⟩ := exists_max_on_Icc_grid hne hvCont
  have hvPos : 0 < v tStar pStar :=
    (mul_pos (Real.exp_pos _) (sub_pos.mpr hgt)).trans_le (hpStarMax t₀ ht₀ p₀)
  have hexpPos : 0 < Real.exp (-(K + 1) * tStar) := Real.exp_pos _
  have huGt : β < u tStar pStar := by linarith [pos_of_mul_pos_right hvPos hexpPos.le]
  have huLeM : u tStar pStar ≤ Mval := hpmMax tStar htStarMem pStar
  have htStarPos : 0 < tStar := by
    rcases eq_or_lt_of_le htStarMem.1 with rfl | hpos
    · linarith [congrFun hu.init pStar, hInit pStar]
    · exact hpos
  have hpStarSpace : ∀ q : ZMod M × ZMod M, u tStar q ≤ u tStar pStar := fun q ↦ by
    linarith [le_of_mul_le_mul_left (hpStarMax tStar htStarMem q) hexpPos]
  have hlapLe : discreteLaplacian L M (u tStar) pStar ≤ 0 := by
    rcases pStar with ⟨i₀, j₀⟩
    have hh2 : 0 < (meshStep L M) ^ 2 := sq_pos_of_pos (meshStep_pos hL)
    rw [discreteLaplacian_apply]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hh2.le
    linarith [hpStarSpace (i₀ + 1, j₀), hpStarSpace (i₀ - 1, j₀),
      hpStarSpace (i₀, j₀ + 1), hpStarSpace (i₀, j₀ - 1)]
  have huDeriv := hu.ode tStar ⟨htStarPos, htStarMem.2⟩ pStar
  have hexpDeriv : HasDerivAt (fun s ↦ Real.exp (-(K + 1) * s))
      (-(K + 1) * Real.exp (-(K + 1) * tStar)) tStar :=
    (((hasDerivAt_id tStar).const_mul (-(K + 1))).exp).congr_deriv (by dsimp; ring)
  have hvDeriv : HasDerivAt (fun s ↦ v s pStar)
      ((-(K + 1) * Real.exp (-(K + 1) * tStar)) * (u tStar pStar - β) +
        Real.exp (-(K + 1) * tStar) *
          (ε ^ 2 * discreteLaplacian L M (u tStar) pStar + f (u tStar pStar))) tStar :=
    hexpDeriv.mul (huDeriv.sub_const β)
  have hdvNonneg : 0 ≤ deriv (fun s ↦ v s pStar) tStar :=
    deriv_nonneg_of_max_on_Icc_left htStarPos hvDeriv.differentiableAt fun s hs ↦
      hpStarMax s ⟨hs.1, hs.2.trans htStarMem.2⟩ pStar
  have hrhsLe : ε ^ 2 * discreteLaplacian L M (u tStar) pStar + f (u tStar pStar) ≤
      K * (u tStar pStar - β) := by
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) hlapLe,
      hfUpper (u tStar pStar) ⟨huGt.le, huLeM⟩]
  have hmulLe := mul_le_mul_of_nonneg_left hrhsLe hexpPos.le
  rw [hvDeriv.deriv] at hdvNonneg
  have hident : (-(K + 1) * Real.exp (-(K + 1) * tStar)) * (u tStar pStar - β) +
      Real.exp (-(K + 1) * tStar) * (K * (u tStar pStar - β)) = -v tStar pStar := by
    dsimp only [v]; ring
  linarith

/-- **Semidiscrete maximum bound principle (convex open-domain version)**: if $0 < L$,
$U \subseteq \mathbb{R}$ is convex and open with $[-\beta, \beta] \subseteq U$, $f \in C^1(U)$
satisfies $f(\beta) \le 0 \le f(-\beta)$, and $u$ is a space-discrete Allen–Cahn solution valued
in $U$ on $[0, T]$ with $\|u_{\mathrm{init}}\|_\infty \le \beta$, then $\|u(t)\|_\infty \le \beta$
for all $t \in [0, T]$. -/
theorem semidiscrete_allenCahn_mbp_on_interval
    {L T ε β : ℝ} {M : ℕ} [NeZero M] {U : Set ℝ} {f : ℝ → ℝ}
    {uInit : ZMod M × ZMod M → ℝ} {u : ℝ → ZMod M × ZMod M → ℝ}
    (hL : 0 < L) (hUConv : Convex ℝ U) (hUOpen : IsOpen U) (hUSub : Set.Icc (-β) β ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) (hmbp : SatisfiesMBPCondition β f)
    (hu : IsSemidiscreteAllenCahnSolution L T ε M f uInit u)
    (huMem : ∀ t ∈ Set.Icc 0 T, ∀ p : ZMod M × ZMod M, u t p ∈ U)
    (hInit : ‖uInit‖ ≤ β) :
    ∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ β := by
  have hInitPt : ∀ p : ZMod M × ZMod M, |uInit p| ≤ β := norm_grid_le_iff.mp hInit
  have hβNonneg : 0 ≤ β := (abs_nonneg (uInit 0)).trans (hInitPt 0)
  have hβU : β ∈ U := hUSub ⟨by linarith, le_rfl⟩
  have hnβU : -β ∈ U := hUSub ⟨le_rfl, by linarith⟩
  rw [satisfiesMBPCondition_def] at hmbp
  have hupper := semidiscrete_allenCahn_upper_bound_on_interval hL hUConv hUOpen hβU hf hmbp.1 hu
    huMem (fun p ↦ (abs_le.mp (hInitPt p)).2)
  let fNeg : ℝ → ℝ := fun ξ ↦ -f (-ξ)
  let uNeg : ℝ → ZMod M × ZMod M → ℝ := fun t p ↦ -u t p
  have huNegSol : IsSemidiscreteAllenCahnSolution L T ε M fNeg (-uInit) uNeg := by
    refine ⟨fun p ↦ (hu.continuousOn p).neg, by ext p; simp [uNeg, hu.init], fun t ht p ↦ ?_⟩
    refine (hu.ode t ht p).neg.congr_deriv ?_
    change -(ε ^ 2 * discreteLaplacian L M (u t) p + f (u t p)) =
      ε ^ 2 * discreteLaplacian L M (-(u t)) p + -f (-(-u t p))
    rw [discreteLaplacian_neg, Pi.neg_apply, neg_neg]; ring
  have hlower := semidiscrete_allenCahn_upper_bound_on_interval (β := β) (f := fNeg)
    hL hUConv.neg hUOpen.neg (Set.mem_neg.mpr hnβU)
    ((hf.comp contDiff_neg.contDiffOn fun _ hξ ↦ Set.mem_neg.mp hξ).neg)
    (show fNeg β ≤ 0 from neg_nonpos.mpr hmbp.2) huNegSol
    (fun t ht p ↦ Set.neg_mem_neg.mpr (huMem t ht p))
    (fun p ↦ neg_le.mp (abs_le.mp (hInitPt p)).1)
  exact fun t ht ↦ norm_grid_le_iff.mpr fun p ↦
    abs_le.mpr ⟨neg_le.mp (hlower t ht p), hupper t ht p⟩

/-- **Semidiscrete maximum bound principle**: if $0 < L$, $f \in C^1(\mathbb{R})$ satisfies
$f(\beta) \le 0 \le f(-\beta)$, and $u$ is a space-discrete Allen–Cahn solution on $[0, T]$ with
$\|u_{\mathrm{init}}\|_\infty \le \beta$, then $\|u(t)\|_\infty \le \beta$ for all
$t \in [0, T]$. -/
theorem semidiscrete_allenCahn_mbp
    {L T ε β : ℝ} {M : ℕ} [NeZero M] {f : ℝ → ℝ}
    {uInit : ZMod M × ZMod M → ℝ} {u : ℝ → ZMod M × ZMod M → ℝ}
    (hL : 0 < L) (hf : ContDiff ℝ 1 f) (hmbp : SatisfiesMBPCondition β f)
    (hu : IsSemidiscreteAllenCahnSolution L T ε M f uInit u)
    (hInit : ‖uInit‖ ≤ β) :
    ∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ β :=
  semidiscrete_allenCahn_mbp_on_interval hL convex_univ isOpen_univ (subset_univ _)
    hf.contDiffOn hmbp hu (fun _ _ _ ↦ mem_univ _) hInit

end SemidiscreteAllenCahn

/-! ### 2. Shared SPD Elliptic-Operator, Sherman–Morrison, and Energy-Balance Helpers -/

section SharedHelpers
private lemma discreteLaplacian_discreteMidpoint (L : ℝ) (M : ℕ) [NeZero M]
    (uNext uCurr : ZMod M × ZMod M → ℝ) (p : ZMod M × ZMod M) :
    discreteLaplacian L M (discreteMidpoint uNext uCurr) p =
      (1 / 2) * (discreteLaplacian L M uNext p + discreteLaplacian L M uCurr p) := by
  rw [discreteMidpoint_def, discreteLaplacian_smul, discreteLaplacian_add, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul]
private lemma smul_sub_laplacian_eq_iff {L a c : ℝ} {M : ℕ} [NeZero M]
    (hL : 0 < L) (ha : 0 < a) (hc : 0 ≤ c)
    (u rhs : ZMod M × ZMod M → ℝ) :
    (∀ p : ZMod M × ZMod M, a * u p - c * discreteLaplacian L M u p = rhs p) ↔
      u = (a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
        c • discreteLaplacianMatrix L M)⁻¹ *ᵥ rhs := by
  classical
  let A := a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
    c • discreteLaplacianMatrix L M
  have hAdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_smul_one_sub_smul_discreteLaplacianMatrix hL ha hc)
  have hpt : (∀ p : ZMod M × ZMod M, a * u p - c * discreteLaplacian L M u p = rhs p) ↔
      A *ᵥ u = rhs := by
    rw [funext_iff]
    refine forall_congr' fun p ↦ ?_
    change (a * u p - c * discreteLaplacian L M u p = rhs p) ↔
      ((a • (1 : Matrix _ _ ℝ) - c • discreteLaplacianMatrix L M) *ᵥ u) p = rhs p
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      ← discreteLaplacian_def, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
  rw [hpt]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc u = (1 : Matrix _ _ ℝ) *ᵥ u := (Matrix.one_mulVec u).symm
      _ = (A⁻¹ * A) *ᵥ u := by rw [Matrix.nonsing_inv_mul A hAdet]
      _ = A⁻¹ *ᵥ rhs := by rw [← Matrix.mulVec_mulVec, h]
  · rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mulVec]
private lemma discreteInner_inv_laplacian_self_nonneg {L a c : ℝ} {M : ℕ} [NeZero M]
    (hL : 0 < L) (ha : 0 < a) (hc : 0 ≤ c) (b : ZMod M × ZMod M → ℝ) :
    0 ≤ discreteInner L M b
      ((a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
        c • discreteLaplacianMatrix L M)⁻¹ *ᵥ b) := by
  let z := (a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
    c • discreteLaplacianMatrix L M)⁻¹ *ᵥ b
  change 0 ≤ discreteInner L M b z
  have hz := (smul_sub_laplacian_eq_iff hL ha hc z b).mpr rfl
  have hbEq : b = a • z - c • discreteLaplacian L M z := funext fun p ↦ (hz p).symm
  nth_rw 1 [hbEq]
  rw [discreteInner_sub_left, discreteInner_smul_left, discreteInner_smul_left,
    discreteInner_self_eq_sq, discreteInner_comm (discreteLaplacian L M z) z,
    discreteInner_discreteLaplacian_self]
  have h1 : 0 ≤ a * (discreteL2Norm L M z) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
  have h2 : 0 ≤ c * (discreteVecL2Norm L M (discreteGrad L M z)) ^ 2 :=
    mul_nonneg hc (sq_nonneg _)
  linarith
private lemma existsUnique_coupled_laplacian_step {L a c α μ₀ : ℝ} {M : ℕ} [NeZero M]
    (hL : 0 < L) (ha : 0 < a) (hc : 0 ≤ c) (hα : 0 < α)
    (rhs₀ b u₀ : ZMod M × ZMod M → ℝ) :
    ∃! q : (ZMod M × ZMod M → ℝ) × ℝ,
      (∀ p : ZMod M × ZMod M, a * q.1 p - c * discreteLaplacian L M q.1 p = rhs₀ p + q.2 * b p) ∧
        q.2 - μ₀ = -α * discreteInner L M b (q.1 - u₀) := by
  let A := a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
    c • discreteLaplacianMatrix L M
  let v₀ : ZMod M × ZMod M → ℝ := A⁻¹ *ᵥ rhs₀
  let v₁ : ZMod M × ZMod M → ℝ := A⁻¹ *ᵥ b
  have hv₁Nonneg : 0 ≤ discreteInner L M b v₁ :=
    discreteInner_inv_laplacian_self_nonneg hL ha hc b
  let γ : ℝ := 1 + α * discreteInner L M b v₁
  have hγPos : 0 < γ := by dsimp only [γ]; linarith [mul_nonneg hα.le hv₁Nonneg]
  let μSol : ℝ := (μ₀ - α * discreteInner L M b (v₀ - u₀)) / γ
  let uSol : ZMod M × ZMod M → ℝ := v₀ + μSol • v₁
  have hEquiv : ∀ (u : ZMod M × ZMod M → ℝ) (μ : ℝ),
      ((∀ p, a * u p - c * discreteLaplacian L M u p = rhs₀ p + μ * b p) ∧
        μ - μ₀ = -α * discreteInner L M b (u - u₀)) ↔
        u = uSol ∧ μ = μSol := by
    intro u μ
    have huIff : (∀ p, a * u p - c * discreteLaplacian L M u p = rhs₀ p + μ * b p) ↔
        u = v₀ + μ • v₁ := by
      rw [show (∀ p, a * u p - c * discreteLaplacian L M u p = rhs₀ p + μ * b p) ↔
        (∀ p, a * u p - c * discreteLaplacian L M u p = (rhs₀ + μ • b) p) from Iff.rfl,
        smul_sub_laplacian_eq_iff hL ha hc u (rhs₀ + μ • b),
        Matrix.mulVec_add, Matrix.mulVec_smul]
    refine ⟨fun ⟨hu, hμ⟩ ↦ ?_, fun ⟨hu, hμ⟩ ↦ ?_⟩
    · have huEq := huIff.mp hu
      have hsub : u - u₀ = (v₀ - u₀) + μ • v₁ := by rw [huEq]; ext p; simp; ring
      rw [hsub, discreteInner_add_right, discreteInner_smul_right] at hμ
      have hμEq : μ = μSol := (eq_div_iff hγPos.ne').mpr (by dsimp only [γ]; linarith)
      exact ⟨by rw [huEq, hμEq], hμEq⟩
    · subst hu hμ
      refine ⟨huIff.mpr rfl, ?_⟩
      have hsub : uSol - u₀ = (v₀ - u₀) + μSol • v₁ := by dsimp only [uSol]; ext p; simp; ring
      rw [hsub, discreteInner_add_right, discreteInner_smul_right]
      have hlin : γ * μSol = μ₀ - α * discreteInner L M b (v₀ - u₀) :=
        mul_div_cancel₀ _ hγPos.ne'
      dsimp only [γ] at hlin; linarith
  refine ⟨(uSol, μSol), (hEquiv uSol μSol).mpr ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨u, μ⟩ hq; obtain ⟨rfl, rfl⟩ := (hEquiv u μ).mp hq; rfl
private lemma euler_state_energy_balance {L ε κ τ coef : ℝ} {M : ℕ} [NeZero M]
    {uCurr uNext w : ZMod M × ZMod M → ℝ}
    (hs : ∀ p : ZMod M × ZMod M,
      discreteTimeDiff τ uNext uCurr p =
        ε ^ 2 * discreteLaplacian L M uNext p - κ * uNext p + coef * w p) :
    (ε ^ 2 / 2) * ((discreteVecL2Norm L M (discreteGrad L M uNext)) ^ 2 -
        (discreteVecL2Norm L M (discreteGrad L M uCurr)) ^ 2) +
      (κ / 2) * ((discreteL2Norm L M uNext) ^ 2 - (discreteL2Norm L M uCurr) ^ 2) =
      coef * discreteInner L M w (uNext - uCurr) -
        τ⁻¹ * (discreteL2Norm L M (uNext - uCurr)) ^ 2 -
        (ε ^ 2 / 2) * (discreteVecL2Norm L M (discreteGrad L M (uNext - uCurr))) ^ 2 -
        (κ / 2) * (discreteL2Norm L M (uNext - uCurr)) ^ 2 := by
  have hvec : discreteTimeDiff τ uNext uCurr =
      ε ^ 2 • discreteLaplacian L M uNext - κ • uNext + coef • w := funext hs
  have hinner := congrArg (fun v ↦ discreteInner L M v (uNext - uCurr)) hvec
  rw [discreteTimeDiff_def, discreteInner_smul_left, discreteInner_self_eq_sq,
    discreteInner_add_left, discreteInner_sub_left, discreteInner_smul_left,
    discreteInner_smul_left, discreteInner_smul_left,
    discreteInner_discreteLaplacian_sub] at hinner
  have hstab : 2 * discreteInner L M uNext (uNext - uCurr) =
      (discreteL2Norm L M uNext) ^ 2 - (discreteL2Norm L M uCurr) ^ 2 +
        (discreteL2Norm L M (uNext - uCurr)) ^ 2 := by
    rw [discreteInner_comm, two_mul_discreteInner_sub_left]
  linear_combination hinner - (κ / 2) * hstab
private lemma cn_state_energy_balance {L ε κ τ coef : ℝ} {M : ℕ} [NeZero M]
    {uCurr uNext w : ZMod M × ZMod M → ℝ}
    (hs : ∀ p : ZMod M × ZMod M,
      discreteTimeDiff τ uNext uCurr p =
        ε ^ 2 * discreteLaplacian L M (discreteMidpoint uNext uCurr) p -
          κ * discreteMidpoint uNext uCurr p + coef * w p) :
    (ε ^ 2 / 2) * ((discreteVecL2Norm L M (discreteGrad L M uNext)) ^ 2 -
        (discreteVecL2Norm L M (discreteGrad L M uCurr)) ^ 2) +
      (κ / 2) * ((discreteL2Norm L M uNext) ^ 2 - (discreteL2Norm L M uCurr) ^ 2) =
      coef * discreteInner L M w (uNext - uCurr) -
        τ⁻¹ * (discreteL2Norm L M (uNext - uCurr)) ^ 2 := by
  have hvec : discreteTimeDiff τ uNext uCurr =
      ε ^ 2 • discreteLaplacian L M (discreteMidpoint uNext uCurr) -
        κ • discreteMidpoint uNext uCurr + coef • w := funext hs
  have hinner := congrArg (fun v ↦ discreteInner L M v (uNext - uCurr)) hvec
  rw [discreteTimeDiff_def, discreteInner_smul_left, discreteInner_self_eq_sq,
    discreteInner_add_left, discreteInner_sub_left, discreteInner_smul_left,
    discreteInner_smul_left, discreteInner_smul_left,
    discreteInner_discreteLaplacian_midpoint_sub] at hinner
  have hstab : 2 * discreteInner L M (discreteMidpoint uNext uCurr) (uNext - uCurr) =
      (discreteL2Norm L M uNext) ^ 2 - (discreteL2Norm L M uCurr) ^ 2 := by
    rw [discreteInner_comm, two_mul_discreteInner_sub_midpoint]
  linear_combination hinner - (κ / 2) * hstab

end SharedHelpers

/-! ### 3. Classic SAV Schemes (SAV1 and SAV2) -/

section ClassicSAV

/-- Quadratic modified discrete energy for the classic SAV schemes:
$$\overline{E}_h(v, r) = \frac{\varepsilon^2}{2} \|\nabla_h v\|^2 + \frac{\kappa}{2} \|v\|^2
  + r^2 - \delta.$$ -/
@[expose]
noncomputable def classicSAVModifiedEnergy (L : ℝ) (M : ℕ) [NeZero M]
    (ε κ δ : ℝ) (v : ZMod M × ZMod M → ℝ) (r : ℝ) : ℝ :=
  (ε ^ 2 / 2) * (discreteVecL2Norm L M (discreteGrad L M v)) ^ 2 +
    (κ / 2) * (discreteL2Norm L M v) ^ 2 + r ^ 2 - δ

/-- Definitional unfolding of `classicSAVModifiedEnergy`. -/
theorem classicSAVModifiedEnergy_def (L : ℝ) (M : ℕ) [NeZero M]
    (ε κ δ : ℝ) (v : ZMod M × ZMod M → ℝ) (r : ℝ) :
    classicSAVModifiedEnergy L M ε κ δ v r =
      (ε ^ 2 / 2) * (discreteVecL2Norm L M (discreteGrad L M v)) ^ 2 +
        (κ / 2) * (discreteL2Norm L M v) ^ 2 + r ^ 2 - δ := rfl

/-- Exact consistency of `classicSAVModifiedEnergy` with `discreteAllenCahnEnergy` at the canonical
auxiliary variable $r = \sqrt{E_{2h}(v) + \delta}$ whenever $E_{2h}(v) + \delta \ge 0$. -/
theorem classicSAVModifiedEnergy_sqrt {L ε κ δ : ℝ} {M : ℕ} [NeZero M]
    {F : ℝ → ℝ} {v : ZMod M × ZMod M → ℝ}
    (hRad : 0 ≤ discreteSplitPotentialEnergy L M κ F v + δ) :
    classicSAVModifiedEnergy L M ε κ δ v
        (Real.sqrt (discreteSplitPotentialEnergy L M κ F v + δ)) =
      discreteAllenCahnEnergy L M ε F v := by
  rw [classicSAVModifiedEnergy_def, Real.sq_sqrt hRad, discreteAllenCahnEnergy_eq_split L M ε κ F v]
  ring

/-- Single time step $(u^n, r^n) \mapsto (u^{n+1}, r^{n+1})$ of the first-order stabilized classic
SAV scheme (SAV1), guarded by strict positivity $E_{2h}(u^n) + \delta > 0$ of the square-root
radicand. -/
structure IsClassicSAV1Step (L ε κ δ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uCurr : ZMod M × ZMod M → ℝ) (rCurr : ℝ)
    (uNext : ZMod M × ZMod M → ℝ) (rNext : ℝ) : Prop where
  /-- Strict positivity of $E_{2h}(u^n) + \delta$ guarding the square root and denominator. -/
  radicandPos : 0 < discreteSplitPotentialEnergy L M κ F uCurr + δ
  /-- Semi-implicit linear phase-field update equation for $u^{n+1}$. -/
  stateEq : ∀ p : ZMod M × ZMod M,
    discreteTimeDiff τ uNext uCurr p =
      ε ^ 2 * discreteLaplacian L M uNext p - κ * uNext p +
        (rNext / Real.sqrt (discreteSplitPotentialEnergy L M κ F uCurr + δ)) *
          (f (uCurr p) + κ * uCurr p)
  /-- Scalar auxiliary variable update equation for $r^{n+1}$. -/
  auxEq : (rNext - rCurr) / τ =
    -(1 / (2 * Real.sqrt (discreteSplitPotentialEnergy L M κ F uCurr + δ))) *
      discreteInner L M (fun p ↦ f (uCurr p) + κ * uCurr p) (discreteTimeDiff τ uNext uCurr)

/-- **Unique solvability of classic SAV1**: for any $0 < L$, $0 \le \kappa$, $0 < \tau$, and
$E_{2h}(u^n) + \delta > 0$, there exists a unique pair $(u^{n+1}, r^{n+1})$ satisfying
`IsClassicSAV1Step`. -/
theorem existsUnique_classicSAV1Step {L ε κ δ τ : ℝ} {M : ℕ} [NeZero M]
    (F f : ℝ → ℝ) (uCurr : ZMod M × ZMod M → ℝ) (rCurr : ℝ)
    (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ)
    (hRad : 0 < discreteSplitPotentialEnergy L M κ F uCurr + δ) :
    ∃! q : (ZMod M × ZMod M → ℝ) × ℝ,
      IsClassicSAV1Step L ε κ δ τ M F f uCurr rCurr q.1 q.2 := by
  let S := Real.sqrt (discreteSplitPotentialEnergy L M κ F uCurr + δ)
  have hSNe : S ≠ 0 := (Real.sqrt_pos.mpr hRad).ne'
  have hτNe : τ ≠ 0 := hτ.ne'
  let b : ZMod M × ZMod M → ℝ := fun p ↦ (f (uCurr p) + κ * uCurr p) / S
  have hbEq : (fun p ↦ f (uCurr p) + κ * uCurr p) = S • b := by
    ext p; dsimp only [Pi.smul_apply, smul_eq_mul, b]; field_simp [hSNe]
  have ha : 0 < τ⁻¹ + κ := add_pos_of_pos_of_nonneg (inv_pos.mpr hτ) hκ
  obtain ⟨qSol, hqSol, hqUniq⟩ := existsUnique_coupled_laplacian_step hL ha (sq_nonneg ε)
    (by norm_num : (0 : ℝ) < 1 / 2) (τ⁻¹ • uCurr) b uCurr (μ₀ := rCurr)
  have hStepIff : ∀ (uNext : ZMod M × ZMod M → ℝ) (rNext : ℝ),
      IsClassicSAV1Step L ε κ δ τ M F f uCurr rCurr uNext rNext ↔
        (∀ p, (τ⁻¹ + κ) * uNext p - ε ^ 2 * discreteLaplacian L M uNext p =
          (τ⁻¹ • uCurr) p + rNext * b p) ∧
          rNext - rCurr = -(1 / 2) * discreteInner L M b (uNext - uCurr) := by
    intro uNext rNext
    refine ⟨fun ⟨_, hs, haux⟩ ↦ ⟨fun p ↦ ?_, ?_⟩, fun ⟨hs, haux⟩ ↦ ⟨hRad, fun p ↦ ?_, ?_⟩⟩
    · have hsp := hs p; rw [discreteTimeDiff_apply] at hsp
      dsimp only [Pi.smul_apply, smul_eq_mul, b, S]; field_simp [hτNe, hSNe] at hsp ⊢; linarith
    · rw [discreteTimeDiff_def, discreteInner_smul_right, hbEq, discreteInner_smul_left] at haux
      dsimp only [S] at haux; field_simp [hτNe, hSNe] at haux ⊢; linarith
    · have hsp := hs p; rw [discreteTimeDiff_apply]
      dsimp only [Pi.smul_apply, smul_eq_mul, b, S] at hsp ⊢; field_simp [hτNe, hSNe] at hsp ⊢
      linarith
    · rw [discreteTimeDiff_def, discreteInner_smul_right, hbEq, discreteInner_smul_left]
      dsimp only [S]; field_simp [hτNe, hSNe] at haux ⊢; linarith
  exact ⟨qSol, (hStepIff qSol.1 qSol.2).mpr hqSol,
    fun q hq ↦ hqUniq q ((hStepIff q.1 q.2).mp hq)⟩

/-- **Exact modified-energy dissipation identity for classic SAV1**: for any $\tau \neq 0$,
$$\overline{E}_h(u^{n+1}, r^{n+1}) - \overline{E}_h(u^n, r^n)
  = -\tau^{-1} \|u^{n+1} - u^n\|^2 - \frac{\varepsilon^2}{2} \|\nabla_h(u^{n+1} - u^n)\|^2
    - \frac{\kappa}{2} \|u^{n+1} - u^n\|^2 - (r^{n+1} - r^n)^2.$$ -/
theorem classicSAV1_modifiedEnergy_sub {L ε κ δ τ : ℝ} {M : ℕ} [NeZero M]
    {F f : ℝ → ℝ} {uCurr uNext : ZMod M × ZMod M → ℝ} {rCurr rNext : ℝ}
    (hτ : τ ≠ 0) (hStep : IsClassicSAV1Step L ε κ δ τ M F f uCurr rCurr uNext rNext) :
    classicSAVModifiedEnergy L M ε κ δ uNext rNext -
        classicSAVModifiedEnergy L M ε κ δ uCurr rCurr =
      -τ⁻¹ * (discreteL2Norm L M (uNext - uCurr)) ^ 2 -
        (ε ^ 2 / 2) * (discreteVecL2Norm L M (discreteGrad L M (uNext - uCurr))) ^ 2 -
        (κ / 2) * (discreteL2Norm L M (uNext - uCurr)) ^ 2 -
        (rNext - rCurr) ^ 2 := by
  let S := Real.sqrt (discreteSplitPotentialEnergy L M κ F uCurr + δ)
  have hSNe : S ≠ 0 := (Real.sqrt_pos.mpr hStep.radicandPos).ne'
  let w : ZMod M × ZMod M → ℝ := fun p ↦ f (uCurr p) + κ * uCurr p
  have hbal := euler_state_energy_balance (coef := rNext / S) (w := w) hStep.stateEq
  have haux := hStep.auxEq
  rw [discreteTimeDiff_def, discreteInner_smul_right] at haux
  have hrTerm : (rNext / S) * discreteInner L M w (uNext - uCurr) =
      -2 * rNext * (rNext - rCurr) := by
    change (rNext - rCurr) / τ = -(1 / (2 * S)) * (τ⁻¹ * discreteInner L M w (uNext - uCurr))
      at haux
    have h1 : discreteInner L M w (uNext - uCurr) = -2 * S * (rNext - rCurr) := by
      field_simp [hτ, hSNe] at haux; linarith
    rw [h1]; field_simp [hSNe]
  rw [classicSAVModifiedEnergy_def, classicSAVModifiedEnergy_def]
  linear_combination hbal + hrTerm

/-- **Unconditional modified-energy dissipation for classic SAV1**: for any $0 \le \kappa$ and
$0 < \tau$, $\overline{E}_h(u^{n+1}, r^{n+1}) \le \overline{E}_h(u^n, r^n)$. -/
theorem classicSAV1_modifiedEnergy_le {L ε κ δ τ : ℝ} {M : ℕ} [NeZero M]
    {F f : ℝ → ℝ} {uCurr uNext : ZMod M × ZMod M → ℝ} {rCurr rNext : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 < τ)
    (hStep : IsClassicSAV1Step L ε κ δ τ M F f uCurr rCurr uNext rNext) :
    classicSAVModifiedEnergy L M ε κ δ uNext rNext ≤
      classicSAVModifiedEnergy L M ε κ δ uCurr rCurr := by
  have hsub := classicSAV1_modifiedEnergy_sub hτ.ne' hStep
  have h1 : 0 ≤ τ⁻¹ * (discreteL2Norm L M (uNext - uCurr)) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hτ.le) (sq_nonneg _)
  have h2 : 0 ≤ (ε ^ 2 / 2) * (discreteVecL2Norm L M (discreteGrad L M (uNext - uCurr))) ^ 2 :=
    mul_nonneg (div_nonneg (sq_nonneg ε) zero_le_two) (sq_nonneg _)
  have h3 : 0 ≤ (κ / 2) * (discreteL2Norm L M (uNext - uCurr)) ^ 2 :=
    mul_nonneg (div_nonneg hκ zero_le_two) (sq_nonneg _)
  have h4 : 0 ≤ (rNext - rCurr) ^ 2 := sq_nonneg _
  linarith

/-- Half-step semi-implicit predictor equation generating $\widehat{u}^{n+1/2}$ for the
Crank–Nicolson classic SAV2 scheme:
$$\frac{\widehat{u}^{n+1/2} - u^n}{\tau / 2}
  = \varepsilon^2 \Delta_h \widehat{u}^{n+1/2} + f(u^n) - \kappa(\widehat{u}^{n+1/2} - u^n).$$ -/
@[expose]
def IsClassicSAV2Predictor (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (f : ℝ → ℝ)
    (uCurr uHat : ZMod M × ZMod M → ℝ) : Prop :=
  ∀ p : ZMod M × ZMod M,
    discreteTimeDiff (τ / 2) uHat uCurr p =
      ε ^ 2 * discreteLaplacian L M uHat p + f (uCurr p) - κ * (uHat p - uCurr p)

/-- Definitional unfolding of `IsClassicSAV2Predictor`. -/
theorem isClassicSAV2Predictor_def (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (f : ℝ → ℝ)
    (uCurr uHat : ZMod M × ZMod M → ℝ) :
    IsClassicSAV2Predictor L ε κ τ M f uCurr uHat ↔
      ∀ p : ZMod M × ZMod M,
        discreteTimeDiff (τ / 2) uHat uCurr p =
          ε ^ 2 * discreteLaplacian L M uHat p + f (uCurr p) - κ * (uHat p - uCurr p) :=
  Iff.rfl

/-- **Unique solvability of the classic SAV2 half-step predictor**: for any $0 < L$,
$0 \le \kappa$, and $0 < \tau$, there exists a unique $\widehat{u}^{n+1/2}$ satisfying
`IsClassicSAV2Predictor`. -/
theorem existsUnique_classicSAV2Predictor {L ε κ τ : ℝ} {M : ℕ} [NeZero M]
    (f : ℝ → ℝ) (uCurr : ZMod M × ZMod M → ℝ)
    (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ) :
    ∃! uHat : ZMod M × ZMod M → ℝ, IsClassicSAV2Predictor L ε κ τ M f uCurr uHat := by
  have hτ2Pos : 0 < τ / 2 := half_pos hτ
  have hτ2Ne : τ / 2 ≠ 0 := hτ2Pos.ne'
  let a := (τ / 2)⁻¹ + κ
  have ha : 0 < a := add_pos_of_pos_of_nonneg (inv_pos.mpr hτ2Pos) hκ
  let rhs : ZMod M × ZMod M → ℝ := fun p ↦ a * uCurr p + f (uCurr p)
  have hEq : ∀ uHat : ZMod M × ZMod M → ℝ,
      IsClassicSAV2Predictor L ε κ τ M f uCurr uHat ↔
        uHat = (a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
          ε ^ 2 • discreteLaplacianMatrix L M)⁻¹ *ᵥ rhs := by
    intro uHat
    rw [isClassicSAV2Predictor_def, ← smul_sub_laplacian_eq_iff hL ha (sq_nonneg ε) uHat rhs]
    refine forall_congr' fun p ↦ ?_
    rw [discreteTimeDiff_apply]; dsimp only [a, rhs]
    constructor <;> intro hp <;> (field_simp [hτ2Ne] at hp ⊢; linarith)
  exact ⟨_, (hEq _).mpr rfl, fun uHat hu ↦ (hEq uHat).mp hu⟩

/-- Single time step $(u^n, r^n) \mapsto (u^{n+1}, r^{n+1})$ of the Crank–Nicolson second-order
classic SAV scheme (SAV2) with predicted midpoint state `uHat`, guarded by
$E_{2h}(\widehat{u}^{n+1/2}) + \delta > 0$. -/
structure IsClassicSAV2Step (L ε κ δ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uCurr : ZMod M × ZMod M → ℝ) (rCurr : ℝ) (uHat : ZMod M × ZMod M → ℝ)
    (uNext : ZMod M × ZMod M → ℝ) (rNext : ℝ) : Prop where
  /-- Half-step semi-implicit predictor equation satisfied by `uHat`. -/
  predictor : IsClassicSAV2Predictor L ε κ τ M f uCurr uHat
  /-- Strict positivity of $E_{2h}(\widehat{u}^{n+1/2}) + \delta$ guarding the square root. -/
  radicandPos : 0 < discreteSplitPotentialEnergy L M κ F uHat + δ
  /-- Crank–Nicolson midpoint linear update equation for $u^{n+1}$. -/
  stateEq : ∀ p : ZMod M × ZMod M,
    discreteTimeDiff τ uNext uCurr p =
      ε ^ 2 * discreteLaplacian L M (discreteMidpoint uNext uCurr) p -
        κ * discreteMidpoint uNext uCurr p +
        ((rNext + rCurr) / (2 * Real.sqrt (discreteSplitPotentialEnergy L M κ F uHat + δ))) *
          (f (uHat p) + κ * uHat p)
  /-- Crank–Nicolson scalar auxiliary update equation for $r^{n+1}$. -/
  auxEq : (rNext - rCurr) / τ =
    -(1 / (2 * Real.sqrt (discreteSplitPotentialEnergy L M κ F uHat + δ))) *
      discreteInner L M (fun p ↦ f (uHat p) + κ * uHat p) (discreteTimeDiff τ uNext uCurr)

/-- **Unique solvability of classic SAV2**: for any $0 < L$, $0 \le \kappa$, $0 < \tau$, and
predictor `uHat` satisfying `IsClassicSAV2Predictor` with
$E_{2h}(\widehat{u}^{n+1/2}) + \delta > 0$, there exists a unique pair $(u^{n+1}, r^{n+1})$
satisfying `IsClassicSAV2Step`. -/
theorem existsUnique_classicSAV2Step {L ε κ δ τ : ℝ} {M : ℕ} [NeZero M]
    (F f : ℝ → ℝ) (uCurr : ZMod M × ZMod M → ℝ) (rCurr : ℝ) (uHat : ZMod M × ZMod M → ℝ)
    (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ)
    (hPred : IsClassicSAV2Predictor L ε κ τ M f uCurr uHat)
    (hRad : 0 < discreteSplitPotentialEnergy L M κ F uHat + δ) :
    ∃! q : (ZMod M × ZMod M → ℝ) × ℝ,
      IsClassicSAV2Step L ε κ δ τ M F f uCurr rCurr uHat q.1 q.2 := by
  let S := Real.sqrt (discreteSplitPotentialEnergy L M κ F uHat + δ)
  have hSNe : S ≠ 0 := (Real.sqrt_pos.mpr hRad).ne'
  have hτNe : τ ≠ 0 := hτ.ne'
  let b : ZMod M × ZMod M → ℝ := fun p ↦ (f (uHat p) + κ * uHat p) / S
  have hbEq : (fun p ↦ f (uHat p) + κ * uHat p) = S • b := by
    ext p; dsimp only [Pi.smul_apply, smul_eq_mul, b]; field_simp [hSNe]
  let rhs₀ : ZMod M × ZMod M → ℝ := fun p ↦
    (τ⁻¹ - κ / 2) * uCurr p + (ε ^ 2 / 2) * discreteLaplacian L M uCurr p
  have ha : 0 < τ⁻¹ + κ / 2 :=
    add_pos_of_pos_of_nonneg (inv_pos.mpr hτ) (div_nonneg hκ zero_le_two)
  have hc : 0 ≤ ε ^ 2 / 2 := div_nonneg (sq_nonneg ε) zero_le_two
  obtain ⟨⟨uSol, μSol⟩, hSol, hUniq⟩ := existsUnique_coupled_laplacian_step hL ha hc
    (by norm_num : (0 : ℝ) < 1 / 4) rhs₀ b uCurr (μ₀ := rCurr)
  have hStepIff : ∀ (uNext : ZMod M × ZMod M → ℝ) (rNext : ℝ),
      IsClassicSAV2Step L ε κ δ τ M F f uCurr rCurr uHat uNext rNext ↔
        (∀ p, (τ⁻¹ + κ / 2) * uNext p - (ε ^ 2 / 2) * discreteLaplacian L M uNext p =
          rhs₀ p + ((rNext + rCurr) / 2) * b p) ∧
          (rNext + rCurr) / 2 - rCurr = -(1 / 4) * discreteInner L M b (uNext - uCurr) := by
    intro uNext rNext
    refine ⟨fun ⟨_, _, hs, haux⟩ ↦ ⟨fun p ↦ ?_, ?_⟩, fun ⟨hs, haux⟩ ↦ ⟨hPred, hRad, fun p ↦ ?_, ?_⟩⟩
    · have hsp := hs p
      rw [discreteTimeDiff_apply, discreteLaplacian_discreteMidpoint, discreteMidpoint_apply] at hsp
      dsimp only [rhs₀, b, S]; field_simp [hτNe, hSNe] at hsp ⊢; linarith
    · rw [discreteTimeDiff_def, discreteInner_smul_right, hbEq, discreteInner_smul_left] at haux
      dsimp only [S] at haux; field_simp [hτNe, hSNe] at haux ⊢; linarith
    · have hsp := hs p
      rw [discreteTimeDiff_apply, discreteLaplacian_discreteMidpoint, discreteMidpoint_apply]
      dsimp only [rhs₀, b, S] at hsp ⊢; field_simp [hτNe, hSNe] at hsp ⊢; linarith
    · rw [discreteTimeDiff_def, discreteInner_smul_right, hbEq, discreteInner_smul_left]
      dsimp only [S]; field_simp [hτNe, hSNe] at haux ⊢; linarith
  refine ⟨(uSol, 2 * μSol - rCurr), ?_, ?_⟩
  · refine (hStepIff uSol (2 * μSol - rCurr)).mpr ?_
    rwa [show (2 * μSol - rCurr + rCurr) / 2 = μSol by ring]
  · rintro ⟨uNext, rNext⟩ hq
    have heq := hUniq (uNext, (rNext + rCurr) / 2) ((hStepIff uNext rNext).mp hq)
    obtain ⟨rfl, hμ⟩ := Prod.mk.injEq _ _ _ _ |>.mp heq
    exact Prod.ext rfl (by linarith)

/-- **Exact modified-energy dissipation identity for classic SAV2**: for any $\tau \neq 0$,
$$\overline{E}_h(u^{n+1}, r^{n+1}) - \overline{E}_h(u^n, r^n)
  = -\tau^{-1} \|u^{n+1} - u^n\|^2.$$ -/
theorem classicSAV2_modifiedEnergy_sub {L ε κ δ τ : ℝ} {M : ℕ} [NeZero M]
    {F f : ℝ → ℝ} {uCurr uHat uNext : ZMod M × ZMod M → ℝ} {rCurr rNext : ℝ}
    (hτ : τ ≠ 0) (hStep : IsClassicSAV2Step L ε κ δ τ M F f uCurr rCurr uHat uNext rNext) :
    classicSAVModifiedEnergy L M ε κ δ uNext rNext -
        classicSAVModifiedEnergy L M ε κ δ uCurr rCurr =
      -τ⁻¹ * (discreteL2Norm L M (uNext - uCurr)) ^ 2 := by
  let S := Real.sqrt (discreteSplitPotentialEnergy L M κ F uHat + δ)
  have hSNe : S ≠ 0 := (Real.sqrt_pos.mpr hStep.radicandPos).ne'
  let w : ZMod M × ZMod M → ℝ := fun p ↦ f (uHat p) + κ * uHat p
  have hbal := cn_state_energy_balance (coef := (rNext + rCurr) / (2 * S)) (w := w) hStep.stateEq
  have haux := hStep.auxEq
  rw [discreteTimeDiff_def, discreteInner_smul_right] at haux
  have hrTerm : ((rNext + rCurr) / (2 * S)) * discreteInner L M w (uNext - uCurr) =
      -(rNext ^ 2 - rCurr ^ 2) := by
    change (rNext - rCurr) / τ = -(1 / (2 * S)) * (τ⁻¹ * discreteInner L M w (uNext - uCurr))
      at haux
    have h1 : discreteInner L M w (uNext - uCurr) = -2 * S * (rNext - rCurr) := by
      field_simp [hτ, hSNe] at haux; linarith
    rw [h1]; field_simp [hSNe]; ring
  rw [classicSAVModifiedEnergy_def, classicSAVModifiedEnergy_def]
  linear_combination hbal + hrTerm

/-- **Unconditional modified-energy dissipation for classic SAV2**: for any $0 < \tau$,
$\overline{E}_h(u^{n+1}, r^{n+1}) \le \overline{E}_h(u^n, r^n)$. -/
theorem classicSAV2_modifiedEnergy_le {L ε κ δ τ : ℝ} {M : ℕ} [NeZero M]
    {F f : ℝ → ℝ} {uCurr uHat uNext : ZMod M × ZMod M → ℝ} {rCurr rNext : ℝ}
    (hτ : 0 < τ)
    (hStep : IsClassicSAV2Step L ε κ δ τ M F f uCurr rCurr uHat uNext rNext) :
    classicSAVModifiedEnergy L M ε κ δ uNext rNext ≤
      classicSAVModifiedEnergy L M ε κ δ uCurr rCurr := by
  have hsub := classicSAV2_modifiedEnergy_sub hτ.ne' hStep
  have hnn : 0 ≤ τ⁻¹ * (discreteL2Norm L M (uNext - uCurr)) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hτ.le) (sq_nonneg _)
  linarith

end ClassicSAV

/-! ### 4. Exponential SAV Schemes (ESAV1 and ESAV2) -/

section ExponentialSAV

/-- Logarithmic modified discrete energy for the exponential SAV (ESAV) schemes:
$$\widetilde{E}_h(v, r) = \frac{\varepsilon^2}{2} \|\nabla_h v\|^2 + \frac{\kappa}{2} \|v\|^2
  + \ln r.$$ -/
@[expose]
noncomputable def esavModifiedEnergy (L : ℝ) (M : ℕ) [NeZero M]
    (ε κ : ℝ) (v : ZMod M × ZMod M → ℝ) (r : ℝ) : ℝ :=
  (ε ^ 2 / 2) * (discreteVecL2Norm L M (discreteGrad L M v)) ^ 2 +
    (κ / 2) * (discreteL2Norm L M v) ^ 2 + Real.log r

/-- Definitional unfolding of `esavModifiedEnergy`. -/
theorem esavModifiedEnergy_def (L : ℝ) (M : ℕ) [NeZero M]
    (ε κ : ℝ) (v : ZMod M × ZMod M → ℝ) (r : ℝ) :
    esavModifiedEnergy L M ε κ v r =
      (ε ^ 2 / 2) * (discreteVecL2Norm L M (discreteGrad L M v)) ^ 2 +
        (κ / 2) * (discreteL2Norm L M v) ^ 2 + Real.log r := rfl

/-- Exact consistency of `esavModifiedEnergy` with `discreteAllenCahnEnergy` at the canonical
exponential auxiliary variable $r = \exp(E_{2h}(v))$. -/
@[simp, grind =]
theorem esavModifiedEnergy_exp (L : ℝ) (M : ℕ) [NeZero M]
    (ε κ : ℝ) (F : ℝ → ℝ) (v : ZMod M × ZMod M → ℝ) :
    esavModifiedEnergy L M ε κ v (Real.exp (discreteSplitPotentialEnergy L M κ F v)) =
      discreteAllenCahnEnergy L M ε F v := by
  rw [esavModifiedEnergy_def, Real.log_exp, discreteAllenCahnEnergy_eq_split L M ε κ F v]
private lemma pos_and_log_eq_iff {r X : ℝ} :
    0 < r ∧ Real.log r = X ↔ r = Real.exp X :=
  ⟨fun ⟨hr, hlog⟩ ↦ by rw [← hlog, Real.exp_log hr],
   fun hr ↦ by rw [hr]; exact ⟨Real.exp_pos X, Real.log_exp X⟩⟩

/-- Single time step $(u^n, r^n) \mapsto (u^{n+1}, r^{n+1})$ of the first-order stabilized
exponential SAV scheme (ESAV1), guarding `Real.log` via $r^n > 0$ and $r^{n+1} > 0$. -/
structure IsESAV1Step (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uCurr : ZMod M × ZMod M → ℝ) (rCurr : ℝ)
    (uNext : ZMod M × ZMod M → ℝ) (rNext : ℝ) : Prop where
  /-- Strict positivity $r^n > 0$ guarding $\ln r^n$. -/
  rCurrPos : 0 < rCurr
  /-- Strict positivity $r^{n+1} > 0$ guarding $\ln r^{n+1}$. -/
  rNextPos : 0 < rNext
  /-- Linear semi-implicit phase-field update equation for $u^{n+1}$. -/
  stateEq : ∀ p : ZMod M × ZMod M,
    discreteTimeDiff τ uNext uCurr p =
      ε ^ 2 * discreteLaplacian L M uNext p - κ * uNext p +
        (rCurr / Real.exp (discreteSplitPotentialEnergy L M κ F uCurr)) *
          (f (uCurr p) + κ * uCurr p)
  /-- Logarithmic auxiliary variable update equation for $r^{n+1}$. -/
  auxEq : (Real.log rNext - Real.log rCurr) / τ =
    -(rCurr / Real.exp (discreteSplitPotentialEnergy L M κ F uCurr)) *
      discreteInner L M (fun p ↦ f (uCurr p) + κ * uCurr p) (discreteTimeDiff τ uNext uCurr)

/-- **Unique solvability of ESAV1**: for any $0 < L$, $0 \le \kappa$, $0 < \tau$, and $0 < r^n$,
there exists a unique pair $(u^{n+1}, r^{n+1})$ satisfying `IsESAV1Step` (automatically preserving
$r^{n+1} > 0$). -/
theorem existsUnique_esav1Step {L ε κ τ : ℝ} {M : ℕ} [NeZero M]
    (F f : ℝ → ℝ) (uCurr : ZMod M × ZMod M → ℝ) (rCurr : ℝ)
    (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ) (hrCurr : 0 < rCurr) :
    ∃! q : (ZMod M × ZMod M → ℝ) × ℝ,
      IsESAV1Step L ε κ τ M F f uCurr rCurr q.1 q.2 := by
  have hτNe : τ ≠ 0 := hτ.ne'
  let ρ := rCurr / Real.exp (discreteSplitPotentialEnergy L M κ F uCurr)
  let w : ZMod M × ZMod M → ℝ := fun p ↦ f (uCurr p) + κ * uCurr p
  let a := τ⁻¹ + κ
  have ha : 0 < a := add_pos_of_pos_of_nonneg (inv_pos.mpr hτ) hκ
  let rhs : ZMod M × ZMod M → ℝ := fun p ↦ τ⁻¹ * uCurr p + ρ * w p
  let uSol : ZMod M × ZMod M → ℝ :=
    (a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      ε ^ 2 • discreteLaplacianMatrix L M)⁻¹ *ᵥ rhs
  let rSol : ℝ := Real.exp (Real.log rCurr - ρ * discreteInner L M w (uSol - uCurr))
  have hStepIff : ∀ (uNext : ZMod M × ZMod M → ℝ) (rNext : ℝ),
      IsESAV1Step L ε κ τ M F f uCurr rCurr uNext rNext ↔
        uNext = uSol ∧ rNext = rSol := by
    intro uNext rNext
    have huIff : (∀ p, discreteTimeDiff τ uNext uCurr p =
        ε ^ 2 * discreteLaplacian L M uNext p - κ * uNext p + ρ * w p) ↔ uNext = uSol := by
      rw [← smul_sub_laplacian_eq_iff hL ha (sq_nonneg ε) uNext rhs]
      refine forall_congr' fun p ↦ ?_
      rw [discreteTimeDiff_apply]; dsimp only [a, rhs]
      constructor <;> intro hp <;> (field_simp [hτNe] at hp ⊢; linarith)
    refine ⟨fun ⟨_, hrNext, hs, haux⟩ ↦ ?_, fun ⟨hu, hr⟩ ↦ ?_⟩
    · have huEq : uNext = uSol := huIff.mp hs; subst huEq
      rw [discreteTimeDiff_def, discreteInner_smul_right] at haux
      have hlog : Real.log rNext = Real.log rCurr - ρ * discreteInner L M w (uSol - uCurr) := by
        change (Real.log rNext - Real.log rCurr) / τ = -ρ * (τ⁻¹ * discreteInner L M w _) at haux
        field_simp [hτNe] at haux; linarith
      exact ⟨rfl, pos_and_log_eq_iff.mp ⟨hrNext, hlog⟩⟩
    · subst hu hr
      obtain ⟨hrPos, hlog⟩ := pos_and_log_eq_iff.mpr rfl
      refine ⟨hrCurr, hrPos, huIff.mpr rfl, ?_⟩
      rw [discreteTimeDiff_def, discreteInner_smul_right, hlog]
      dsimp only [ρ, w]; field_simp [hτNe]; ring
  exact ⟨(uSol, rSol), (hStepIff uSol rSol).mpr ⟨rfl, rfl⟩,
    fun q hq ↦ by obtain ⟨h1, h2⟩ := (hStepIff q.1 q.2).mp hq; exact Prod.ext h1 h2⟩

/-- **Exact modified-energy dissipation identity for ESAV1**: for any $\tau \neq 0$,
$$\widetilde{E}_h(u^{n+1}, r^{n+1}) - \widetilde{E}_h(u^n, r^n)
  = -\tau^{-1} \|u^{n+1} - u^n\|^2 - \frac{\varepsilon^2}{2} \|\nabla_h(u^{n+1} - u^n)\|^2
    - \frac{\kappa}{2} \|u^{n+1} - u^n\|^2.$$ -/
theorem esav1_modifiedEnergy_sub {L ε κ τ : ℝ} {M : ℕ} [NeZero M]
    {F f : ℝ → ℝ} {uCurr uNext : ZMod M × ZMod M → ℝ} {rCurr rNext : ℝ}
    (hτ : τ ≠ 0) (hStep : IsESAV1Step L ε κ τ M F f uCurr rCurr uNext rNext) :
    esavModifiedEnergy L M ε κ uNext rNext - esavModifiedEnergy L M ε κ uCurr rCurr =
      -τ⁻¹ * (discreteL2Norm L M (uNext - uCurr)) ^ 2 -
        (ε ^ 2 / 2) * (discreteVecL2Norm L M (discreteGrad L M (uNext - uCurr))) ^ 2 -
        (κ / 2) * (discreteL2Norm L M (uNext - uCurr)) ^ 2 := by
  let ρ := rCurr / Real.exp (discreteSplitPotentialEnergy L M κ F uCurr)
  let w : ZMod M × ZMod M → ℝ := fun p ↦ f (uCurr p) + κ * uCurr p
  have hbal := euler_state_energy_balance (coef := ρ) (w := w) hStep.stateEq
  have haux := hStep.auxEq
  rw [discreteTimeDiff_def, discreteInner_smul_right] at haux
  have hlog : Real.log rNext - Real.log rCurr = -ρ * discreteInner L M w (uNext - uCurr) := by
    change (Real.log rNext - Real.log rCurr) / τ = -ρ * (τ⁻¹ * discreteInner L M w _) at haux
    field_simp [hτ] at haux; linarith
  rw [esavModifiedEnergy_def, esavModifiedEnergy_def]
  linear_combination hbal + hlog

/-- **Unconditional modified-energy dissipation for ESAV1**: for any $0 \le \kappa$ and $0 < \tau$,
$\widetilde{E}_h(u^{n+1}, r^{n+1}) \le \widetilde{E}_h(u^n, r^n)$. -/
theorem esav1_modifiedEnergy_le {L ε κ τ : ℝ} {M : ℕ} [NeZero M]
    {F f : ℝ → ℝ} {uCurr uNext : ZMod M × ZMod M → ℝ} {rCurr rNext : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 < τ) (hStep : IsESAV1Step L ε κ τ M F f uCurr rCurr uNext rNext) :
    esavModifiedEnergy L M ε κ uNext rNext ≤ esavModifiedEnergy L M ε κ uCurr rCurr := by
  have hsub := esav1_modifiedEnergy_sub hτ.ne' hStep
  have h1 : 0 ≤ τ⁻¹ * (discreteL2Norm L M (uNext - uCurr)) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hτ.le) (sq_nonneg _)
  have h2 : 0 ≤ (ε ^ 2 / 2) * (discreteVecL2Norm L M (discreteGrad L M (uNext - uCurr))) ^ 2 :=
    mul_nonneg (div_nonneg (sq_nonneg ε) zero_le_two) (sq_nonneg _)
  have h3 : 0 ≤ (κ / 2) * (discreteL2Norm L M (uNext - uCurr)) ^ 2 :=
    mul_nonneg (div_nonneg hκ zero_le_two) (sq_nonneg _)
  linarith

/-- Half-step first-order ESAV predictor generating $(\widehat{u}^{n+1/2}, \widehat{r}^{n+1/2})$
for the Crank–Nicolson ESAV2 scheme, guarding `Real.log` via $r^n > 0$ and
$\widehat{r}^{n+1/2} > 0$. -/
structure IsESAV2PredictorStep (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uCurr : ZMod M × ZMod M → ℝ) (rCurr : ℝ)
    (uHat : ZMod M × ZMod M → ℝ) (rHat : ℝ) : Prop where
  /-- Strict positivity $r^n > 0$ guarding $\ln r^n$. -/
  rCurrPos : 0 < rCurr
  /-- Strict positivity $\widehat{r}^{n+1/2} > 0$ guarding $\ln \widehat{r}^{n+1/2}$. -/
  rHatPos : 0 < rHat
  /-- Half-step semi-implicit state prediction equation for $\widehat{u}^{n+1/2}$. -/
  stateEq : ∀ p : ZMod M × ZMod M,
    discreteTimeDiff (τ / 2) uHat uCurr p =
      ε ^ 2 * discreteLaplacian L M uHat p - κ * uHat p +
        (rCurr / Real.exp (discreteSplitPotentialEnergy L M κ F uCurr)) *
          (f (uCurr p) + κ * uCurr p)
  /-- Half-step logarithmic prediction equation for $\widehat{r}^{n+1/2}$. -/
  auxEq : Real.log rHat - Real.log rCurr =
    -(rCurr / Real.exp (discreteSplitPotentialEnergy L M κ F uCurr)) *
      discreteInner L M (fun p ↦ f (uCurr p) + κ * uCurr p) (uHat - uCurr)

/-- For $\tau \neq 0$, the ESAV2 half-step predictor `IsESAV2PredictorStep` coincides with a single
step of `IsESAV1Step` at half step size $\tau / 2$. -/
theorem isESAV2PredictorStep_iff_isESAV1Step_half {L ε κ τ : ℝ} {M : ℕ} [NeZero M]
    {F f : ℝ → ℝ} {uCurr uHat : ZMod M × ZMod M → ℝ} {rCurr rHat : ℝ} (hτ : τ ≠ 0) :
    IsESAV2PredictorStep L ε κ τ M F f uCurr rCurr uHat rHat ↔
      IsESAV1Step L ε κ (τ / 2) M F f uCurr rCurr uHat rHat := by
  have hτ2 : τ / 2 ≠ 0 := div_ne_zero hτ two_ne_zero
  refine ⟨fun ⟨hc, hh, hs, ha⟩ ↦ ⟨hc, hh, hs, ?_⟩, fun ⟨hc, hh, hs, ha⟩ ↦ ⟨hc, hh, hs, ?_⟩⟩
  · rw [discreteTimeDiff_def, discreteInner_smul_right]; field_simp [hτ2] at ha ⊢; linarith
  · rw [discreteTimeDiff_def, discreteInner_smul_right] at ha; field_simp [hτ2] at ha ⊢; linarith

/-- **Unique solvability of the ESAV2 half-step predictor**: for any $0 < L$, $0 \le \kappa$,
$0 < \tau$, and $0 < r^n$, there exists a unique pair $(\widehat{u}^{n+1/2}, \widehat{r}^{n+1/2})$
satisfying `IsESAV2PredictorStep`. -/
theorem existsUnique_esav2PredictorStep {L ε κ τ : ℝ} {M : ℕ} [NeZero M]
    (F f : ℝ → ℝ) (uCurr : ZMod M × ZMod M → ℝ) (rCurr : ℝ)
    (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ) (hrCurr : 0 < rCurr) :
    ∃! q : (ZMod M × ZMod M → ℝ) × ℝ,
      IsESAV2PredictorStep L ε κ τ M F f uCurr rCurr q.1 q.2 := by
  simpa only [isESAV2PredictorStep_iff_isESAV1Step_half hτ.ne'] using
    existsUnique_esav1Step F f uCurr rCurr hL hκ (half_pos hτ) hrCurr

/-- Single time step $(u^n, r^n) \mapsto (u^{n+1}, r^{n+1})$ of the Crank–Nicolson second-order
exponential SAV scheme (ESAV2) given a midpoint approximation $(\widehat{u}^{n+1/2},
\widehat{r}^{n+1/2})$, guarding `Real.log` and positivity via $r^n > 0$,
$\widehat{r}^{n+1/2} > 0$, and $r^{n+1} > 0$. -/
structure IsESAV2Step (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uCurr : ZMod M × ZMod M → ℝ) (rCurr : ℝ)
    (uHat : ZMod M × ZMod M → ℝ) (rHat : ℝ)
    (uNext : ZMod M × ZMod M → ℝ) (rNext : ℝ) : Prop where
  /-- Strict positivity $r^n > 0$ guarding $\ln r^n$. -/
  rCurrPos : 0 < rCurr
  /-- Strict positivity $\widehat{r}^{n+1/2} > 0$ of the midpoint auxiliary weight. -/
  rHatPos : 0 < rHat
  /-- Strict positivity $r^{n+1} > 0$ guarding $\ln r^{n+1}$. -/
  rNextPos : 0 < rNext
  /-- Crank–Nicolson semi-implicit phase-field update equation for $u^{n+1}$. -/
  stateEq : ∀ p : ZMod M × ZMod M,
    discreteTimeDiff τ uNext uCurr p =
      ε ^ 2 * discreteLaplacian L M (discreteMidpoint uNext uCurr) p -
        κ * discreteMidpoint uNext uCurr p +
        (rHat / Real.exp (discreteSplitPotentialEnergy L M κ F uHat)) *
          (f (uHat p) + κ * uHat p)
  /-- Crank–Nicolson logarithmic auxiliary update equation for $r^{n+1}$. -/
  auxEq : (Real.log rNext - Real.log rCurr) / τ =
    -(rHat / Real.exp (discreteSplitPotentialEnergy L M κ F uHat)) *
      discreteInner L M (fun p ↦ f (uHat p) + κ * uHat p) (discreteTimeDiff τ uNext uCurr)

/-- **Unique solvability of ESAV2**: for any $0 < L$, $0 \le \kappa$, $0 < \tau$, $0 < r^n$, and
any midpoint state $(\widehat{u}^{n+1/2}, \widehat{r}^{n+1/2})$ with $\widehat{r}^{n+1/2} > 0$,
there exists a unique pair $(u^{n+1}, r^{n+1})$ satisfying `IsESAV2Step`. -/
theorem existsUnique_esav2Step {L ε κ τ : ℝ} {M : ℕ} [NeZero M]
    (F f : ℝ → ℝ) (uCurr : ZMod M × ZMod M → ℝ) (rCurr : ℝ)
    (uHat : ZMod M × ZMod M → ℝ) (rHat : ℝ)
    (hL : 0 < L) (hκ : 0 ≤ κ) (hτ : 0 < τ) (hrCurr : 0 < rCurr) (hrHat : 0 < rHat) :
    ∃! q : (ZMod M × ZMod M → ℝ) × ℝ,
      IsESAV2Step L ε κ τ M F f uCurr rCurr uHat rHat q.1 q.2 := by
  have hτNe : τ ≠ 0 := hτ.ne'
  let ρ := rHat / Real.exp (discreteSplitPotentialEnergy L M κ F uHat)
  let w : ZMod M × ZMod M → ℝ := fun p ↦ f (uHat p) + κ * uHat p
  let a := τ⁻¹ + κ / 2
  have ha : 0 < a := add_pos_of_pos_of_nonneg (inv_pos.mpr hτ) (div_nonneg hκ zero_le_two)
  have hc : 0 ≤ ε ^ 2 / 2 := div_nonneg (sq_nonneg ε) zero_le_two
  let rhs : ZMod M × ZMod M → ℝ := fun p ↦
    (τ⁻¹ - κ / 2) * uCurr p + (ε ^ 2 / 2) * discreteLaplacian L M uCurr p + ρ * w p
  let uSol : ZMod M × ZMod M → ℝ :=
    (a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      (ε ^ 2 / 2) • discreteLaplacianMatrix L M)⁻¹ *ᵥ rhs
  let rSol : ℝ := Real.exp (Real.log rCurr - ρ * discreteInner L M w (uSol - uCurr))
  have hStepIff : ∀ (uNext : ZMod M × ZMod M → ℝ) (rNext : ℝ),
      IsESAV2Step L ε κ τ M F f uCurr rCurr uHat rHat uNext rNext ↔
        uNext = uSol ∧ rNext = rSol := by
    intro uNext rNext
    have huIff : (∀ p, discreteTimeDiff τ uNext uCurr p =
        ε ^ 2 * discreteLaplacian L M (discreteMidpoint uNext uCurr) p -
          κ * discreteMidpoint uNext uCurr p + ρ * w p) ↔ uNext = uSol := by
      rw [← smul_sub_laplacian_eq_iff hL ha hc uNext rhs]
      refine forall_congr' fun p ↦ ?_
      rw [discreteTimeDiff_apply, discreteLaplacian_discreteMidpoint, discreteMidpoint_apply]
      dsimp only [a, rhs]; constructor <;> intro hp <;> (field_simp [hτNe] at hp ⊢; linarith)
    refine ⟨fun ⟨_, _, hrNext, hs, haux⟩ ↦ ?_, fun ⟨hu, hr⟩ ↦ ?_⟩
    · have huEq : uNext = uSol := huIff.mp hs; subst huEq
      rw [discreteTimeDiff_def, discreteInner_smul_right] at haux
      have hlog : Real.log rNext = Real.log rCurr - ρ * discreteInner L M w (uSol - uCurr) := by
        change (Real.log rNext - Real.log rCurr) / τ = -ρ * (τ⁻¹ * discreteInner L M w _) at haux
        field_simp [hτNe] at haux; linarith
      exact ⟨rfl, pos_and_log_eq_iff.mp ⟨hrNext, hlog⟩⟩
    · subst hu hr
      obtain ⟨hrPos, hlog⟩ := pos_and_log_eq_iff.mpr rfl
      refine ⟨hrCurr, hrHat, hrPos, huIff.mpr rfl, ?_⟩
      rw [discreteTimeDiff_def, discreteInner_smul_right, hlog]
      dsimp only [ρ, w]; field_simp [hτNe]; ring
  exact ⟨(uSol, rSol), (hStepIff uSol rSol).mpr ⟨rfl, rfl⟩,
    fun q hq ↦ by obtain ⟨h1, h2⟩ := (hStepIff q.1 q.2).mp hq; exact Prod.ext h1 h2⟩

/-- **Exact modified-energy dissipation identity for ESAV2**: for any $\tau \neq 0$,
$$\widetilde{E}_h(u^{n+1}, r^{n+1}) - \widetilde{E}_h(u^n, r^n)
  = -\tau^{-1} \|u^{n+1} - u^n\|^2.$$ -/
theorem esav2_modifiedEnergy_sub {L ε κ τ : ℝ} {M : ℕ} [NeZero M]
    {F f : ℝ → ℝ} {uCurr uHat uNext : ZMod M × ZMod M → ℝ} {rCurr rHat rNext : ℝ}
    (hτ : τ ≠ 0) (hStep : IsESAV2Step L ε κ τ M F f uCurr rCurr uHat rHat uNext rNext) :
    esavModifiedEnergy L M ε κ uNext rNext - esavModifiedEnergy L M ε κ uCurr rCurr =
      -τ⁻¹ * (discreteL2Norm L M (uNext - uCurr)) ^ 2 := by
  let ρ := rHat / Real.exp (discreteSplitPotentialEnergy L M κ F uHat)
  let w : ZMod M × ZMod M → ℝ := fun p ↦ f (uHat p) + κ * uHat p
  have hbal := cn_state_energy_balance (coef := ρ) (w := w) hStep.stateEq
  have haux := hStep.auxEq
  rw [discreteTimeDiff_def, discreteInner_smul_right] at haux
  have hlog : Real.log rNext - Real.log rCurr = -ρ * discreteInner L M w (uNext - uCurr) := by
    change (Real.log rNext - Real.log rCurr) / τ = -ρ * (τ⁻¹ * discreteInner L M w _) at haux
    field_simp [hτ] at haux; linarith
  rw [esavModifiedEnergy_def, esavModifiedEnergy_def]
  linear_combination hbal + hlog

/-- **Unconditional modified-energy dissipation for ESAV2**: for any $0 < \tau$,
$\widetilde{E}_h(u^{n+1}, r^{n+1}) \le \widetilde{E}_h(u^n, r^n)$. -/
theorem esav2_modifiedEnergy_le {L ε κ τ : ℝ} {M : ℕ} [NeZero M]
    {F f : ℝ → ℝ} {uCurr uHat uNext : ZMod M × ZMod M → ℝ} {rCurr rHat rNext : ℝ}
    (hτ : 0 < τ) (hStep : IsESAV2Step L ε κ τ M F f uCurr rCurr uHat rHat uNext rNext) :
    esavModifiedEnergy L M ε κ uNext rNext ≤ esavModifiedEnergy L M ε κ uCurr rCurr := by
  have hsub := esav2_modifiedEnergy_sub hτ.ne' hStep
  have hnn : 0 ≤ τ⁻¹ * (discreteL2Norm L M (uNext - uCurr)) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hτ.le) (sq_nonneg _)
  linarith

end ExponentialSAV

/-! ### 5. Non-Vacuity Witnesses and MBP Counterexamples for Classic SAV1 and ESAV1 -/

section WitnessesAndCounterexamples

/-- Spatially non-constant decaying eigenmode on `ZMod 3 × ZMod 3` solving the linear limit
($f \equiv 0$, $F \equiv 0$) of the space-discrete Allen–Cahn system:
$$u_h(t, i, j) = \exp\!\left(-\frac{27 \varepsilon^2 t}{L^2}\right)
  \begin{cases} 2 / 3, & i = 0, \\ -1 / 3, & i \neq 0. \end{cases}$$ -/
@[expose]
noncomputable def semidiscreteEigenmode (L ε t : ℝ) (p : ZMod 3 × ZMod 3) : ℝ :=
  Real.exp (-27 * ε ^ 2 * t / L ^ 2) * (if p.1 = 0 then (2 / 3 : ℝ) else (-1 / 3 : ℝ))

/-- Definitional unfolding of `semidiscreteEigenmode`. -/
theorem semidiscreteEigenmode_def (L ε t : ℝ) :
    semidiscreteEigenmode L ε t = fun p ↦
      Real.exp (-27 * ε ^ 2 * t / L ^ 2) * (if p.1 = 0 then (2 / 3 : ℝ) else (-1 / 3 : ℝ)) := rfl

/-- Pointwise evaluation of `semidiscreteEigenmode`. -/
@[simp, grind =]
theorem semidiscreteEigenmode_apply (L ε t : ℝ) (p : ZMod 3 × ZMod 3) :
    semidiscreteEigenmode L ε t p =
      Real.exp (-27 * ε ^ 2 * t / L ^ 2) * (if p.1 = 0 then (2 / 3 : ℝ) else (-1 / 3 : ℝ)) := rfl
private lemma discreteLaplacian_stripe_three (L a b : ℝ) (hL : L ≠ 0) (p : ZMod 3 × ZMod 3) :
    discreteLaplacian L 3 (fun q : ZMod 3 × ZMod 3 ↦ if q.1 = 0 then a else b) p =
      (if p.1 = 0 then 2 * (b - a) else a - b) * (9 / L ^ 2) := by
  rcases p with ⟨i, j⟩
  rw [discreteLaplacian_apply, meshStep_def]
  have h10 : ((1 : ZMod 3) = 0) = False := by decide
  have h20 : ((2 : ZMod 3) = 0) = False := by decide
  fin_cases i
  · change ((if (1 : ZMod 3) = 0 then a else b) + (if (2 : ZMod 3) = 0 then a else b) +
        a + a - 4 * a) / (L / (3 : ℕ)) ^ 2 = 2 * (b - a) * (9 / L ^ 2)
    simp only [h10, h20, ite_false]; field_simp [hL]; ring
  · change ((if (2 : ZMod 3) = 0 then a else b) + a +
        (if (1 : ZMod 3) = 0 then a else b) + (if (1 : ZMod 3) = 0 then a else b) -
        4 * (if (1 : ZMod 3) = 0 then a else b)) / (L / (3 : ℕ)) ^ 2 =
      (if (1 : ZMod 3) = 0 then 2 * (b - a) else a - b) * (9 / L ^ 2)
    simp only [h10, h20, ite_false]; field_simp [hL]; ring
  · change (a + (if (1 : ZMod 3) = 0 then a else b) +
        (if (2 : ZMod 3) = 0 then a else b) + (if (2 : ZMod 3) = 0 then a else b) -
        4 * (if (2 : ZMod 3) = 0 then a else b)) / (L / (3 : ℕ)) ^ 2 =
      (if (2 : ZMod 3) = 0 then 2 * (b - a) else a - b) * (9 / L ^ 2)
    simp only [h10, h20, ite_false]; field_simp [hL]; ring

/-- `semidiscreteEigenmode L ε` is an exact spatially non-constant solution of
`IsSemidiscreteAllenCahnSolution` on `ZMod 3 × ZMod 3` for any $0 < L$, $T \in \mathbb{R}$, and
$\varepsilon \in \mathbb{R}$ with $f \equiv 0$. -/
theorem isSemidiscreteAllenCahnSolution_semidiscreteEigenmode {L : ℝ} (hL : 0 < L) (T ε : ℝ) :
    IsSemidiscreteAllenCahnSolution L T ε 3 (fun _ ↦ 0)
      (semidiscreteEigenmode L ε 0) (semidiscreteEigenmode L ε) := by
  have hLNe : L ≠ 0 := hL.ne'
  let v₀ : ZMod 3 × ZMod 3 → ℝ := fun p ↦ if p.1 = 0 then (2 / 3 : ℝ) else (-1 / 3 : ℝ)
  have hv₀Lap : ∀ p : ZMod 3 × ZMod 3, discreteLaplacian L 3 v₀ p = (-27 / L ^ 2) * v₀ p := by
    intro p
    have hlap := discreteLaplacian_stripe_three L (2 / 3) (-1 / 3) hLNe p
    dsimp only [v₀] at hlap ⊢; rw [hlap]; split_ifs <;> ring
  refine ⟨fun p ↦ ?_, rfl, fun t _ p ↦ ?_⟩
  · have hfn : (fun s ↦ semidiscreteEigenmode L ε s p) =
        fun s ↦ Real.exp ((-27 * ε ^ 2 / L ^ 2) * s) * v₀ p :=
      funext fun s ↦ by simp only [semidiscreteEigenmode_apply, v₀]; ring_nf
    rw [hfn]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).continuousOn
  · let α := -27 * ε ^ 2 / L ^ 2
    have hfn : (fun s ↦ semidiscreteEigenmode L ε s p) = fun s ↦ Real.exp (α * s) * v₀ p :=
      funext fun s ↦ by simp only [semidiscreteEigenmode_apply, α, v₀]; ring_nf
    rw [hfn]
    have hd : HasDerivAt (fun s ↦ Real.exp (α * s) * v₀ p)
        (α * Real.exp (α * t) * v₀ p) t :=
      ((((hasDerivAt_id t).const_mul α).exp).mul_const (v₀ p)).congr_deriv (by dsimp; ring)
    refine hd.congr_deriv ?_
    have hsmul : semidiscreteEigenmode L ε t = Real.exp (α * t) • v₀ :=
      funext fun q ↦ by
        simp only [semidiscreteEigenmode_apply, Pi.smul_apply, smul_eq_mul, α, v₀]; ring_nf
    rw [hsmul, discreteLaplacian_smul, Pi.smul_apply, smul_eq_mul, hv₀Lap p]
    dsimp only [α]; ring

/-- Joint non-vacuity witness for the semidiscrete Allen–Cahn theory: `semidiscreteEigenmode` is
spatially non-constant at $t = 0$, satisfies discrete energy monotonicity $E_h(u(T)) \le E_h(u(0))$,
and satisfies the semidiscrete MBP bound $\|u(t)\|_\infty \le 1$ on $[0, T]$. -/
theorem semidiscreteEigenmode_energy_and_mbp {L T ε : ℝ} (hL : 0 < L) (hT : 0 ≤ T) :
    semidiscreteEigenmode L ε 0 (0, 0) ≠ semidiscreteEigenmode L ε 0 (1, 0) ∧
      discreteAllenCahnEnergy L 3 ε (fun _ ↦ 0) (semidiscreteEigenmode L ε T) ≤
        discreteAllenCahnEnergy L 3 ε (fun _ ↦ 0) (semidiscreteEigenmode L ε 0) ∧
      ∀ t ∈ Set.Icc 0 T, ‖semidiscreteEigenmode L ε t‖ ≤ 1 := by
  have hsol := isSemidiscreteAllenCahnSolution_semidiscreteEigenmode hL T ε
  refine ⟨?_, ?_, ?_⟩
  · have h0 : semidiscreteEigenmode L ε 0 (0, 0) = 2 / 3 := by simp [semidiscreteEigenmode_apply]
    have h1 : semidiscreteEigenmode L ε 0 (1, 0) = -1 / 3 := by simp [semidiscreteEigenmode_apply]
    linarith
  · exact discreteAllenCahnEnergy_antitone hL
      (fun _ ↦ (hasDerivAt_const _ (0 : ℝ)).congr_deriv (by ring)) hsol
      ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  · refine semidiscrete_allenCahn_mbp hL contDiff_const
      (by rw [satisfiesMBPCondition_def]; exact ⟨le_rfl, le_rfl⟩) hsol
      (norm_grid_le_iff.mpr fun p ↦ ?_)
    simp only [semidiscreteEigenmode_apply, mul_zero, zero_div, Real.exp_zero, one_mul]
    split_ifs <;> norm_num
private lemma sum_zmod3_prod_fst (g : ZMod 3 → ℝ) :
    ∑ p : ZMod 3 × ZMod 3, g p.1 = 3 * (g 0 + g 1 + g 2) := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [huniv]
  simp only [Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
    Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))),
    Finset.sum_singleton]
  ring

/-- **Failure of the discrete maximum bound principle for classic SAV1**: for the cubic double-well
potential $F(u) = \frac{1}{4}(u^2 - 1)^2$ and reaction $f(u) = u - u^3$ with $\beta = 1$ and sharp
stabilization parameter $\kappa = 2 = \|f'\|_{C[-1, 1]}$ (satisfying `SatisfiesMBPCondition 1 f`,
`derivSupNorm 1 f ≤ 2`, and $E_{2h}(v) + \delta > 0$ on $\|v\|_\infty \le 1$ with
$\delta = 26 / 25 > 1$), there exists a spatially non-constant initial state $u^0$ on
`ZMod 3 × ZMod 3` with $\|u^0\|_\infty \le 1$ such that from $r^0 = \sqrt{E_{2h}(u^0) + \delta}$,
the unique classic SAV1 iterate $(u^1, r^1)$ at $L = 1$, $\varepsilon = 1$, $\tau = 1$ has
$r^1 > 0$ yet violates the MBP with $1 < \|u^1\|_\infty$ (and every valid SAV1 step from
$(u^0, r^0)$ satisfies $1 < \|u^1\|_\infty$). -/
theorem classicSAV1_doubleWell_not_mbp :
    let F : ℝ → ℝ := fun u ↦ (1 / 4) * (u ^ 2 - 1) ^ 2
    let f : ℝ → ℝ := fun u ↦ u - u ^ 3
    SatisfiesMBPCondition 1 f ∧
      derivSupNorm 1 f ≤ 2 ∧
      (∀ u : ℝ, HasDerivAt F (-f u) u) ∧
      ∃ u0 : ZMod 3 × ZMod 3 → ℝ,
        ‖u0‖ ≤ 1 ∧
        let r0 := Real.sqrt (discreteSplitPotentialEnergy 1 3 2 F u0 + 26 / 25)
        (∃ u1 : ZMod 3 × ZMod 3 → ℝ, ∃ r1 : ℝ,
          0 < r1 ∧ IsClassicSAV1Step 1 1 2 (26 / 25) 1 3 F f u0 r0 u1 r1 ∧ 1 < ‖u1‖) ∧
        (∀ (u1 : ZMod 3 × ZMod 3 → ℝ) (r1 : ℝ),
          IsClassicSAV1Step 1 1 2 (26 / 25) 1 3 F f u0 r0 u1 r1 → 1 < ‖u1‖) := by
  intro F f
  have hmbp : SatisfiesMBPCondition 1 f := by
    rw [satisfiesMBPCondition_def]; dsimp only [f]; norm_num
  have hκ : derivSupNorm 1 f ≤ 2 := derivSupNorm_doubleWell_one.le
  have hFf : ∀ u : ℝ, HasDerivAt F (-f u) u := fun u ↦ by
    dsimp only [F, f]
    exact ((((hasDerivAt_pow 2 u).sub_const 1).pow 2).const_mul (1 / 4)).congr_deriv
      (by dsimp; ring)
  let u0 : ZMod 3 × ZMod 3 → ℝ := fun p ↦ if p.1 = 0 then (-1 : ℝ) else (1 : ℝ)
  let u1 : ZMod 3 × ZMod 3 → ℝ := fun p ↦ if p.1 = 0 then (53 / 65 : ℝ) else (106 / 65 : ℝ)
  let r1 : ℝ := 73 / 65
  have hu0Norm : ‖u0‖ ≤ 1 := norm_grid_le_iff.mpr fun p ↦ by
    dsimp only [u0]; split_ifs <;> norm_num
  have hE2 : discreteSplitPotentialEnergy 1 3 2 F u0 = -1 := by
    rw [discreteSplitPotentialEnergy_def, discreteInner_def, meshStep_def]
    have hsum : ∑ p : ZMod 3 × ZMod 3, (F (u0 p) - (2 / 2) * (u0 p) ^ 2) * 1 =
        ∑ p : ZMod 3 × ZMod 3, (if p.1 = 0 then (-1 : ℝ) else (-1 : ℝ)) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_; dsimp only [F, u0]; split_ifs <;> norm_num
    rw [hsum, sum_zmod3_prod_fst (fun i ↦ if i = 0 then (-1 : ℝ) else (-1 : ℝ))]; norm_num
  have hRad : 0 < discreteSplitPotentialEnergy 1 3 2 F u0 + 26 / 25 := by rw [hE2]; norm_num
  have hr0Eq : Real.sqrt (discreteSplitPotentialEnergy 1 3 2 F u0 + 26 / 25) = 1 / 5 := by
    rw [hE2, show (-1 : ℝ) + 26 / 25 = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hStep : IsClassicSAV1Step 1 1 2 (26 / 25) 1 3 F f u0
      (Real.sqrt (discreteSplitPotentialEnergy 1 3 2 F u0 + 26 / 25)) u1 r1 := by
    refine ⟨hRad, fun p ↦ ?_, ?_⟩
    · have hlap := discreteLaplacian_stripe_three 1 (53 / 65) (106 / 65) one_ne_zero p
      change discreteTimeDiff 1 u1 u0 p =
        1 ^ 2 * discreteLaplacian 1 3 u1 p - 2 * u1 p +
          (r1 / Real.sqrt (discreteSplitPotentialEnergy 1 3 2 F u0 + 26 / 25)) *
            (f (u0 p) + 2 * u0 p)
      rw [discreteTimeDiff_apply, hr0Eq]; dsimp only [u1, u0, r1, f] at hlap ⊢
      rw [hlap]; split_ifs <;> norm_num
    · rw [hr0Eq, discreteTimeDiff_def, discreteInner_def, meshStep_def]
      have hsum : ∑ p : ZMod 3 × ZMod 3,
          (f (u0 p) + 2 * u0 p) * (((1 : ℝ)⁻¹ • (u1 - u0)) p) =
          ∑ p : ZMod 3 × ZMod 3,
            (if p.1 = 0 then (-2 : ℝ) * (118 / 65) else (2 : ℝ) * (41 / 65)) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        dsimp only [f, u0, u1]; split_ifs <;> norm_num
      have h10 : ((1 : ZMod 3) = 0) = False := by decide
      have h20 : ((2 : ZMod 3) = 0) = False := by decide
      rw [hsum,
        sum_zmod3_prod_fst (fun i ↦ if i = 0 then (-2 : ℝ) * (118 / 65) else (2 : ℝ) * (41 / 65))]
      simp only [ite_true, h10, h20, ite_false, r1]; norm_num
  have hu1Gt : 1 < ‖u1‖ := by
    have h10 : ((1 : ZMod 3) = 0) = False := by decide
    have hpt : |(u1 (1, 0))| = 106 / 65 := by
      simp only [u1, h10, ite_false]; norm_num
    linarith [abs_apply_le_norm u1 (1, 0)]
  refine ⟨hmbp, hκ, hFf, u0, hu0Norm, ⟨⟨u1, r1, by norm_num [r1], hStep, hu1Gt⟩, ?_⟩⟩
  intro uNext rNext hNext
  obtain ⟨_, _, hUniq⟩ := existsUnique_classicSAV1Step F f u0
    (Real.sqrt (discreteSplitPotentialEnergy 1 3 2 F u0 + 26 / 25))
    zero_lt_one (by norm_num) zero_lt_one hRad
  have heq : (uNext, rNext) = (u1, r1) :=
    (hUniq (uNext, rNext) hNext).trans (hUniq (u1, r1) hStep).symm
  obtain ⟨rfl, _⟩ := Prod.mk.injEq _ _ _ _ |>.mp heq
  exact hu1Gt
private lemma discreteSplitPotentialEnergy_const (L : ℝ) (M : ℕ) [NeZero M]
    (κ c : ℝ) (F : ℝ → ℝ) :
    discreteSplitPotentialEnergy L M κ F (fun _ ↦ c) =
      L ^ 2 * (F c - (κ / 2) * c ^ 2) := by
  have hc : (fun _ : ZMod M × ZMod M ↦ F c - (κ / 2) * c ^ 2) =
      (F c - (κ / 2) * c ^ 2) • fun _ ↦ (1 : ℝ) := by ext; simp
  rw [discreteSplitPotentialEnergy_def, hc, discreteInner_smul_left, discreteInner_one_one]; ring
private lemma isESAV1Step_const {L ε κ τ cCurr cNext logRCurr logRNext : ℝ}
    {M : ℕ} [NeZero M] {F f : ℝ → ℝ} (hτ : τ ≠ 0)
    (hState : (cNext - cCurr) / τ =
      -κ * cNext +
        Real.exp (logRCurr - L ^ 2 * (F cCurr - (κ / 2) * cCurr ^ 2)) *
          (f cCurr + κ * cCurr))
    (hAux : logRNext =
      logRCurr -
        Real.exp (logRCurr - L ^ 2 * (F cCurr - (κ / 2) * cCurr ^ 2)) *
          L ^ 2 * (f cCurr + κ * cCurr) * (cNext - cCurr)) :
    IsESAV1Step L ε κ τ M F f (fun _ ↦ cCurr) (Real.exp logRCurr)
      (fun _ ↦ cNext) (Real.exp logRNext) := by
  have hE2 := discreteSplitPotentialEnergy_const L M κ cCurr F
  have hRatio : Real.exp logRCurr /
      Real.exp (discreteSplitPotentialEnergy L M κ F (fun _ ↦ cCurr)) =
      Real.exp (logRCurr - L ^ 2 * (F cCurr - (κ / 2) * cCurr ^ 2)) := by
    rw [hE2, ← Real.exp_sub]
  refine ⟨Real.exp_pos _, Real.exp_pos _, fun p ↦ ?_, ?_⟩
  · rw [discreteTimeDiff_apply, discreteLaplacian_const, Pi.zero_apply, mul_zero, zero_sub,
      hRatio, hState]; ring
  · rw [Real.log_exp, Real.log_exp, hRatio, discreteTimeDiff_def]
    have hw : (fun _ : ZMod M × ZMod M ↦ f cCurr + κ * cCurr) =
        (f cCurr + κ * cCurr) • fun _ ↦ (1 : ℝ) := by ext; simp
    have hd : τ⁻¹ • ((fun _ : ZMod M × ZMod M ↦ cNext) - fun _ ↦ cCurr) =
        (τ⁻¹ * (cNext - cCurr)) • fun _ ↦ (1 : ℝ) := by ext; simp
    rw [hw, hd, discreteInner_smul_left, discreteInner_smul_right, discreteInner_one_one, hAux]
    field_simp [hτ]; ring

/-- **Failure of the discrete maximum bound principle for ESAV1**: for the cubic double-well
potential $F(u) = \frac{1}{4}(u^2 - 1)^2$ and reaction $f(u) = u - u^3$ with $\beta = 1$ and sharp
stabilization parameter $\kappa = 2 = \|f'\|_{C[-1, 1]}$ (satisfying `SatisfiesMBPCondition 1 f`
and `derivSupNorm 1 f ≤ 2`), starting from $u^0 \equiv 1 / 2$ on `ZMod 3 × ZMod 3`
($\|u^0\|_\infty = 1 / 2 \le 1$) and the canonical initial auxiliary variable
$r^0 = \exp(E_{2h}(u^0))$ at $L = 10$, $\varepsilon = 1$, $\tau = 1$, the unique two-step ESAV1
trajectory $(u^0, r^0) \mapsto (u^1, r^1) \mapsto (u^2, r^2)$ violates the MBP at step 2 with
$1 < \|u^2\|_\infty$. -/
theorem esav1_doubleWell_not_mbp :
    let F : ℝ → ℝ := fun u ↦ (1 / 4) * (u ^ 2 - 1) ^ 2
    let f : ℝ → ℝ := fun u ↦ u - u ^ 3
    let u0 : ZMod 3 × ZMod 3 → ℝ := fun _ ↦ 1 / 2
    let r0 : ℝ := Real.exp (discreteSplitPotentialEnergy 10 3 2 F u0)
    SatisfiesMBPCondition 1 f ∧
      derivSupNorm 1 f ≤ 2 ∧
      (∀ u : ℝ, HasDerivAt F (-f u) u) ∧
      ‖u0‖ ≤ 1 ∧
      (∃ (u1 u2 : ZMod 3 × ZMod 3 → ℝ) (r1 r2 : ℝ),
        IsESAV1Step 10 1 2 1 3 F f u0 r0 u1 r1 ∧
          IsESAV1Step 10 1 2 1 3 F f u1 r1 u2 r2 ∧
          1 < ‖u2‖) ∧
      (∀ (u1 u2 : ZMod 3 × ZMod 3 → ℝ) (r1 r2 : ℝ),
        IsESAV1Step 10 1 2 1 3 F f u0 r0 u1 r1 →
          IsESAV1Step 10 1 2 1 3 F f u1 r1 u2 r2 →
          1 < ‖u2‖) := by
  intro F f u0 r0
  have hmbp : SatisfiesMBPCondition 1 f := by
    rw [satisfiesMBPCondition_def]; dsimp only [f]; norm_num
  have hκ : derivSupNorm 1 f ≤ 2 := derivSupNorm_doubleWell_one.le
  have hFf : ∀ u : ℝ, HasDerivAt F (-f u) u := fun u ↦ by
    dsimp only [F, f]
    exact ((((hasDerivAt_pow 2 u).sub_const 1).pow 2).const_mul (1 / 4)).congr_deriv
      (by dsimp; ring)
  have hu0Norm : ‖u0‖ ≤ 1 := norm_grid_le_iff.mpr fun _ ↦ by dsimp only [u0]; norm_num
  have hr0Eq : r0 = Real.exp (-175 / 16) := by
    dsimp only [r0, u0, F]; rw [discreteSplitPotentialEnergy_const]; congr 1; norm_num
  let c1 : ℝ := 5 / 8
  let logR1 : ℝ := -225 / 8
  let ρ1 : ℝ := Real.exp (6775 / 4096)
  let c2 : ℝ := (1 / 3) * (5 / 8 + ρ1 * (835 / 512))
  let logR2 : ℝ := logR1 - ρ1 * 100 * (835 / 512) * (c2 - c1)
  have hStep1 : IsESAV1Step 10 1 2 1 3 F f u0 r0 (fun _ ↦ c1) (Real.exp logR1) := by
    rw [hr0Eq]
    refine isESAV1Step_const (cCurr := 1 / 2) (cNext := c1) (logRCurr := -175 / 16)
      (logRNext := logR1) one_ne_zero ?_ ?_
    · dsimp only [c1, F, f]
      rw [show (-175 / 16 : ℝ) - 10 ^ 2 * (1 / 4 * ((1 / 2) ^ 2 - 1) ^ 2 - 2 / 2 * (1 / 2) ^ 2) = 0
        by norm_num, Real.exp_zero]; norm_num
    · dsimp only [c1, logR1, F, f]
      rw [show (-175 / 16 : ℝ) - 10 ^ 2 * (1 / 4 * ((1 / 2) ^ 2 - 1) ^ 2 - 2 / 2 * (1 / 2) ^ 2) = 0
        by norm_num, Real.exp_zero]; norm_num
  have hStep2 : IsESAV1Step 10 1 2 1 3 F f (fun _ ↦ c1) (Real.exp logR1)
      (fun _ ↦ c2) (Real.exp logR2) := by
    refine isESAV1Step_const (cCurr := c1) (cNext := c2) (logRCurr := logR1)
      (logRNext := logR2) one_ne_zero ?_ ?_
    · dsimp only [c1, c2, logR1, ρ1, F, f]
      rw [show (-225 / 8 : ℝ) - 10 ^ 2 * (1 / 4 * ((5 / 8) ^ 2 - 1) ^ 2 - 2 / 2 * (5 / 8) ^ 2) =
        6775 / 4096 by norm_num]; ring
    · dsimp only [c1, c2, logR1, logR2, ρ1, F, f]
      rw [show (-225 / 8 : ℝ) - 10 ^ 2 * (1 / 4 * ((5 / 8) ^ 2 - 1) ^ 2 - 2 / 2 * (5 / 8) ^ 2) =
        6775 / 4096 by norm_num]; ring
  have hu2Gt : 1 < ‖(fun _ : ZMod 3 × ZMod 3 ↦ c2)‖ := by
    have hExpLb : (10871 / 4096 : ℝ) ≤ ρ1 := by
      have h := Real.add_one_le_exp (6775 / 4096); dsimp only [ρ1]; linarith
    have hc2Gt : 1 < c2 := by dsimp only [c2]; linarith
    have h0 : 1 < |(fun _ : ZMod 3 × ZMod 3 ↦ c2) 0| := by
      simpa only [abs_of_pos (zero_lt_one.trans hc2Gt)] using hc2Gt
    exact h0.trans_le (abs_apply_le_norm (fun _ : ZMod 3 × ZMod 3 ↦ c2) 0)
  refine ⟨hmbp, hκ, hFf, hu0Norm,
    ⟨⟨fun _ ↦ c1, fun _ ↦ c2, Real.exp logR1, Real.exp logR2, hStep1, hStep2, hu2Gt⟩, ?_⟩⟩
  intro u1 u2 r1 r2 hs1 hs2
  obtain ⟨_, _, hUniq1⟩ := existsUnique_esav1Step (L := 10) (ε := 1) (κ := 2) (τ := 1) (M := 3)
    F f u0 r0 (by norm_num) (by norm_num) zero_lt_one (Real.exp_pos _)
  have heq1 : (u1, r1) = (fun _ ↦ c1, Real.exp logR1) :=
    (hUniq1 (u1, r1) hs1).trans (hUniq1 _ hStep1).symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ |>.mp heq1
  obtain ⟨_, _, hUniq2⟩ := existsUnique_esav1Step (L := 10) (ε := 1) (κ := 2) (τ := 1) (M := 3)
    F f (fun _ ↦ c1) (Real.exp logR1) (by norm_num) (by norm_num) zero_lt_one (Real.exp_pos _)
  have heq2 : (u2, r2) = (fun _ ↦ c2, Real.exp logR2) :=
    (hUniq2 (u2, r2) hs2).trans (hUniq2 _ hStep2).symm
  obtain ⟨rfl, _⟩ := Prod.mk.injEq _ _ _ _ |>.mp heq2
  exact hu2Gt

end WitnessesAndCounterexamples

end Papers.arxiv_2203_06829
