module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Zhang, Giuseppe Mussardo, "Hidden
   Bethe states in a partially integrable model", arXiv:2205.03425 (v3),
   https://arxiv.org/abs/2205.03425v3, DOI: https://doi.org/10.1103/PhysRevB.106.134420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03425.Model
public import Papers.arxiv_2205_03425.GroundState
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Nested Bethe Ansatz and Coupled Lieb–Wu Equations in the Isotropic Limit

Formalization of the multi-species coordinate-sector periodic boundary condition, representation-
parametrized isotropic scattering operators $S_{ij}$ and Yang's sign-twisted conjugate scattering
operators $S'_{ij}$, cyclic monodromy operators, nested Bethe wave functions, general $m$-stage
coupled rational Lieb–Wu equations, the $[l^s]$ logarithmic Lieb–Wu system, and exact one-magnon
algebraic Bethe Ansatz diagonalization on $\mathrm{Fin}\, 3 \to \mathbb{C}$ under standard Lean
axioms.

## Main declarations

- **Multi-species periodic boundary condition**: `cyclicShiftPerm`, `cyclicShiftPerm_pow_eq_one`,
  `nbaLeftReg`, `nbaLeftReg_pbc_iff`, `sectorBetheWaveFun`, `sectorBetheWaveFun_periodic_shift`,
  `sectorBetheWaveFun_pbc_iff`.
- **Representation-parametrized $S$-operators and monodromy**: `isoRepSOpSpectral`, `isoRepSOp`,
  `isoRepSOp_mul_swap_eq_one`, `isoRepSOpSpectral_braid_swap`, `isoRepSOp_conj_perm`,
  `isoRepSOp_braid_swap`, `isoRepSOp_yang_baxter`, `conjRep`, `conjRep_swap`, `conjRepSOp`,
  `conjRepSOp_conjRep_eq_isoRepSOp`, `conjRepSOp_mul_swap_eq_one`, `conjRepSOp_yang_baxter`,
  `isoRepSOp_eq_smul_conjRepSOp_swap`, `cyclicPeerIndices`, `monodromyPaper`,
  `monodromyTransfer`, `monodromyPaper_mul_monodromyTransfer`,
  `monodromyTransfer_mul_monodromyPaper`, `isoMonodromyForward`,
  `isoMonodromyForward_eq_smul_monodromyPaper`.
- **Nested Bethe wave function and Lieb–Wu equations**: `nestedPropAmp`, `nestedBetheAmp`,
  `IsLiebWuSolution`, `rectStageRank`, `rectStageRank_eq_sum_rowLen`, `liebWuTheta`,
  `ofReal_sub_half_I_ne_zero`, `exp_I_mul_liebWuTheta`, `exp_I_mul_liebWuTheta_half`,
  `liebWuMomentum`, `liebWuMomentum_eq_exp_I_mul_liebWuTheta`, `liebWuMomentum_ne_zero`,
  `liebWuMomentum_ne_one`, `rapidity_liebWuMomentum`, `IsHalfInt`, `IsRectLogLiebWuSolution`,
  `isLiebWuSolution_of_isRectLogLiebWuSolution`, `exists_rectLogLiebWuSolution_one_two`,
  `exists_rectLogLiebWuSolution_three_one`, `exists_liebWuSolution_rect_three_one`.
- **Exact one-magnon algebraic Bethe Ansatz on $\mathrm{Fin}\, 3 \to \mathbb{C}$**: `permRep3`,
  `sub_half_I_ne_zero_of_liebWu`, `monodromyTransfer_permRep3_nestedPropAmp`,
  `monodromyPaper_permRep3_nestedPropAmp`, `isoMonodromyForward_permRep3_nestedPropAmp`,
  `concreteOneMagnonLam`, `concreteOneMagnonRoot`, `concreteOneMagnon_eigenvector`.

## Source correspondence

- Source: `AFMXXZPRB2nd.tex` (`arXiv:2205.03425v3`).
- Section IV (eqs. (27)–(33), lines 422–429) and Appendix D (`\label{App:nestedBA}`, lines 681–713):
  - Multi-species coordinate-sector periodic boundary condition (lines 684–690):
    `cyclicShiftPerm`, `nbaLeftReg`, `nbaLeftReg_pbc_iff`, `sectorBetheWaveFun`,
    `sectorBetheWaveFun_pbc_iff`.
  - Isotropic $S$-matrix braiding, Yang–Baxter equation, conjugate representation $\tilde{R}$, and
    cyclic monodromy `\eqref{eq:eigpbc}` (lines 690–694): `isoRepSOp`,
    `isoRepSOpSpectral_braid_swap`, `isoRepSOp_braid_swap`, `isoRepSOp_yang_baxter`, `conjRep`,
    `conjRep_swap`, `conjRepSOp`, `conjRepSOp_conjRep_eq_isoRepSOp`, `monodromyPaper`,
    `monodromyTransfer`, `monodromyPaper_mul_monodromyTransfer`.
  - Isotropic rapidity–momentum map and nested Bethe wave function / $m$-stage coupled rational
    Lieb–Wu equations (eq. (33), lines 695–705): `liebWuMomentum`, `rapidity_liebWuMomentum`,
    `nestedPropAmp`, `nestedBetheAmp`, `IsLiebWuSolution`, `permRep3`,
    `monodromyTransfer_permRep3_nestedPropAmp`, `monodromyPaper_permRep3_nestedPropAmp`,
    `isoMonodromyForward_permRep3_nestedPropAmp`, `concreteOneMagnon_eigenvector`.
  - Rectangular $[l^s]$ logarithmic Lieb–Wu system (lines 706–712): `rectStageRank`,
    `rectStageRank_eq_sum_rowLen`, `liebWuTheta`, `exp_I_mul_liebWuTheta`,
    `exp_I_mul_liebWuTheta_half`, `liebWuMomentum_eq_exp_I_mul_liebWuTheta`,
    `IsRectLogLiebWuSolution`, `isLiebWuSolution_of_isRectLogLiebWuSolution`,
    `exists_rectLogLiebWuSolution_one_two`, `exists_rectLogLiebWuSolution_three_one`,
    `exists_liebWuSolution_rect_three_one`.

## Formalization notes

In Appendix D, $S'_{(j+1)j} \cdots S'_{(j-1)j}$ (`monodromyPaper`) is the inverse of
$S'_{j(j-1)} \cdots S'_{j(j+1)}$ (`monodromyTransfer`), while the scalar prefactor
$-\prod_k (\lambda_j - \lambda_k - i)/(\lambda_j - \lambda_k + i)$ in the level-0 Lieb–Wu equation
arises from `isoMonodromyForward` via `isoRepSOp_eq_smul_conjRepSOp_swap`. The isotropic
momentum `liebWuMomentum` uses $\mu(x) = \frac{x + i/2}{x - i/2} = \exp(i\theta(x))$ inverting
$\lambda = \frac{i}{2}\frac{\mu + 1}{\mu - 1}$ in Section IV (distinct from the $\Delta = 1$
scarred-basis parameterization $-\frac{\lambda + i/2}{\lambda - i/2}$ in Appendix A), so
`isLiebWuSolution_of_isRectLogLiebWuSolution` holds for all $s, l \in \mathbb{N}$ (both even and
odd chain lengths $L = sl$, witnessed by `exists_rectLogLiebWuSolution_three_one` and
`exists_liebWuSolution_rect_three_one`). In the $[l^s]$ logarithmic system (lines 707–712), the
auxiliary root counts $(s-1)l, \dots, l$ span $s - 1$ stages rather than $s$. See
`## Formalization Notes` in `Papers/arxiv_2205_03425/README.md`.
-/

public section

namespace Papers.arxiv_2205_03425

/-! ### 1. Multi-species periodic boundary condition on $\mathfrak{S}_n$ sectors -/

/-- Cyclic shift permutation $\tilde{\tau} : i \mapsto i + 1$ on $\mathrm{Fin}\, n$. -/
def cyclicShiftPerm (n : ℕ) [NeZero n] : Equiv.Perm (Fin n) :=
  Equiv.addRight (1 : Fin n)

@[simp]
theorem cyclicShiftPerm_apply {n : ℕ} [NeZero n] (x : Fin n) :
    cyclicShiftPerm n x = x + 1 := by rfl

private lemma cyclicShiftPerm_pow_apply {n : ℕ} [NeZero n] (k : ℕ) (x : Fin n) :
    ((cyclicShiftPerm n ^ k : Equiv.Perm (Fin n)) x) = x + Fin.ofNat n k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, cyclicShiftPerm_apply, add_assoc]
    congr 1; ext; simp [Fin.val_add]

/-- The $n$-fold power of `cyclicShiftPerm n` on $\mathrm{Fin}\, n$ is the identity. -/
@[simp]
theorem cyclicShiftPerm_pow_eq_one (n : ℕ) [NeZero n] : cyclicShiftPerm n ^ n = 1 :=
  Equiv.ext fun x ↦ by
    rw [cyclicShiftPerm_pow_apply, Equiv.Perm.one_apply,
      show Fin.ofNat n n = 0 from Fin.ext (by simp), add_zero]

/-- Left regular representation $\pi$ of $\mathfrak{S}_n$ on column vectors
$\xi : \mathrm{Equiv.Perm}\,(\mathrm{Fin}\, n) \to \mathbb{C}$, acting by
$(\pi(\tau)\xi)(Q) = \xi(\tau^{-1} Q)$. -/
def nbaLeftReg (n : ℕ) :
    Equiv.Perm (Fin n) →* ((Equiv.Perm (Fin n) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin n) → ℂ)) where
  toFun τ := { toFun := fun ξ Q ↦ ξ (τ⁻¹ * Q), map_add' := fun _ _ ↦ rfl,
               map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext ξ Q; simp
  map_mul' σ τ := by ext ξ Q; simp [mul_assoc]

@[simp]
theorem nbaLeftReg_apply {n : ℕ} (τ : Equiv.Perm (Fin n)) (ξ : Equiv.Perm (Fin n) → ℂ)
    (Q : Equiv.Perm (Fin n)) : nbaLeftReg n τ ξ Q = ξ (τ⁻¹ * Q) := by rfl

/-- Equivalence between $A_{Q, P} = A_{\tau Q, \tau P} \mu_{P(0)}^L$ and the left-regular relation
$\pi(\tau)\xi_P = \mu_{P(0)}^L \xi_{\tau P}$. -/
theorem nbaLeftReg_pbc_iff {n : ℕ} [NeZero n] (L : ℕ)
    (A : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℂ) (τ : Equiv.Perm (Fin n))
    (μ : Fin n → ℂ) (P : Equiv.Perm (Fin n)) :
    (∀ Q, A Q P = A (τ * Q) (τ * P) * (μ (P 0)) ^ L) ↔
      nbaLeftReg n τ (fun Q ↦ A Q P) = ((μ (P 0)) ^ L) • (fun Q ↦ A Q (τ * P)) :=
  ⟨fun h ↦ funext fun Q ↦ by simpa [nbaLeftReg_apply, mul_comm] using h (τ⁻¹ * Q),
   fun h Q ↦ by simpa [nbaLeftReg_apply, mul_comm] using congr_fun h (τ * Q)⟩

/-- Coordinate-sector Bethe wave function
$\psi_Q(q) = \sum_{P \in \mathfrak{S}_n} A_{Q, P} \prod_{a=0}^{n-1} \mu_{P(a)}^{q(Q(a))}$. -/
noncomputable def sectorBetheWaveFun {n : ℕ}
    (A : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℂ) (μ : Fin n → ℂ)
    (Q : Equiv.Perm (Fin n)) (q : Fin n → ℕ) : ℂ :=
  ∑ P : Equiv.Perm (Fin n), A Q P * ∏ a : Fin n, (μ (P a)) ^ (q (Q a))

private lemma expMonomial_update_succ {n : ℕ} (v : Fin n → ℂ) (r : Fin n → ℕ) (i : Fin n) :
    (∏ a : Fin n, (v a) ^ (Function.update r i (r i + 1) a)) =
      v i * ∏ a : Fin n, (v a) ^ (r a) := by
  rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i,
    Function.update_self, pow_succ', mul_assoc]
  congr 1; congr 1
  exact Finset.prod_congr rfl fun a ha ↦ by
    rw [Function.update_of_ne (by simpa using ha)]

private lemma eq_zero_of_sum_expMonomial_eq_zero {ι : Type*} {n : ℕ} (s : Finset ι) {p₀ : ι}
    (v : ι → Fin n → ℂ) (hv : ∀ p ∈ s, v p ≠ v p₀) {c₀ : ℂ} (c : ι → ℂ)
    (hsum : ∀ r : Fin n → ℕ,
      c₀ * (∏ a : Fin n, (v p₀ a) ^ (r a)) + ∑ p ∈ s, c p * (∏ a : Fin n, (v p a) ^ (r a)) = 0) :
    c₀ = 0 := by
  induction s using Finset.cons_induction generalizing c₀ c with
  | empty => simpa using hsum 0
  | cons q t hqt ih =>
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hv q (Finset.mem_cons_self q t))
    have hstep : ∀ r : Fin n → ℕ,
        ((v p₀ i - v q i) * c₀) * (∏ a : Fin n, (v p₀ a) ^ (r a)) +
          ∑ p ∈ t, ((v p i - v q i) * c p) * (∏ a : Fin n, (v p a) ^ (r a)) = 0 := by
      intro r
      have h₁ := hsum (Function.update r i (r i + 1))
      have h₂ := hsum r
      simp only [Finset.sum_cons, expMonomial_update_succ] at h₁ h₂
      have hsub : (∑ p ∈ t, c p * (v p i * ∏ a : Fin n, (v p a) ^ (r a))) -
          v q i * (∑ p ∈ t, c p * ∏ a : Fin n, (v p a) ^ (r a)) =
          ∑ p ∈ t, ((v p i - v q i) * c p) * ∏ a : Fin n, (v p a) ^ (r a) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      linear_combination h₁ - v q i * h₂ - hsub
    exact (mul_eq_zero.mp (ih (fun p hp ↦ hv p (Finset.mem_cons_of_mem hp))
      (fun p ↦ (v p i - v q i) * c p) hstep)).resolve_left (sub_ne_zero.mpr hi.symm)

/-- Shifting particle $Q(0)$ across a periodic ring of length $L$ multiplies each $P\tau$ mode in
$\psi_{Q\tau}$ by $\mu_{P(0)}^L$. -/
theorem sectorBetheWaveFun_periodic_shift {n : ℕ} [NeZero n] (L : ℕ)
    (A : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℂ) (μ : Fin n → ℂ)
    (Q τ : Equiv.Perm (Fin n)) (q : Fin n → ℕ) :
    sectorBetheWaveFun A μ (Q * τ) (Function.update q (Q 0) (q (Q 0) + L)) =
      ∑ P : Equiv.Perm (Fin n),
        (A (Q * τ) (P * τ) * (μ (P 0)) ^ L) * ∏ a : Fin n, (μ (P a)) ^ (q (Q a)) := by
  rw [sectorBetheWaveFun, ← Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hreidx : (∏ b : Fin n, (μ ((P * τ) b)) ^
      (Function.update q (Q 0) (q (Q 0) + L) ((Q * τ) b))) =
      ∏ a : Fin n, (μ (P a)) ^ (Function.update q (Q 0) (q (Q 0) + L) (Q a)) :=
    Equiv.prod_comp τ fun a ↦ (μ (P a)) ^ (Function.update q (Q 0) (q (Q 0) + L) (Q a))
  rw [Equiv.coe_mulRight, hreidx, Fintype.prod_eq_mul_prod_compl (0 : Fin n),
    Fintype.prod_eq_mul_prod_compl (0 : Fin n), Function.update_self, pow_add]
  have htail : (∏ a ∈ ({0} : Finset (Fin n))ᶜ,
      (μ (P a)) ^ (Function.update q (Q 0) (q (Q 0) + L) (Q a))) =
      ∏ a ∈ ({0} : Finset (Fin n))ᶜ, (μ (P a)) ^ (q (Q a)) :=
    Finset.prod_congr rfl fun a ha ↦ by
      rw [Function.update_of_ne (Q.injective.ne (by simpa using ha))]
  rw [htail]; ring

/-- For injective $\mu$, the coordinate-space periodic boundary condition
$\psi_Q(q) = \psi_{Q\tau}(q + L e_{Q(0)})$ holds for all $q$ if and only if
$A_{Q, P} = A_{Q\tau, P\tau} \mu_{P(0)}^L$ for all $P \in \mathfrak{S}_n$. -/
theorem sectorBetheWaveFun_pbc_iff {n : ℕ} [NeZero n] (L : ℕ)
    (A : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℂ) {μ : Fin n → ℂ}
    (hμ : Function.Injective μ) (Q τ : Equiv.Perm (Fin n)) :
    (∀ q : Fin n → ℕ, sectorBetheWaveFun A μ Q q =
        sectorBetheWaveFun A μ (Q * τ) (Function.update q (Q 0) (q (Q 0) + L))) ↔
      ∀ P : Equiv.Perm (Fin n), A Q P = A (Q * τ) (P * τ) * (μ (P 0)) ^ L := by
  refine ⟨fun hpbc P₀ ↦ ?_, fun hA q ↦ ?_⟩
  · let c : Equiv.Perm (Fin n) → ℂ := fun P ↦ A Q P - A (Q * τ) (P * τ) * (μ (P 0)) ^ L
    have hsplit : ∀ r : Fin n → ℕ,
        c P₀ * (∏ a : Fin n, (μ (P₀ a)) ^ (r a)) +
          ∑ P ∈ Finset.univ.erase P₀, c P * (∏ a : Fin n, (μ (P a)) ^ (r a)) = 0 := by
      intro r
      rw [Finset.add_sum_erase Finset.univ
        (fun P ↦ c P * ∏ a : Fin n, (μ (P a)) ^ (r a)) (Finset.mem_univ P₀)]
      have hq := sub_eq_zero.mpr (hpbc (r ∘ Q.symm))
      rw [sectorBetheWaveFun_periodic_shift, sectorBetheWaveFun, ← Finset.sum_sub_distrib] at hq
      simpa [c, sub_mul] using hq
    have hv : ∀ P ∈ Finset.univ.erase P₀, (fun a ↦ μ (P a)) ≠ (fun a ↦ μ (P₀ a)) :=
      fun P hP heq ↦ Finset.ne_of_mem_erase hP (Equiv.ext fun a ↦ hμ (congr_fun heq a))
    exact sub_eq_zero.mp (eq_zero_of_sum_expMonomial_eq_zero (Finset.univ.erase P₀)
      (fun P a ↦ μ (P a)) hv c hsplit)
  · rw [sectorBetheWaveFun_periodic_shift, sectorBetheWaveFun]
    exact Finset.sum_congr rfl fun P _ ↦ by rw [hA P]

/-! ### 2. Representation-parametrized isotropic $S$-matrices, braiding, YBE & monodromy -/

/-- Spectral-parameter isotropic $S$-operator
$S_{ij}(u) = \frac{u}{u + i}\,\mathrm{id} + \frac{-i}{u + i}\,\rho(\tau_{ij})$. -/
noncomputable def isoRepSOpSpectral {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) (u : ℂ) (i j : Fin n) : V →ₗ[ℂ] V :=
  (u / (u + Complex.I)) • (1 : V →ₗ[ℂ] V) + (-Complex.I / (u + Complex.I)) • ρ (Equiv.swap i j)

/-- Transmission-diagonal isotropic $S$-operator
$S_{ij} = \frac{\lambda_i - \lambda_j}{\lambda_i - \lambda_j + i}\,\mathrm{id} +
\frac{-i}{\lambda_i - \lambda_j + i}\,\rho(\tau_{ij})$. -/
noncomputable def isoRepSOp {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) (lam : Fin n → ℂ) (i j : Fin n) : V →ₗ[ℂ] V :=
  ((lam i - lam j) / (lam i - lam j + Complex.I)) • (1 : V →ₗ[ℂ] V) +
    (-Complex.I / (lam i - lam j + Complex.I)) • ρ (Equiv.swap i j)

/-- Unfolded formula for `isoRepSOp`. -/
theorem isoRepSOp_def {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) (lam : Fin n → ℂ) (i j : Fin n) :
    isoRepSOp ρ lam i j = ((lam i - lam j) / (lam i - lam j + Complex.I)) • (1 : V →ₗ[ℂ] V) +
      (-Complex.I / (lam i - lam j + Complex.I)) • ρ (Equiv.swap i j) := by rfl

private lemma rep_swap_sq_eq_one {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) (i j : Fin n) :
    ρ (Equiv.swap i j) * ρ (Equiv.swap i j) = 1 := by
  rw [← map_mul, Equiv.swap_mul_self, map_one]

/-- Unitarity $S_{ij} S_{ji} = 1$ of `isoRepSOp` whenever both denominators are nonzero. -/
theorem isoRepSOp_mul_swap_eq_one {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) (lam : Fin n → ℂ) (i j : Fin n)
    (hden : (lam i - lam j + Complex.I) * (lam j - lam i + Complex.I) ≠ 0) :
    isoRepSOp ρ lam i j * isoRepSOp ρ lam j i = 1 := by
  have h₁ : lam i - lam j + Complex.I ≠ 0 := left_ne_zero_of_mul hden
  have h₂ : lam j - lam i + Complex.I ≠ 0 := right_ne_zero_of_mul hden
  rw [isoRepSOp_def, isoRepSOp_def, Equiv.swap_comm j i]
  set P : V →ₗ[ℂ] V := ρ (Equiv.swap i j)
  have hP : P * P = 1 := rep_swap_sq_eq_one ρ i j
  set a₁ : ℂ := (lam i - lam j) / (lam i - lam j + Complex.I)
  set b₁ : ℂ := -Complex.I / (lam i - lam j + Complex.I)
  set a₂ : ℂ := (lam j - lam i) / (lam j - lam i + Complex.I)
  set b₂ : ℂ := -Complex.I / (lam j - lam i + Complex.I)
  have hprod : (a₁ • (1 : V →ₗ[ℂ] V) + b₁ • P) * (a₂ • (1 : V →ₗ[ℂ] V) + b₂ • P) =
      (a₁ * a₂ + b₁ * b₂) • (1 : V →ₗ[ℂ] V) + (a₁ * b₂ + b₁ * a₂) • P := by
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hP]
    module
  have hc₁ : a₁ * a₂ + b₁ * b₂ = 1 := by
    dsimp [a₁, b₁, a₂, b₂]
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_eq_one_iff_eq (mul_ne_zero h₁ h₂)]
    ring
  have hc₂ : a₁ * b₂ + b₁ * a₂ = 0 := by
    dsimp [a₁, b₁, a₂, b₂]
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_eq_zero_iff]
    left; ring
  rw [hprod, hc₁, hc₂, one_smul, zero_smul, add_zero]

private lemma perm_conj_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    Equiv.swap (σ i) (σ j) * σ = σ * Equiv.swap i j :=
  Equiv.ext fun x ↦ by
    rcases eq_or_ne x i with rfl | hxi
    · simp
    · rcases eq_or_ne x j with rfl | hxj
      · simp
      · simp [Equiv.swap_apply_of_ne_of_ne hxi hxj,
          Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hxi) (σ.injective.ne hxj)]

/-- Braiding relation $S_{kj}(u)\,\rho(\tau_{ik}) = \rho(\tau_{ik})\,S_{ij}(u)$ at fixed spectral
parameter $u$ for $j \ne i, k$. -/
theorem isoRepSOpSpectral_braid_swap {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) (u : ℂ) {i j k : Fin n}
    (hji : j ≠ i) (hjk : j ≠ k) :
    isoRepSOpSpectral ρ u k j * ρ (Equiv.swap i k) =
      ρ (Equiv.swap i k) * isoRepSOpSpectral ρ u i j := by
  have hswap : Equiv.swap k j * Equiv.swap i k = Equiv.swap i k * Equiv.swap i j := by
    simpa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hji hjk] using
      perm_conj_swap (Equiv.swap i k) i j
  simp only [isoRepSOpSpectral, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    ← map_mul, hswap]

/-- Equivariance $S_{\sigma(i),\sigma(j)}(\lambda)\,\rho(\sigma) =
\rho(\sigma)\,S_{ij}(\lambda \circ \sigma)$ under any permutation $\sigma \in \mathfrak{S}_n$. -/
theorem isoRepSOp_conj_perm {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) (lam : Fin n → ℂ)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    isoRepSOp ρ lam (σ i) (σ j) * ρ σ = ρ σ * isoRepSOp ρ (lam ∘ σ) i j := by
  simp only [isoRepSOp_def, Function.comp_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, ← map_mul, perm_conj_swap]

/-- Rapidity-braiding relation $S_{kj}(\lambda)\,\rho(\tau_{ik}) =
\rho(\tau_{ik})\,S_{ij}(\lambda \circ \tau_{ik})$ for $j \ne i, k$. -/
theorem isoRepSOp_braid_swap {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) (lam : Fin n → ℂ) {i j k : Fin n}
    (hji : j ≠ i) (hjk : j ≠ k) :
    isoRepSOp ρ lam k j * ρ (Equiv.swap i k) =
      ρ (Equiv.swap i k) * isoRepSOp ρ (lam ∘ Equiv.swap i k) i j := by
  simpa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hji hjk] using
    isoRepSOp_conj_perm ρ lam (Equiv.swap i k) i j

private lemma swap_three_identities {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Equiv.swap j k * Equiv.swap i k = Equiv.swap i j * Equiv.swap j k ∧
      Equiv.swap i k * Equiv.swap i j = Equiv.swap i j * Equiv.swap j k ∧
      Equiv.swap i j * Equiv.swap i k = Equiv.swap j k * Equiv.swap i j ∧
      Equiv.swap i k * Equiv.swap j k = Equiv.swap j k * Equiv.swap i j ∧
      Equiv.swap i j * Equiv.swap j k * Equiv.swap i j =
        Equiv.swap j k * Equiv.swap i j * Equiv.swap j k := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply Equiv.ext; intro x
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all

/-- Yang–Baxter equation $S_{jk} S_{ik} S_{ij} = S_{ij} S_{ik} S_{jk}$ for `isoRepSOp` on any
pairwise distinct triple $(i, j, k)$ in $\mathrm{Fin}\, n$. -/
theorem isoRepSOp_yang_baxter {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) (lam : Fin n → ℂ) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    isoRepSOp ρ lam j k * isoRepSOp ρ lam i k * isoRepSOp ρ lam i j =
      isoRepSOp ρ lam i j * isoRepSOp ρ lam i k * isoRepSOp ρ lam j k := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := swap_three_identities hij hjk hik
  set u : ℂ := lam i - lam j
  set v : ℂ := lam j - lam k
  have huv : lam i - lam k = u + v := by dsimp [u, v]; ring
  have hfac : ∀ a b : Fin n, isoRepSOp ρ lam a b =
      (1 / (lam a - lam b + Complex.I)) •
        ((lam a - lam b) • (1 : V →ₗ[ℂ] V) + (-Complex.I) • ρ (Equiv.swap a b)) := fun a b ↦ by
    rw [isoRepSOp_def, smul_add, smul_smul, smul_smul]; congr 2 <;> ring
  rw [hfac i j, hfac j k, hfac i k, huv]
  simp only [smul_mul_assoc, mul_smul_comm, ← mul_smul]
  have hsc : (1 / (lam i - lam j + Complex.I) *
        (1 / (u + v + Complex.I) * (1 / (lam j - lam k + Complex.I)))) =
      (1 / (lam j - lam k + Complex.I) *
        (1 / (u + v + Complex.I) * (1 / (lam i - lam j + Complex.I)))) := by ring
  rw [hsc]; congr 1
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    ← map_mul, h₁, h₂, h₃, h₄, h₅]
  module

/-- Sign-twisted (conjugate) representation
$\tilde{\rho}(\sigma) = \mathrm{sgn}(\sigma)\,\rho(\sigma)$ of $\mathfrak{S}_n$. -/
def conjRep {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V) where
  toFun σ := ((Equiv.Perm.sign σ : ℤ) : ℂ) • ρ σ
  map_one' := by simp
  map_mul' σ τ := by
    rw [map_mul, map_mul, Units.val_mul, Int.cast_mul, mul_smul]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
    rw [mul_comm]

@[simp]
theorem conjRep_apply {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) (σ : Equiv.Perm (Fin n)) :
    conjRep ρ σ = ((Equiv.Perm.sign σ : ℤ) : ℂ) • ρ σ := by rfl

@[simp]
theorem conjRep_conjRep {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) : conjRep (conjRep ρ) = ρ := by
  ext σ v
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [conjRep_apply, h]

/-- On any transposition $\tau_{ij}$ ($i \ne j$),
$\pi_{\tilde{R}}(\tau_{ij}) = -\pi_R(\tau_{ij})$. -/
theorem conjRep_swap {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) {i j : Fin n} (hij : i ≠ j) :
    conjRep ρ (Equiv.swap i j) = -ρ (Equiv.swap i j) := by
  rw [conjRep_apply, Equiv.Perm.sign_swap hij]; simp

/-- Yang's conjugate-representation scattering operator
$S'_{ij} = \frac{1}{\lambda_i - \lambda_j + i}\bigl((\lambda_i - \lambda_j)\,\mathrm{id} +
i\,\tilde{\rho}(\tau_{ij})\bigr)$. -/
noncomputable def conjRepSOp {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ_tilde : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) (lam : Fin n → ℂ) (i j : Fin n) :
    V →ₗ[ℂ] V :=
  (1 / (lam i - lam j + Complex.I)) •
    ((lam i - lam j) • (1 : V →ₗ[ℂ] V) + Complex.I • ρ_tilde (Equiv.swap i j))

/-- Unfolded formula for `conjRepSOp`. -/
theorem conjRepSOp_def {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ_tilde : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) (lam : Fin n → ℂ) (i j : Fin n) :
    conjRepSOp ρ_tilde lam i j = (1 / (lam i - lam j + Complex.I)) •
      ((lam i - lam j) • (1 : V →ₗ[ℂ] V) + Complex.I • ρ_tilde (Equiv.swap i j)) := by rfl

/-- Exact operator equality $S'_{ij}(\mathrm{conjRep}\,\rho) = S_{ij}(\rho)$ for $i \ne j$. -/
theorem conjRepSOp_conjRep_eq_isoRepSOp {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) (lam : Fin n → ℂ) {i j : Fin n} (hij : i ≠ j) :
    conjRepSOp (conjRep ρ) lam i j = isoRepSOp ρ lam i j := by
  rw [conjRepSOp_def, conjRep_swap ρ hij, isoRepSOp_def, smul_neg, ← neg_smul, smul_add,
    smul_smul, smul_smul]
  congr 2 <;> ring

/-- Unitarity $S'_{ij} S'_{ji} = 1$ of `conjRepSOp` whenever both denominators are nonzero. -/
theorem conjRepSOp_mul_swap_eq_one {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ_tilde : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) (lam : Fin n → ℂ) (i j : Fin n)
    (hden : (lam i - lam j + Complex.I) * (lam j - lam i + Complex.I) ≠ 0) :
    conjRepSOp ρ_tilde lam i j * conjRepSOp ρ_tilde lam j i = 1 := by
  rcases eq_or_ne i j with rfl | hij
  · have hswap : Equiv.swap i i = (1 : Equiv.Perm (Fin n)) := Equiv.swap_self i
    rw [conjRepSOp_def, sub_self, zero_add, zero_smul, zero_add, hswap, map_one,
      smul_smul, one_div_mul_cancel Complex.I_ne_zero, one_smul, one_mul]
  · rw [← conjRep_conjRep ρ_tilde, conjRepSOp_conjRep_eq_isoRepSOp _ _ hij,
      conjRepSOp_conjRep_eq_isoRepSOp _ _ hij.symm]
    exact isoRepSOp_mul_swap_eq_one (conjRep ρ_tilde) lam i j hden

/-- Yang–Baxter equation $S'_{jk} S'_{ik} S'_{ij} = S'_{ij} S'_{ik} S'_{jk}$ for `conjRepSOp`. -/
theorem conjRepSOp_yang_baxter {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ_tilde : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) (lam : Fin n → ℂ) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    conjRepSOp ρ_tilde lam j k * conjRepSOp ρ_tilde lam i k * conjRepSOp ρ_tilde lam i j =
      conjRepSOp ρ_tilde lam i j * conjRepSOp ρ_tilde lam i k * conjRepSOp ρ_tilde lam j k := by
  rw [← conjRep_conjRep ρ_tilde, conjRepSOp_conjRep_eq_isoRepSOp _ _ hij,
    conjRepSOp_conjRep_eq_isoRepSOp _ _ hjk, conjRepSOp_conjRep_eq_isoRepSOp _ _ hik]
  exact isoRepSOp_yang_baxter (conjRep ρ_tilde) lam hij hjk hik

/-- Scalar bridge $S_{jk}(\tilde{\rho}) =
\frac{\lambda_j - \lambda_k - i}{\lambda_j - \lambda_k + i} S'_{kj}(\tilde{\rho})$. -/
theorem isoRepSOp_eq_smul_conjRepSOp_swap {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ_tilde : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) (lam : Fin n → ℂ) (j k : Fin n)
    (hden : lam k - lam j + Complex.I ≠ 0) (hden' : lam j - lam k + Complex.I ≠ 0) :
    isoRepSOp ρ_tilde lam j k =
      ((lam j - lam k - Complex.I) / (lam j - lam k + Complex.I)) •
        conjRepSOp ρ_tilde lam k j := by
  rw [isoRepSOp_def, conjRepSOp_def, Equiv.swap_comm k j, smul_smul, smul_add, smul_smul,
    smul_smul]
  congr 2
  · field_simp [hden, hden']; ring
  · field_simp [hden, hden']; ring

/-- Cyclic peer index list $[j+1, \dots, n-1, 0, \dots, j-1]$ of length $n - 1$. -/
def cyclicPeerIndices (n : ℕ) [NeZero n] (j : Fin n) : List (Fin n) :=
  (List.range (n - 1)).map fun d ↦ j + Fin.ofNat n (d + 1)

/-- Length of `cyclicPeerIndices n j` is $n - 1$. -/
@[simp] theorem cyclicPeerIndices_length (n : ℕ) [NeZero n] (j : Fin n) :
    (cyclicPeerIndices n j).length = n - 1 := by simp [cyclicPeerIndices]

/-- Membership in `cyclicPeerIndices n j` characterizes indices $k \ne j$. -/
@[simp] theorem mem_cyclicPeerIndices {n : ℕ} [NeZero n] {j k : Fin n} :
    k ∈ cyclicPeerIndices n j ↔ k ≠ j := by
  simp only [cyclicPeerIndices, List.mem_map, List.mem_range]; refine ⟨?_, fun hne ↦ ?_⟩
  · rintro ⟨d, hd, rfl⟩ h
    have hv : (d + 1) % n = 0 := congrArg Fin.val (add_left_cancel (h.trans (add_zero j).symm))
    rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  · have hpos : 0 < (k - j).1 := Nat.pos_of_ne_zero fun h0 ↦ sub_ne_zero.mpr hne (Fin.ext h0)
    refine ⟨(k - j).1 - 1, by omega, ?_⟩
    rw [show Fin.ofNat n ((k - j).1 - 1 + 1) = k - j from
      Fin.ext (by simp [Fin.ofNat_eq_cast, Nat.sub_add_cancel hpos]), add_sub_cancel]

/-- `cyclicPeerIndices n j` has no duplicate indices. -/
theorem nodup_cyclicPeerIndices (n : ℕ) [NeZero n] (j : Fin n) :
    (cyclicPeerIndices n j).Nodup := by
  rw [cyclicPeerIndices, List.nodup_map_iff_inj_on List.nodup_range]
  intro d₁ hd₁ d₂ hd₂ h; simp only [List.mem_range] at hd₁ hd₂
  have hv : (d₁ + 1) % n = (d₂ + 1) % n := congrArg Fin.val (add_left_cancel h)
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- The `Finset` of `cyclicPeerIndices n j` is `Finset.univ.erase j`. -/
@[simp] theorem toFinset_cyclicPeerIndices (n : ℕ) [NeZero n] (j : Fin n) :
    (cyclicPeerIndices n j).toFinset = Finset.univ.erase j := by
  ext k; simp [List.mem_toFinset, mem_cyclicPeerIndices]

/-- Cyclic conjugate-representation monodromy $S'_{(j+1)j} \cdots S'_{(j-1)j}$. -/
noncomputable def monodromyPaper {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ_tilde : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) (lam : Fin n → ℂ) (j : Fin n) : V →ₗ[ℂ] V :=
  ((cyclicPeerIndices n j).map fun k ↦ conjRepSOp ρ_tilde lam k j).prod

/-- Transfer monodromy product $S'_{j(j-1)} \cdots S'_{j(j+1)}$. -/
noncomputable def monodromyTransfer {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ_tilde : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) (lam : Fin n → ℂ) (j : Fin n) : V →ₗ[ℂ] V :=
  ((cyclicPeerIndices n j).reverse.map fun k ↦ conjRepSOp ρ_tilde lam j k).prod

private lemma list_map_prod_mul_reverse_eq_one {α M : Type*} [Monoid M] (l : List α)
    (f g : α → M) (hfg : ∀ a ∈ l, f a * g a = 1) :
    (l.map f).prod * (l.reverse.map g).prod = 1 := by
  induction l with | nil => simp | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.map_nil,
      List.prod_append, List.prod_nil, mul_one]
    rw [mul_assoc, ← mul_assoc (l.map f).prod,
      ih fun x hx ↦ hfg x (List.mem_cons_of_mem a hx), one_mul, hfg a List.mem_cons_self]

/-- Right-inverse identity `monodromyPaper * monodromyTransfer = 1`. -/
theorem monodromyPaper_mul_monodromyTransfer {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V]
    [Module ℂ V] (ρ_tilde : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) (lam : Fin n → ℂ) (j : Fin n)
    (hden : ∀ k ≠ j, (lam j - lam k + Complex.I) * (lam k - lam j + Complex.I) ≠ 0) :
    monodromyPaper ρ_tilde lam j * monodromyTransfer ρ_tilde lam j = 1 :=
  list_map_prod_mul_reverse_eq_one _ _ _ fun k hk ↦ conjRepSOp_mul_swap_eq_one _ _ k j
    (by rw [mul_comm]; exact hden k (mem_cyclicPeerIndices.mp hk))

/-- Left-inverse identity `monodromyTransfer * monodromyPaper = 1`. -/
theorem monodromyTransfer_mul_monodromyPaper {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V]
    [Module ℂ V] (ρ_tilde : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) (lam : Fin n → ℂ) (j : Fin n)
    (hden : ∀ k ≠ j, (lam j - lam k + Complex.I) * (lam k - lam j + Complex.I) ≠ 0) :
    monodromyTransfer ρ_tilde lam j * monodromyPaper ρ_tilde lam j = 1 := by
  rw [monodromyTransfer, monodromyPaper]
  simpa using list_map_prod_mul_reverse_eq_one (cyclicPeerIndices n j).reverse _ _ fun k hk ↦
    conjRepSOp_mul_swap_eq_one _ _ j k (hden k (mem_cyclicPeerIndices.mp (List.mem_reverse.mp hk)))

/-- Forward isotropic monodromy operator $S_{j(j+1)} \cdots S_{j(j-1)}$ from `isoRepSOp`. -/
noncomputable def isoMonodromyForward {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ_tilde : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) (lam : Fin n → ℂ) (j : Fin n) : V →ₗ[ℂ] V :=
  ((cyclicPeerIndices n j).map fun k ↦ isoRepSOp ρ_tilde lam j k).prod

private lemma list_map_smul_prod {α V : Type*} [AddCommGroup V] [Module ℂ V] (l : List α)
    (c : α → ℂ) (g : α → (V →ₗ[ℂ] V)) :
    (l.map fun a ↦ c a • g a).prod = (l.map c).prod • (l.map g).prod := by
  induction l with | nil => simp | cons a l ih => simp [ih, smul_smul, mul_comm]

/-- Scalar-factor bridge relating `isoMonodromyForward` to `monodromyPaper`. -/
theorem isoMonodromyForward_eq_smul_monodromyPaper {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V]
    [Module ℂ V] (ρ_tilde : Equiv.Perm (Fin n) →* (V →ₗ[ℂ] V)) (lam : Fin n → ℂ) (j : Fin n)
    (hden : ∀ k ≠ j, lam k - lam j + Complex.I ≠ 0)
    (hden' : ∀ k ≠ j, lam j - lam k + Complex.I ≠ 0) :
    isoMonodromyForward ρ_tilde lam j = (∏ k ∈ Finset.univ.erase j,
      (lam j - lam k - Complex.I) / (lam j - lam k + Complex.I)) •
        monodromyPaper ρ_tilde lam j := by
  let c : Fin n → ℂ := fun k ↦ (lam j - lam k - Complex.I) / (lam j - lam k + Complex.I)
  have hmap : ((cyclicPeerIndices n j).map fun k ↦ isoRepSOp ρ_tilde lam j k) =
      ((cyclicPeerIndices n j).map fun k ↦ c k • conjRepSOp ρ_tilde lam k j) :=
    List.map_congr_left fun k hk ↦ isoRepSOp_eq_smul_conjRepSOp_swap ρ_tilde lam j k
      (hden k (mem_cyclicPeerIndices.mp hk)) (hden' k (mem_cyclicPeerIndices.mp hk))
  rw [isoMonodromyForward, hmap, list_map_smul_prod, ← monodromyPaper]
  congr 1; rw [← List.prod_toFinset c (nodup_cyclicPeerIndices n j), toFinset_cyclicPeerIndices]

/-! ### 3. Nested Bethe wave function and coupled Lieb–Wu equations -/

/-- Nested Bethe propagator $F(\Lambda, y) = \prod_{j=0}^{y-1}
\frac{\lambda_j - \Lambda + i/2}{\lambda_{j+1} - \Lambda - i/2}$. -/
noncomputable def nestedPropAmp (n : ℕ) (lam : Fin n → ℂ) (Lam : ℂ) (y : Fin n) : ℂ :=
  ∏ j : Fin y.1,
    (lam ⟨j.1, by omega⟩ - Lam + Complex.I / 2) / (lam ⟨j.1 + 1, by omega⟩ - Lam - Complex.I / 2)

/-- Base value $F(\Lambda, 0) = 1$ of the nested Bethe propagator amplitude. -/
@[simp] theorem nestedPropAmp_zero {n : ℕ} [NeZero n] (lam : Fin n → ℂ) (Lam : ℂ) :
    nestedPropAmp n lam Lam 0 = 1 := by
  rw [nestedPropAmp]; exact Finset.prod_eq_one fun j _ ↦ False.elim (by have := j.2; simp at this)

/-- Step recurrence for `nestedPropAmp` on $\mathrm{Fin}\, n$. -/
theorem nestedPropAmp_succ {n : ℕ} (lam : Fin n → ℂ) (Lam : ℂ) {k : ℕ} (hk : k + 1 < n) :
    nestedPropAmp n lam Lam ⟨k + 1, hk⟩ = nestedPropAmp n lam Lam ⟨k, by omega⟩ *
      ((lam ⟨k, by omega⟩ - Lam + Complex.I / 2) / (lam ⟨k + 1, hk⟩ - Lam - Complex.I / 2)) :=
  Fin.prod_univ_castSucc fun j : Fin (k + 1) ↦
    (lam ⟨j.1, by omega⟩ - Lam + Complex.I / 2) / (lam ⟨j.1 + 1, by omega⟩ - Lam - Complex.I / 2)

/-- Nested Bethe wave function $\varphi(y) = \sum_{\sigma \in \mathfrak{S}_M}
A_\sigma \prod_{a=0}^{M-1} F(\Lambda_{\sigma(a)}, y_a)$. -/
noncomputable def nestedBetheAmp {n M : ℕ} (lam : Fin n → ℂ)
    (A : Equiv.Perm (Fin M) → ℂ) (Lam : Fin M → ℂ) (y : Fin M → Fin n) : ℂ :=
  ∑ σ : Equiv.Perm (Fin M), A σ * ∏ a : Fin M, nestedPropAmp n lam (Lam (σ a)) (y a)

/-- General $m$-stage coupled rational Lieb–Wu Bethe Ansatz equations on a length-$L$ chain. -/
def IsLiebWuSolution (L n m : ℕ) (mu : Fin n → ℂ) (lam : Fin n → ℂ)
    (stageCard : Fin m → ℕ) (roots : ∀ r : Fin m, Fin (stageCard r) → ℂ) : Prop :=
  (∀ j : Fin n, mu j ^ L = -(∏ k : Fin n, (lam j - lam k - Complex.I) /
    (lam j - lam k + Complex.I)) * (if hm : 0 < m then ∏ α : Fin (stageCard ⟨0, hm⟩),
      (lam j - roots ⟨0, hm⟩ α + Complex.I / 2) / (lam j - roots ⟨0, hm⟩ α - Complex.I / 2)
    else 1)) ∧
  (∀ (r : Fin m) (α : Fin (stageCard r)), (if hr0 : r.1 = 0 then
    ∏ δ : Fin n, (roots r α - lam δ - Complex.I / 2) / (roots r α - lam δ + Complex.I / 2)
  else ∏ δ : Fin (stageCard ⟨r.1 - 1, by omega⟩), (roots r α - roots ⟨r.1 - 1, by omega⟩ δ -
      Complex.I / 2) / (roots r α - roots ⟨r.1 - 1, by omega⟩ δ + Complex.I / 2)) =
    -(∏ β : Fin (stageCard r), (roots r α - roots r β - Complex.I) /
      (roots r α - roots r β + Complex.I)) * (if hr1 : r.1 + 1 < m then
        ∏ γ : Fin (stageCard ⟨r.1 + 1, hr1⟩), (roots r α - roots ⟨r.1 + 1, hr1⟩ γ +
          Complex.I / 2) / (roots r α - roots ⟨r.1 + 1, hr1⟩ γ - Complex.I / 2) else 1))

/-- Number of Bethe roots at auxiliary nesting stage $r$ for the rectangular partition $[l^s]$. -/
def rectStageRank (s l : ℕ) (r : Fin (s - 1)) : ℕ := (s - 1 - r.1) * l

/-- For $l > 0$, `rectStageRank s l r` equals the sum of row lengths below row $r$ in $[l^s]$. -/
theorem rectStageRank_eq_sum_rowLen (s l : ℕ) (hl : 0 < l) (r : Fin (s - 1)) :
    rectStageRank s l r = ∑ i ∈ Finset.Ico (r.1 + 1) s,
      (YoungDiagram.ofPartition (rectangularPartition s l hl)).rowLen i := by
  have hc : ∀ i ∈ Finset.Ico (r.1 + 1) s,
      (YoungDiagram.ofPartition (rectangularPartition s l hl)).rowLen i = l := fun i hi ↦ by
    rw [rowLen_ofPartition_rectangularPartition]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hi).2 h
  rw [rectStageRank, Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  congr 1; omega

/-- Scattering phase function $\theta(x) = \pi - 2 \arctan(2x) = 2 \cot^{-1}(2x)$. -/
noncomputable def liebWuTheta (x : ℝ) : ℝ := Real.pi - 2 * Real.arctan (2 * x)

/-- For every real $x$, $x - i/2 \ne 0$ in $\mathbb{C}$. -/
theorem ofReal_sub_half_I_ne_zero (x : ℝ) : (x : ℂ) - Complex.I / 2 ≠ 0 :=
  fun h ↦ by have := congrArg Complex.im h; simp at this

private lemma exp_I_mul_arctan (t : ℝ) : Complex.exp (Complex.I * (Real.arctan t : ℂ)) =
    (1 + Complex.I * (t : ℂ)) / ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) := by
  have hne : ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arctan, Real.sin_arctan]; push_cast; field_simp [hne]

/-- Cayley phase identity $\exp(i \theta(x)) = \frac{x + i/2}{x - i/2}$ for all real $x$. -/
theorem exp_I_mul_liebWuTheta (x : ℝ) : Complex.exp (Complex.I * (liebWuTheta x : ℂ)) =
    ((x : ℂ) + Complex.I / 2) / ((x : ℂ) - Complex.I / 2) := by
  have harctan : Complex.exp (Complex.I * (Real.arctan (2 * x) : ℂ)) =
      (1 + Complex.I * (2 * (x : ℂ))) / ((Real.sqrt (1 + (2 * x) ^ 2) : ℝ) : ℂ) := by
    simpa [Complex.ofReal_mul] using exp_I_mul_arctan (2 * x)
  rw [show Complex.I * (liebWuTheta x : ℂ) = Real.pi * Complex.I +
      (-(Complex.I * (Real.arctan (2 * x) : ℂ)) + -(Complex.I * (Real.arctan (2 * x) : ℂ))) by
        simp only [liebWuTheta]; push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I,
    Complex.exp_add, Complex.exp_neg, harctan, inv_div, neg_one_mul, div_mul_div_comm, ← pow_two,
    ← pow_two, show ((Real.sqrt (1 + (2 * x) ^ 2) : ℝ) : ℂ) ^ 2 = 1 + (2 * (x : ℂ)) ^ 2 by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring, ← neg_div,
    div_eq_div_iff (pow_ne_zero 2 fun h ↦ by have := congrArg Complex.re h; simp at this)
      (ofReal_sub_half_I_ne_zero x)]
  linear_combination (-2 * (x : ℂ) - 4 * (x : ℂ) ^ 3 - 2 * Complex.I * (x : ℂ) ^ 2) *
    (by linear_combination Complex.I_sq : Complex.I ^ 2 + 1 = 0)

/-- Doubled-argument Cayley phase identity $\exp(i \theta(x/2)) = \frac{x + i}{x - i}$. -/
theorem exp_I_mul_liebWuTheta_half (x : ℝ) : Complex.exp (Complex.I * (liebWuTheta (x / 2) : ℂ)) =
    ((x : ℂ) + Complex.I) / ((x : ℂ) - Complex.I) := by
  rw [exp_I_mul_liebWuTheta (x / 2)]; push_cast
  rw [div_eq_div_iff (fun h ↦ by have := congrArg Complex.im h; simp at this)
    (fun h ↦ by have := congrArg Complex.im h; simp at this)]; ring

/-- Isotropic momentum parameter $\mu(x) = \frac{x + i/2}{x - i/2}$ associated to a real
rapidity $x$. -/
noncomputable def liebWuMomentum (x : ℝ) : ℂ :=
  ((x : ℂ) + Complex.I / 2) / ((x : ℂ) - Complex.I / 2)

/-- Exponential form $\mu(x) = \exp(i\theta(x))$ of `liebWuMomentum`. -/
theorem liebWuMomentum_eq_exp_I_mul_liebWuTheta (x : ℝ) :
    liebWuMomentum x = Complex.exp (Complex.I * (liebWuTheta x : ℂ)) :=
  (exp_I_mul_liebWuTheta x).symm

/-- Nonvanishing of `liebWuMomentum x` for every real rapidity $x$. -/
theorem liebWuMomentum_ne_zero (x : ℝ) : liebWuMomentum x ≠ 0 := by
  rw [liebWuMomentum_eq_exp_I_mul_liebWuTheta]
  exact Complex.exp_ne_zero _

/-- For every real rapidity $x$, `liebWuMomentum x ≠ 1`. -/
theorem liebWuMomentum_ne_one (x : ℝ) : liebWuMomentum x ≠ 1 := by
  intro h
  rw [liebWuMomentum, div_eq_one_iff_eq (ofReal_sub_half_I_ne_zero x)] at h
  exact Complex.I_ne_zero (by linear_combination h)

/-- Inversion formula $\frac{i}{2}\frac{\mu(x) + 1}{\mu(x) - 1} = x$ recovering a real rapidity
$x$ from `liebWuMomentum x`. -/
theorem rapidity_liebWuMomentum (x : ℝ) :
    (Complex.I / 2) * (liebWuMomentum x + 1) / (liebWuMomentum x - 1) = (x : ℂ) := by
  rw [div_eq_iff (sub_ne_zero.mpr (liebWuMomentum_ne_one x)), liebWuMomentum]
  have hden : (x : ℂ) - Complex.I / 2 ≠ 0 := ofReal_sub_half_I_ne_zero x
  apply mul_right_cancel₀ hden
  rw [mul_assoc, add_mul, div_mul_cancel₀ _ hden, one_mul,
    mul_assoc, sub_mul, div_mul_cancel₀ _ hden, one_mul]
  ring

/-- Predicate asserting that $J$ is a half-integer $k + \frac{1}{2}$ for $k \in \mathbb{Z}$. -/
def IsHalfInt (J : ℝ) : Prop := ∃ k : ℤ, J = (k : ℝ) + 1 / 2

private lemma exp_two_pi_I_mul_of_isHalfInt {J : ℝ} (hJ : IsHalfInt J) :
    Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (J : ℂ))) = -1 := by
  obtain ⟨k, rfl⟩ := hJ
  rw [show Complex.I * (2 * (Real.pi : ℂ) * (((k : ℝ) + 1 / 2 : ℝ) : ℂ)) =
      (k : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

/-- Logarithmic coupled Lieb–Wu equations for the rectangular Young diagram $[l^s]$. -/
def IsRectLogLiebWuSolution (s l : ℕ) (lam0 : Fin (s * l) → ℝ)
    (roots : ∀ r : Fin (s - 1), Fin (rectStageRank s l r) → ℝ)
    (J0 : Fin (s * l) → ℝ) (Jr : ∀ r : Fin (s - 1), Fin (rectStageRank s l r) → ℝ) : Prop :=
  (∀ j : Fin (s * l), IsHalfInt (J0 j)) ∧
  (∀ (r : Fin (s - 1)) (α : Fin (rectStageRank s l r)), IsHalfInt (Jr r α)) ∧
  (∀ j : Fin (s * l), ((s * l : ℕ) : ℝ) * liebWuTheta (lam0 j) = 2 * Real.pi * J0 j +
    (∑ k : Fin (s * l), liebWuTheta ((lam0 k - lam0 j) / 2)) + (if hm : 0 < s - 1 then
      ∑ α : Fin (rectStageRank s l ⟨0, hm⟩), liebWuTheta (lam0 j - roots ⟨0, hm⟩ α) else 0)) ∧
  (∀ (r : Fin (s - 1)) (α : Fin (rectStageRank s l r)),
    (if hr0 : r.1 = 0 then ∑ δ : Fin (s * l), liebWuTheta (lam0 δ - roots r α)
    else ∑ δ : Fin (rectStageRank s l ⟨r.1 - 1, by omega⟩),
      liebWuTheta (roots ⟨r.1 - 1, by omega⟩ δ - roots r α)) = 2 * Real.pi * Jr r α +
    (∑ β : Fin (rectStageRank s l r), liebWuTheta ((roots r β - roots r α) / 2)) +
      (if hr1 : r.1 + 1 < s - 1 then ∑ γ : Fin (rectStageRank s l ⟨r.1 + 1, hr1⟩),
        liebWuTheta (roots r α - roots ⟨r.1 + 1, hr1⟩ γ) else 0))

private lemma exp_I_mul_sum_theta {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    Complex.exp (Complex.I * ∑ i : ι, (liebWuTheta (f i) : ℂ)) =
      ∏ i : ι, ((f i : ℂ) + Complex.I / 2) / ((f i : ℂ) - Complex.I / 2) := by
  rw [Finset.mul_sum, Complex.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ exp_I_mul_liebWuTheta _

private lemma exp_I_mul_sum_theta_swap {ι : Type*} [Fintype ι] (a : ℝ) (b : ι → ℝ) :
    Complex.exp (Complex.I * ∑ i : ι, (liebWuTheta (b i - a) : ℂ)) = ∏ i : ι,
      ((a : ℂ) - (b i : ℂ) - Complex.I / 2) / ((a : ℂ) - (b i : ℂ) + Complex.I / 2) := by
  rw [exp_I_mul_sum_theta]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [div_eq_div_iff (ofReal_sub_half_I_ne_zero _)
    (fun h ↦ by have := congrArg Complex.im h; simp at this)]; push_cast; ring

private lemma exp_I_mul_sum_theta_half_swap {ι : Type*} [Fintype ι] (a : ℝ) (b : ι → ℝ) :
    Complex.exp (Complex.I * ∑ i : ι, (liebWuTheta ((b i - a) / 2) : ℂ)) =
      ∏ i : ι, ((a : ℂ) - (b i : ℂ) - Complex.I) / ((a : ℂ) - (b i : ℂ) + Complex.I) := by
  rw [Finset.mul_sum, Complex.exp_sum]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [exp_I_mul_liebWuTheta_half, div_eq_div_iff
    (fun h ↦ by have := congrArg Complex.im h; simp at this)
    (fun h ↦ by have := congrArg Complex.im h; simp at this)]; push_cast; ring

/-- Exponentiating any rectangular logarithmic Lieb–Wu solution yields a rational solution to
`IsLiebWuSolution (s * l) (s * l) (s - 1)` for all $s, l \in \mathbb{N}$. -/
theorem isLiebWuSolution_of_isRectLogLiebWuSolution {s l : ℕ}
    {lam0 : Fin (s * l) → ℝ} {roots : ∀ r : Fin (s - 1), Fin (rectStageRank s l r) → ℝ}
    {J0 : Fin (s * l) → ℝ} {Jr : ∀ r : Fin (s - 1), Fin (rectStageRank s l r) → ℝ}
    (hsol : IsRectLogLiebWuSolution s l lam0 roots J0 Jr) :
    IsLiebWuSolution (s * l) (s * l) (s - 1) (fun j ↦ liebWuMomentum (lam0 j))
      (fun j ↦ (lam0 j : ℂ)) (rectStageRank s l) (fun r α ↦ (roots r α : ℂ)) := by
  rcases hsol with ⟨hJ0, hJr, hlog0, hlogr⟩; refine ⟨fun j ↦ ?_, fun r α ↦ ?_⟩
  · have hexp := congrArg (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ))) (hlog0 j)
    have hlhs : Complex.exp (Complex.I * ((((s * l : ℕ) : ℝ) * liebWuTheta (lam0 j) : ℝ) : ℂ)) =
        liebWuMomentum (lam0 j) ^ (s * l) := by
      rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_left_comm, Complex.exp_nat_mul,
        ← liebWuMomentum_eq_exp_I_mul_liebWuTheta]
    rw [hlhs] at hexp; refine hexp.trans ?_; push_cast; simp only [mul_add, Complex.exp_add,
      exp_two_pi_I_mul_of_isHalfInt (hJ0 j), exp_I_mul_sum_theta_half_swap (lam0 j) lam0,
      neg_one_mul]
    congr 1; split_ifs with hm
    · simpa [Complex.ofReal_sub] using exp_I_mul_sum_theta (fun α ↦ lam0 j - roots ⟨0, hm⟩ α)
    · simp
  · have hexp := congrArg (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ))) (hlogr r α)
    have hlhs : Complex.exp (Complex.I * (↑(if hr0 : r.1 = 0 then
          ∑ δ : Fin (s * l), liebWuTheta (lam0 δ - roots r α)
        else ∑ δ : Fin (rectStageRank s l ⟨r.1 - 1, by omega⟩),
            liebWuTheta (roots ⟨r.1 - 1, by omega⟩ δ - roots r α)) : ℂ)) =
        if hr0 : r.1 = 0 then ∏ δ, ((roots r α : ℂ) - (lam0 δ : ℂ) - Complex.I / 2) /
          ((roots r α : ℂ) - (lam0 δ : ℂ) + Complex.I / 2)
        else ∏ δ, ((roots r α : ℂ) - (roots ⟨r.1 - 1, by omega⟩ δ : ℂ) - Complex.I / 2) /
          ((roots r α : ℂ) - (roots ⟨r.1 - 1, by omega⟩ δ : ℂ) + Complex.I / 2) := by
      split_ifs <;> simp only [Complex.ofReal_sum]
      · exact exp_I_mul_sum_theta_swap (roots r α) lam0
      · exact exp_I_mul_sum_theta_swap (roots r α) (roots ⟨r.1 - 1, by omega⟩)
    rw [← hlhs, hexp]; push_cast; simp only [mul_add, Complex.exp_add,
      exp_two_pi_I_mul_of_isHalfInt (hJr r α), exp_I_mul_sum_theta_half_swap (roots r α) (roots r),
      neg_one_mul]
    congr 1; split_ifs with hr1
    · simpa [Complex.ofReal_sub] using
        exp_I_mul_sum_theta (fun γ ↦ roots r α - roots ⟨r.1 + 1, hr1⟩ γ)
    · simp

/-- Explicit real solution of `IsRectLogLiebWuSolution 2 1` with
$J^{(0)} = -1/2, J^{(1)} = 1/2$. -/
theorem exists_rectLogLiebWuSolution_one_two :
    ∃ (lam0 : Fin (2 * 1) → ℝ) (roots : ∀ r : Fin (2 - 1), Fin (rectStageRank 2 1 r) → ℝ)
      (J0 : Fin (2 * 1) → ℝ) (Jr : ∀ r : Fin (2 - 1), Fin (rectStageRank 2 1 r) → ℝ),
      IsRectLogLiebWuSolution 2 1 lam0 roots J0 Jr :=
  ⟨fun _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ -(1 / 2), fun _ _ ↦ 1 / 2,
    fun _ ↦ ⟨-1, by norm_num⟩, fun _ _ ↦ ⟨0, by norm_num⟩, fun _ ↦ by
      have hm : 0 < 2 - 1 := by omega
      have hk : rectStageRank 2 1 ⟨0, hm⟩ = 1 := rfl
      simp only [hm, ↓reduceDIte, sub_self, zero_div, liebWuTheta, Real.arctan_zero, mul_zero,
        sub_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hk]; norm_num; ring,
    fun r _ ↦ by
      have hr0 : r.1 = 0 := by omega
      have hk : rectStageRank 2 1 r = 1 := by fin_cases r; rfl
      simp only [hr0, ↓reduceDIte, sub_self, zero_div, liebWuTheta, Real.arctan_zero, mul_zero,
        sub_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hk]; norm_num; ring⟩

private lemma liebWuTheta_zero : liebWuTheta 0 = Real.pi := by
  simp [liebWuTheta]

private lemma two_mul_inv_two_sqrt_three :
    2 * (1 / (2 * Real.sqrt 3)) = (Real.sqrt 3)⁻¹ := by
  have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h1 : 1 / Real.sqrt 3 = 2 / (2 * Real.sqrt 3) := by
    rw [div_eq_div_iff hs (mul_ne_zero two_ne_zero hs)]; ring
  rw [← one_div, h1]; ring

private lemma liebWuTheta_pos_inv_two_sqrt_three :
    liebWuTheta (1 / (2 * Real.sqrt 3)) = 2 * Real.pi / 3 := by
  rw [liebWuTheta, two_mul_inv_two_sqrt_three, Real.arctan_inv_sqrt_three]; ring

private lemma liebWuTheta_neg_inv_two_sqrt_three :
    liebWuTheta (-(1 / (2 * Real.sqrt 3))) = 4 * Real.pi / 3 := by
  rw [liebWuTheta, mul_neg, two_mul_inv_two_sqrt_three, Real.arctan_neg,
    Real.arctan_inv_sqrt_three]; ring

/-- Explicit real odd-length solution of `IsRectLogLiebWuSolution 3 1` ($s \cdot l = 3$) with
$J^{(0)} = -3/2$, $J^{(1)} = (1/2, -1/2)$, and $J^{(2)} = 1/2$. -/
theorem exists_rectLogLiebWuSolution_three_one :
    ∃ (lam0 : Fin (3 * 1) → ℝ) (roots : ∀ r : Fin (3 - 1), Fin (rectStageRank 3 1 r) → ℝ)
      (J0 : Fin (3 * 1) → ℝ) (Jr : ∀ r : Fin (3 - 1), Fin (rectStageRank 3 1 r) → ℝ),
      IsRectLogLiebWuSolution 3 1 lam0 roots J0 Jr := by
  let a : ℝ := 1 / (2 * Real.sqrt 3)
  let b : ℝ := 1 / Real.sqrt 3
  let lam0 : Fin (3 * 1) → ℝ := fun _ ↦ a
  let roots : ∀ r : Fin (3 - 1), Fin (rectStageRank 3 1 r) → ℝ :=
    fun r α ↦ if r.1 = 0 then (if α.1 = 0 then b else 0) else a
  let J0 : Fin (3 * 1) → ℝ := fun _ ↦ -(3 / 2)
  let Jr : ∀ r : Fin (3 - 1), Fin (rectStageRank 3 1 r) → ℝ :=
    fun r α ↦ if r.1 = 0 then (if α.1 = 0 then 1 / 2 else -(1 / 2)) else 1 / 2
  have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h1 : b = 2 / (2 * Real.sqrt 3) := by
    dsimp only [b]; rw [div_eq_div_iff hs (mul_ne_zero two_ne_zero hs)]; ring
  have hb_sub_a : b - a = a := by dsimp only [a]; rw [h1]; ring
  have ha_sub_b : a - b = -a := by dsimp only [a]; rw [h1]; ring
  have hb_div_two : b / 2 = a := by dsimp only [a]; rw [h1]; ring
  have hneg_b_div_two : (0 - b) / 2 = -a := by dsimp only [a]; rw [h1]; ring
  have hθp : liebWuTheta a = 2 * Real.pi / 3 := liebWuTheta_pos_inv_two_sqrt_three
  have hθn : liebWuTheta (-a) = 4 * Real.pi / 3 := liebWuTheta_neg_inv_two_sqrt_three
  refine ⟨lam0, roots, J0, Jr, fun _ ↦ ⟨-2, by norm_num⟩, ?_, ?_, ?_⟩
  · intro r
    by_cases hr0 : r.1 = 0
    · have hr : r = ⟨0, by decide⟩ := Fin.ext hr0
      subst hr
      intro α
      by_cases hα : α.1 = 0
      · have hα0 : α = ⟨0, by dsimp [rectStageRank]; norm_num⟩ := Fin.ext hα
        rw [hα0]
        exact ⟨0, by change (1 / 2 : ℝ) = ((0 : ℤ) : ℝ) + 1 / 2; norm_num⟩
      · have hα_lt : α.1 < 2 := by simpa [rectStageRank] using α.2
        have hα1 : α = ⟨1, by dsimp [rectStageRank]; norm_num⟩ := Fin.ext (by dsimp; omega)
        rw [hα1]
        exact ⟨-1, by change (-(1 / 2) : ℝ) = ((-1 : ℤ) : ℝ) + 1 / 2; norm_num⟩
    · have hr_lt : r.1 < 2 := r.2
      have hr : r = ⟨1, by decide⟩ := Fin.ext (by dsimp; omega)
      subst hr
      intro α
      have hα_lt : α.1 < 1 := by simpa [rectStageRank] using α.2
      have hα0 : α = ⟨0, by dsimp [rectStageRank]; norm_num⟩ := Fin.ext (by dsimp; omega)
      rw [hα0]
      exact ⟨0, by change (1 / 2 : ℝ) = ((0 : ℤ) : ℝ) + 1 / 2; norm_num⟩
  · intro _
    change ((3 : ℕ) : ℝ) * liebWuTheta a = 2 * Real.pi * -(3 / 2) +
      (∑ _ : Fin 3, liebWuTheta ((a - a) / 2)) +
      ∑ α : Fin 2, liebWuTheta (a - if α.1 = 0 then b else 0)
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    rw [sub_self, zero_div, sub_zero, ha_sub_b, hθp, liebWuTheta_zero, hθn]
    norm_num; ring
  · intro r
    by_cases hr0 : r.1 = 0
    · have hr : r = ⟨0, by decide⟩ := Fin.ext hr0
      subst hr
      intro α
      by_cases hα : α.1 = 0
      · have hα0 : α = ⟨0, by dsimp [rectStageRank]; norm_num⟩ := Fin.ext hα
        rw [hα0]
        change (∑ _ : Fin 3, liebWuTheta (a - b)) = 2 * Real.pi * (1 / 2) +
          (∑ β : Fin 2, liebWuTheta (((if β.1 = 0 then b else 0) - b) / 2)) +
          ∑ _ : Fin 1, liebWuTheta (b - a)
        rw [Fin.sum_univ_two, Fin.sum_univ_one]
        simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]
        rw [sub_self, zero_div, ha_sub_b, hb_sub_a, hneg_b_div_two, hθn, liebWuTheta_zero, hθp]
        norm_num; ring
      · have hα_lt : α.1 < 2 := by simpa [rectStageRank] using α.2
        have hα1 : α = ⟨1, by dsimp [rectStageRank]; norm_num⟩ := Fin.ext (by dsimp; omega)
        rw [hα1]
        change (∑ _ : Fin 3, liebWuTheta (a - 0)) = 2 * Real.pi * -(1 / 2) +
          (∑ β : Fin 2, liebWuTheta (((if β.1 = 0 then b else 0) - 0) / 2)) +
          ∑ _ : Fin 1, liebWuTheta (0 - a)
        rw [Fin.sum_univ_two, Fin.sum_univ_one]
        simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]
        simp only [sub_zero, sub_self, zero_div, zero_sub]
        rw [hb_div_two, hθp, liebWuTheta_zero, hθn]
        norm_num; ring
    · have hr_lt : r.1 < 2 := r.2
      have hr : r = ⟨1, by decide⟩ := Fin.ext (by dsimp; omega)
      subst hr
      intro α
      have hα_lt : α.1 < 1 := by simpa [rectStageRank] using α.2
      have hα0 : α = ⟨0, by dsimp [rectStageRank]; norm_num⟩ := Fin.ext (by dsimp; omega)
      rw [hα0]
      change (∑ δ : Fin 2, liebWuTheta ((if δ.1 = 0 then b else 0) - a)) =
        2 * Real.pi * (1 / 2) + (∑ _ : Fin 1, liebWuTheta ((a - a) / 2)) + 0
      rw [Fin.sum_univ_two, Fin.sum_univ_one]
      simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
      rw [hb_sub_a, zero_sub, sub_self, zero_div, hθp, hθn, liebWuTheta_zero]
      ring

/-- Applying `isLiebWuSolution_of_isRectLogLiebWuSolution` to the odd-length $(s, l) = (3, 1)$
logarithmic solution yields a rational solution to `IsLiebWuSolution 3 3 2` with nonvanishing
momenta. -/
theorem exists_liebWuSolution_rect_three_one :
    ∃ (mu lam : Fin (3 * 1) → ℂ) (roots : ∀ r : Fin (3 - 1), Fin (rectStageRank 3 1 r) → ℂ),
      (∀ j : Fin (3 * 1), mu j ≠ 0) ∧
      IsLiebWuSolution (3 * 1) (3 * 1) (3 - 1) mu lam (rectStageRank 3 1) roots := by
  obtain ⟨lam0, roots, J0, Jr, hsol⟩ := exists_rectLogLiebWuSolution_three_one
  exact ⟨fun j ↦ liebWuMomentum (lam0 j), fun j ↦ (lam0 j : ℂ), fun r α ↦ (roots r α : ℂ),
    fun j ↦ liebWuMomentum_ne_zero (lam0 j), isLiebWuSolution_of_isRectLogLiebWuSolution hsol⟩

/-! ### 4. Exact one-magnon algebraic Bethe Ansatz on $\mathrm{Fin}\, 3 \to \mathbb{C}$ -/

/-- Coordinate permutation representation of $\mathfrak{S}_3$ on
$\mathrm{Fin}\, 3 \to \mathbb{C}$, $(\pi(\sigma)v)(y) = v(\sigma^{-1} y)$. -/
def permRep3 : Equiv.Perm (Fin 3) →* ((Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) where
  toFun σ := { toFun := fun v y ↦ v (σ⁻¹ y), map_add' := fun _ _ ↦ rfl,
               map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext v y; simp
  map_mul' σ τ := by ext v y; simp

@[simp] theorem permRep3_apply (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → ℂ) (y : Fin 3) :
    permRep3 σ v y = v (σ⁻¹ y) := by rfl

/-- Nonvanishing of $\lambda_k - \Lambda \mp i/2$ from the one-magnon level-1 Lieb–Wu eq. -/
theorem sub_half_I_ne_zero_of_liebWu {lam : Fin 3 → ℂ} {Lam : ℂ}
    (h1 : ∏ k : Fin 3, (Lam - lam k - Complex.I / 2) / (Lam - lam k + Complex.I / 2) = 1)
    (k : Fin 3) : lam k - Lam - Complex.I / 2 ≠ 0 ∧ lam k - Lam + Complex.I / 2 ≠ 0 :=
  ⟨fun h ↦ one_ne_zero (h1.symm.trans (Finset.prod_eq_zero (Finset.mem_univ k) (by
    simp [show Lam - lam k + Complex.I / 2 = 0 by linear_combination -h]))),
   fun h ↦ one_ne_zero (h1.symm.trans (Finset.prod_eq_zero (Finset.mem_univ k) (by
    simp [show Lam - lam k - Complex.I / 2 = 0 by linear_combination -h])))⟩

private lemma conj3_l {lam : Fin 3 → ℂ} {a b : Fin 3} (hd : lam a - lam b + Complex.I ≠ 0)
    (v : Fin 3 → ℂ) : conjRepSOp permRep3 lam a b v a =
      ((lam a - lam b) * v a + Complex.I * v b) / (lam a - lam b + Complex.I) := by
  rw [conjRepSOp_def]; simp only [LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self,
    permRep3_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Equiv.swap_inv, Equiv.swap_apply_left]
  field_simp [hd]

private lemma conj3_r {lam : Fin 3 → ℂ} {a b : Fin 3} (hd : lam a - lam b + Complex.I ≠ 0)
    (v : Fin 3 → ℂ) : conjRepSOp permRep3 lam a b v b =
      ((lam a - lam b) * v b + Complex.I * v a) / (lam a - lam b + Complex.I) := by
  rw [conjRepSOp_def]; simp only [LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self,
    permRep3_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Equiv.swap_inv,
    Equiv.swap_apply_right]
  field_simp [hd]

private lemma conj3_o {lam : Fin 3 → ℂ} {a b c : Fin 3} (hca : c ≠ a) (hcb : c ≠ b)
    (hd : lam a - lam b + Complex.I ≠ 0) (v : Fin 3 → ℂ) :
    conjRepSOp permRep3 lam a b v c = v c := by
  rw [conjRepSOp_def]; simp only [LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self,
    permRep3_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Equiv.swap_inv,
    Equiv.swap_apply_of_ne_of_ne hca hcb]
  field_simp [hd]

private lemma nestedPropAmp_fin3_vals (lam : Fin 3 → ℂ) (Lam : ℂ) :
    nestedPropAmp 3 lam Lam 0 = 1 ∧
      nestedPropAmp 3 lam Lam 1 = (lam 0 - Lam + Complex.I / 2) / (lam 1 - Lam - Complex.I / 2) ∧
      nestedPropAmp 3 lam Lam 2 = ((lam 0 - Lam + Complex.I / 2) /
        (lam 1 - Lam - Complex.I / 2)) *
          ((lam 1 - Lam + Complex.I / 2) / (lam 2 - Lam - Complex.I / 2)) := by
  refine ⟨nestedPropAmp_zero lam Lam,
    by simpa [nestedPropAmp_zero] using nestedPropAmp_succ lam Lam (k := 0) (by omega), ?_⟩
  have h1 := nestedPropAmp_succ lam Lam (k := 0) (by omega)
  simpa [nestedPropAmp_zero] using (nestedPropAmp_succ lam Lam (k := 1) (by omega)).trans
    (by rw [h1]; simp)

private lemma level1_poly_of_liebWu {lam : Fin 3 → ℂ} {Lam : ℂ}
    (h1 : ∏ k : Fin 3, (Lam - lam k - Complex.I / 2) / (Lam - lam k + Complex.I / 2) = 1) :
    (lam 0 - Lam + Complex.I / 2) * (lam 1 - Lam + Complex.I / 2) *
      (lam 2 - Lam + Complex.I / 2) = (lam 0 - Lam - Complex.I / 2) *
        (lam 1 - Lam - Complex.I / 2) * (lam 2 - Lam - Complex.I / 2) := by
  have hm := fun k ↦ (sub_half_I_ne_zero_of_liebWu h1 k).1
  have hflip : ∀ k : Fin 3, (Lam - lam k - Complex.I / 2) / (Lam - lam k + Complex.I / 2) =
      (lam k - Lam + Complex.I / 2) / (lam k - Lam - Complex.I / 2) := fun k ↦ by
    rw [show Lam - lam k - Complex.I / 2 = -(lam k - Lam + Complex.I / 2) by ring,
      show Lam - lam k + Complex.I / 2 = -(lam k - Lam - Complex.I / 2) by ring, neg_div_neg_eq]
  rw [Fin.prod_univ_three] at h1; simp only [hflip, div_mul_div_comm] at h1
  exact (div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero (hm 0) (hm 1)) (hm 2))).mp h1

private lemma dadd_eq {x y a b c u v : ℂ} (hb : b ≠ 0) (hc : c ≠ 0) (hv : v ≠ 0)
    (h : (x * b + y * a) * v = u * (b * c)) : (x + y * (a / b)) / c = u / v := by
  field_simp [hb, hc, hv]; linear_combination h

private lemma madd_eq {x a b y c u v : ℂ} (hb : b ≠ 0) (hc : c ≠ 0) (hv : v ≠ 0)
    (h : (x * a + y * b) * v = u * (b * c)) : (x * (a / b) + y) / c = u / v := by
  field_simp [hb, hc, hv]; linear_combination h

private lemma mdadd_eq {x a b y c d e u v : ℂ} (hb : b ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hv : v ≠ 0) (h : (x * a * d + y * c * b) * v = u * (b * d * e)) :
    (x * (a / b) + y * (c / d)) / e = u / v := by
  field_simp [hb, hd, he, hv]; linear_combination h

private lemma monodromyTransfer_fin3_apply (lam : Fin 3 → ℂ) (j k₁ k₂ : Fin 3)
    (hl : (cyclicPeerIndices 3 j).reverse = [k₁, k₂]) (v : Fin 3 → ℂ) (y : Fin 3) :
    monodromyTransfer permRep3 lam j v y =
      conjRepSOp permRep3 lam j k₁ (conjRepSOp permRep3 lam j k₂ v) y := by
  rw [monodromyTransfer, hl]; simp [mul_apply_eq_comp]

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ y : Fin 3, P y := fun y ↦ by fin_cases y <;> assumption

/-- Closed-form eigenvector action of `monodromyTransfer permRep3 lam j` on
`nestedPropAmp 3 lam Lam` under the level-1 Bethe Ansatz equation. -/
theorem monodromyTransfer_permRep3_nestedPropAmp (lam : Fin 3 → ℂ) (Lam : ℂ) (j : Fin 3)
    (hden : ∀ k ≠ j, lam j - lam k + Complex.I ≠ 0)
    (h1 : ∏ k : Fin 3, (Lam - lam k - Complex.I / 2) / (Lam - lam k + Complex.I / 2) = 1) :
    monodromyTransfer permRep3 lam j (nestedPropAmp 3 lam Lam) =
      ((lam j - Lam - Complex.I / 2) / (lam j - Lam + Complex.I / 2)) •
        nestedPropAmp 3 lam Lam := by
  obtain ⟨_, hp0⟩ := sub_half_I_ne_zero_of_liebWu h1 0
  obtain ⟨hm1, hp1⟩ := sub_half_I_ne_zero_of_liebWu h1 1
  obtain ⟨hm2, hp2⟩ := sub_half_I_ne_zero_of_liebWu h1 2
  have hm12 := mul_ne_zero hm1 hm2; have hpoly := level1_poly_of_liebWu h1
  obtain ⟨hF0, hF1, hF2⟩ := nestedPropAmp_fin3_vals lam Lam
  set F := nestedPropAmp 3 lam Lam
  fin_cases j <;> dsimp at hden ⊢
  · have hd01 := hden 1 (by decide); have hd02 := hden 2 (by decide)
    have hs0 : conjRepSOp permRep3 lam 0 1 F 0 =
        (lam 1 - Lam + Complex.I / 2) / (lam 1 - Lam - Complex.I / 2) := by
      rw [conj3_l hd01, hF0, mul_one, hF1]; exact dadd_eq hm1 hd01 hm1 (by ring)
    have hs1 : conjRepSOp permRep3 lam 0 1 F 1 =
        (lam 0 - Lam - Complex.I / 2) / (lam 1 - Lam - Complex.I / 2) := by
      rw [conj3_r hd01, hF0, mul_one, hF1]; exact madd_eq hm1 hd01 hm1 (by ring)
    have hs2 : conjRepSOp permRep3 lam 0 1 F 2 = F 2 := conj3_o (by decide) (by decide) hd01 F
    ext y; rw [monodromyTransfer_fin3_apply lam 0 2 1 (by decide), Pi.smul_apply, smul_eq_mul]
    revert y; refine forall_fin3 ?_ ?_ ?_
    · rw [conj3_l hd02, hs0, hs2, hF0, mul_one, hF2, div_mul_div_comm]
      exact mdadd_eq hm1 hm12 hd02 hp0
        (by linear_combination (lam 1 - Lam - Complex.I / 2) * (lam 0 - lam 2 + Complex.I) * hpoly)
    · rw [conj3_o (by decide) (by decide) hd02, hs1, hF1, div_mul_div_comm,
        div_eq_div_iff hm1 (mul_ne_zero hp0 hm1)]; ring
    · rw [conj3_r hd02, hs2, hs0, hF2, div_mul_div_comm, div_mul_div_comm]
      exact mdadd_eq hm12 hm1 hd02 (mul_ne_zero hp0 hm12) (by ring)
  · have hd12 := hden 2 (by decide); have hd10 := hden 0 (by decide)
    have hs0 : conjRepSOp permRep3 lam 1 2 F 0 = 1 := by
      rw [conj3_o (by decide) (by decide) hd12, hF0]
    have hs1 : conjRepSOp permRep3 lam 1 2 F 1 = ((lam 0 - Lam + Complex.I / 2) *
        (lam 2 - Lam + Complex.I / 2)) / ((lam 1 - Lam - Complex.I / 2) *
          (lam 2 - Lam - Complex.I / 2)) := by
      rw [conj3_l hd12, hF1, hF2, div_mul_div_comm]; exact mdadd_eq hm1 hm12 hd12 hm12 (by ring)
    have hs2 : conjRepSOp permRep3 lam 1 2 F 2 =
        (lam 0 - Lam + Complex.I / 2) / (lam 2 - Lam - Complex.I / 2) := by
      rw [conj3_r hd12, hF2, hF1, div_mul_div_comm]; exact mdadd_eq hm12 hm1 hd12 hm2 (by ring)
    ext y; rw [monodromyTransfer_fin3_apply lam 1 0 2 (by decide), Pi.smul_apply, smul_eq_mul]
    revert y; refine forall_fin3 ?_ ?_ ?_
    · rw [conj3_r hd10, hs0, hs1, hF0, mul_one, mul_one]
      exact dadd_eq hm12 hd10 hp1 (by linear_combination Complex.I * hpoly)
    · rw [conj3_l hd10, hs1, hs0, hF1, mul_one, div_mul_div_comm]
      exact madd_eq hm12 hd10 (mul_ne_zero hp1 hm1)
        (by linear_combination (lam 1 - lam 0) * (lam 1 - Lam - Complex.I / 2) * hpoly)
    · rw [conj3_o (by decide) (by decide) hd10, hs2, hF2, div_mul_div_comm, div_mul_div_comm,
        div_eq_div_iff hm2 (mul_ne_zero hp1 hm12)]; ring
  · have hd20 := hden 0 (by decide); have hd21 := hden 1 (by decide)
    have hF2' : F 2 = (lam 0 - Lam - Complex.I / 2) / (lam 2 - Lam + Complex.I / 2) := by
      rw [hF2, div_mul_div_comm, div_eq_div_iff hm12 hp2, hpoly]; ring
    have hs0 : conjRepSOp permRep3 lam 2 0 F 0 =
        (lam 2 - Lam - Complex.I / 2) / (lam 2 - Lam + Complex.I / 2) := by
      rw [conj3_r hd20, hF0, mul_one, hF2']; exact dadd_eq hp2 hd20 hp2 (by ring)
    have hs1 : conjRepSOp permRep3 lam 2 0 F 1 =
        (lam 0 - Lam + Complex.I / 2) / (lam 1 - Lam - Complex.I / 2) := by
      rw [conj3_o (by decide) (by decide) hd20, hF1]
    have hs2 : conjRepSOp permRep3 lam 2 0 F 2 =
        (lam 0 - Lam + Complex.I / 2) / (lam 2 - Lam + Complex.I / 2) := by
      rw [conj3_l hd20, hF0, mul_one, hF2']; exact madd_eq hp2 hd20 hp2 (by ring)
    ext y; rw [monodromyTransfer_fin3_apply lam 2 1 0 (by decide), Pi.smul_apply, smul_eq_mul]
    revert y; refine forall_fin3 ?_ ?_ ?_
    · rw [conj3_o (by decide) (by decide) hd21, hs0, hF0, mul_one]
    · rw [conj3_r hd21, hs1, hs2, hF1, div_mul_div_comm]
      exact mdadd_eq hm1 hp2 hd21 (mul_ne_zero hp2 hm1) (by ring)
    · rw [conj3_l hd21, hs2, hs1, hF2', div_mul_div_comm]
      exact mdadd_eq hp2 hm1 hd21 (mul_ne_zero hp2 hp2)
        (by linear_combination (lam 2 - lam 1 + Complex.I) * (lam 2 - Lam + Complex.I / 2) * hpoly)

/-- Closed-form eigenvector action of `monodromyPaper permRep3 lam j` on
`nestedPropAmp 3 lam Lam`. -/
theorem monodromyPaper_permRep3_nestedPropAmp (lam : Fin 3 → ℂ) (Lam : ℂ) (j : Fin 3)
    (hden : ∀ k ≠ j, (lam j - lam k + Complex.I) * (lam k - lam j + Complex.I) ≠ 0)
    (h1 : ∏ k : Fin 3, (Lam - lam k - Complex.I / 2) / (Lam - lam k + Complex.I / 2) = 1) :
    monodromyPaper permRep3 lam j (nestedPropAmp 3 lam Lam) =
      ((lam j - Lam + Complex.I / 2) / (lam j - Lam - Complex.I / 2)) •
        nestedPropAmp 3 lam Lam := by
  have hinv := congrArg (monodromyPaper permRep3 lam j)
    (monodromyTransfer_permRep3_nestedPropAmp lam Lam j
      (fun k hk ↦ left_ne_zero_of_mul (hden k hk)) h1)
  rw [← mul_apply_eq_comp, monodromyPaper_mul_monodromyTransfer permRep3 lam j hden,
    one_apply_eq_self, map_smul] at hinv
  have hne := sub_half_I_ne_zero_of_liebWu h1 j
  have hsc := congrArg (fun v ↦
    ((lam j - Lam + Complex.I / 2) / (lam j - Lam - Complex.I / 2)) • v) hinv
  rw [smul_smul, div_mul_div_cancel₀ hne.1, div_self hne.2, one_smul] at hsc; exact hsc.symm

private lemma prod_erase_isoFactor_eq_neg_prod {n : ℕ} (lam : Fin n → ℂ) (j : Fin n) :
    (∏ k ∈ Finset.univ.erase j, (lam j - lam k - Complex.I) / (lam j - lam k + Complex.I)) =
      -∏ k : Fin n, (lam j - lam k - Complex.I) / (lam j - lam k + Complex.I) := by
  have h := Finset.mul_prod_erase Finset.univ
    (fun k ↦ (lam j - lam k - Complex.I) / (lam j - lam k + Complex.I)) (Finset.mem_univ j)
  rw [show (lam j - lam j - Complex.I) / (lam j - lam j + Complex.I) = -1 by simp,
    neg_one_mul] at h; exact neg_eq_iff_eq_neg.mp h

/-- Exact one-magnon eigenvalue equation
$\mathrm{isoMonodromyForward}(\mathrm{permRep3}, \lambda, j)\,F(\Lambda, \cdot) =
\mu_j^L F(\Lambda, \cdot)$ on $\mathrm{Fin}\, 3 \to \mathbb{C}$. -/
theorem isoMonodromyForward_permRep3_nestedPropAmp {L : ℕ} (mu lam : Fin 3 → ℂ) (Lam : ℂ)
    (hmu : ∀ j : Fin 3, mu j ≠ 0)
    (hsol : IsLiebWuSolution L 3 1 mu lam (fun _ ↦ 1) (fun _ _ ↦ Lam)) (j : Fin 3) :
    isoMonodromyForward permRep3 lam j (nestedPropAmp 3 lam Lam) =
      (mu j ^ L) • nestedPropAmp 3 lam Lam := by
  have hlvl0 := hsol.1
  have h1 : ∏ k : Fin 3, (Lam - lam k - Complex.I / 2) / (Lam - lam k + Complex.I / 2) = 1 := by
    have h := hsol.2 0 0; simpa [Fin.prod_univ_one] using h
  have hden_jk : ∀ j' k : Fin 3, lam j' - lam k + Complex.I ≠ 0 := fun j' k hk0 ↦ by
    have heq := hlvl0 j'
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk0]), neg_zero, zero_mul] at heq
    exact pow_ne_zero L (hmu j') heq
  rw [isoMonodromyForward_eq_smul_monodromyPaper permRep3 lam j (fun k _ ↦ hden_jk k j)
      (fun k _ ↦ hden_jk j k), LinearMap.smul_apply, monodromyPaper_permRep3_nestedPropAmp lam Lam
      j (fun k _ ↦ mul_ne_zero (hden_jk j k) (hden_jk k j)) h1, smul_smul,
    prod_erase_isoFactor_eq_neg_prod]
  have h0j := hlvl0 j
  simp only [Nat.zero_lt_one, ↓reduceDIte, Fin.prod_univ_one] at h0j; rw [← h0j]

/-- Explicit real one-magnon rapidity vector $\lambda$ on $\mathrm{Fin}\, 3$ ($L = 4$). -/
noncomputable def concreteOneMagnonLam : Fin 3 → ℂ :=
  ![((Real.sqrt 3 / 5 + Real.sqrt 7 / 10 : ℝ) : ℂ),
    ((Real.sqrt 3 / 5 - Real.sqrt 7 / 10 : ℝ) : ℂ), ((-Real.sqrt 3 / 2 : ℝ) : ℂ)]

/-- Explicit auxiliary Bethe root $\Lambda = \frac{4\sqrt{3}}{15}$ at $L = 4$. -/
noncomputable def concreteOneMagnonRoot : ℂ := ((4 * Real.sqrt 3 / 15 : ℝ) : ℂ)

private lemma ne_zero_of_im_ne_zero {z : ℂ} (him : z.im ≠ 0) : z ≠ 0 := fun h ↦ him (by simp [h])

private lemma concreteOneMagnon_quad_sol {t s3 : ℂ} (hs3' : s3 ^ 2 - 3 = 0)
    (ht : t ^ 2 - (2 * s3 / 5) * t + 1 / 20 = 0)
    (hm : t - Complex.I / 2 ≠ 0) (h1 : t - (2 * s3 / 5 - t) + Complex.I ≠ 0)
    (h2 : t - (-s3 / 2) + Complex.I ≠ 0) (h3 : t - (4 * s3 / 15) - Complex.I / 2 ≠ 0) :
    ((t + Complex.I / 2) / (t - Complex.I / 2)) ^ 4 = -((-Complex.I / Complex.I) *
      ((t - (2 * s3 / 5 - t) - Complex.I) / (t - (2 * s3 / 5 - t) + Complex.I)) *
      ((t - (-s3 / 2) - Complex.I) / (t - (-s3 / 2) + Complex.I))) *
      ((t - (4 * s3 / 15) + Complex.I / 2) / (t - (4 * s3 / 15) - Complex.I / 2)) := by
  have hI : Complex.I ^ 2 + 1 = 0 := by linear_combination Complex.I_sq
  rw [div_pow, neg_div_self Complex.I_ne_zero, neg_one_mul]
  simp only [neg_mul, neg_neg]; rw [div_mul_div_comm, div_mul_div_comm,
    div_eq_div_iff (pow_ne_zero 4 hm) (mul_ne_zero (mul_ne_zero h1 h2) h3)]
  linear_combination (-7 / 4 * Complex.I ^ 5 - 1 / 4 * Complex.I ^ 3 +
    28 / 375 * Complex.I * s3 ^ 4 + 46 / 15 * Complex.I * s3 * t ^ 3 + 12 * Complex.I * t ^ 4 +
    3 / 100 * Complex.I + s3 ^ 2 * (-51 / 50 * Complex.I ^ 3 - 77 / 500 * Complex.I) + t ^ 2 *
      (5 * Complex.I ^ 3 - 1 / 15 * Complex.I * s3 ^ 2 - 3 / 5 * Complex.I) + t * (-11 / 5 *
      Complex.I ^ 3 * s3 + 14 / 75 * Complex.I * s3 ^ 3 - 59 / 150 * Complex.I * s3)) * ht +
    (11 / 1200 * Complex.I ^ 5 + 51 / 1000 * Complex.I ^ 3 - 7 / 1875 * Complex.I * s3 ^ 2 -
      7 / 2000 * Complex.I + t * (-133 / 375 * Complex.I ^ 3 * s3 + 56 / 1875 * Complex.I * s3 ^ 3 +
      7 / 375 * Complex.I * s3)) * hs3' + (-1 / 16 * Complex.I ^ 5 + 71 / 400 * Complex.I ^ 3 -
    3 / 250 * Complex.I + t * (-137 / 120 * Complex.I ^ 3 * s3 + 263 / 3000 * Complex.I * s3)) * hI

/-- Exact one-magnon ABA eigenvector check for `(concreteOneMagnonLam, concreteOneMagnonRoot)`. -/
theorem concreteOneMagnon_eigenvector (j : Fin 3) :
    isoMonodromyForward permRep3 concreteOneMagnonLam j
        (nestedPropAmp 3 concreteOneMagnonLam concreteOneMagnonRoot) =
      (((concreteOneMagnonLam j + Complex.I / 2) /
          (concreteOneMagnonLam j - Complex.I / 2)) ^ 4) •
        nestedPropAmp 3 concreteOneMagnonLam concreteOneMagnonRoot := by
  let lam := concreteOneMagnonLam; let Lam := concreteOneMagnonRoot
  let mu : Fin 3 → ℂ := fun k ↦ (lam k + Complex.I / 2) / (lam k - Complex.I / 2)
  let s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ); let s7 : ℂ := ((Real.sqrt 7 : ℝ) : ℂ)
  have hsq : ∀ a : ℝ, 0 ≤ a → ((Real.sqrt a : ℝ) : ℂ) ^ 2 - (a : ℂ) = 0 := fun a ha ↦ by
    rw [sub_eq_zero, ← Complex.ofReal_pow, Real.sq_sqrt ha]
  have hs3' : s3 ^ 2 - 3 = 0 := by simpa [s3] using hsq 3 (by norm_num)
  have hs7' : s7 ^ 2 - 7 = 0 := by simpa [s7] using hsq 7 (by norm_num)
  have hI : Complex.I ^ 2 + 1 = 0 := by linear_combination Complex.I_sq
  have h0 : lam 0 = s3 / 5 + s7 / 10 := by simp [lam, concreteOneMagnonLam, s3, s7]
  have h1 : lam 1 = s3 / 5 - s7 / 10 := by simp [lam, concreteOneMagnonLam, s3, s7]
  have h2 : lam 2 = -s3 / 2 := by simp [lam, concreteOneMagnonLam, s3]
  have hR : Lam = 4 * s3 / 15 := by simp [Lam, concreteOneMagnonRoot, s3]
  have hsh : ∀ k, lam k - Complex.I / 2 ≠ 0 :=
    fun k ↦ ne_zero_of_im_ne_zero (by fin_cases k <;> simp [lam, concreteOneMagnonLam])
  have hah : ∀ k, lam k + Complex.I / 2 ≠ 0 :=
    fun k ↦ ne_zero_of_im_ne_zero (by fin_cases k <;> simp [lam, concreteOneMagnonLam])
  have hdI : ∀ a b, lam a - lam b + Complex.I ≠ 0 := fun a b ↦
    ne_zero_of_im_ne_zero (by fin_cases a <;> fin_cases b <;> simp [lam, concreteOneMagnonLam])
  have hRp : ∀ k, Lam - lam k + Complex.I / 2 ≠ 0 := fun k ↦ ne_zero_of_im_ne_zero
    (by fin_cases k <;> simp [lam, Lam, concreteOneMagnonLam, concreteOneMagnonRoot])
  have hRm : ∀ k, lam k - Lam - Complex.I / 2 ≠ 0 := fun k ↦ ne_zero_of_im_ne_zero
    (by fin_cases k <;> simp [lam, Lam, concreteOneMagnonLam, concreteOneMagnonRoot])
  have hsol : IsLiebWuSolution 4 3 1 mu lam (fun _ ↦ 1) (fun _ _ ↦ Lam) := by
    refine ⟨fun k ↦ ?_, fun r α ↦ ?_⟩
    · simp only [Nat.zero_lt_one, ↓reduceDIte, Fin.prod_univ_one, Fin.prod_univ_three]
      fin_cases k <;> dsimp
      · have ht0 : lam 0 ^ 2 - (2 * s3 / 5) * lam 0 + 1 / 20 = 0 := by
          rw [h0]; linear_combination -(1 / 25 : ℂ) * hs3' + (1 / 100 : ℂ) * hs7'
        have hw : lam 1 = 2 * s3 / 5 - lam 0 := by rw [h0, h1]; ring
        simpa [mu, hw, h2, hR] using concreteOneMagnon_quad_sol hs3' ht0 (hsh 0)
          (hw ▸ hdI 0 1) (h2 ▸ hdI 0 2) (hR ▸ hRm 0)
      · have ht1 : lam 1 ^ 2 - (2 * s3 / 5) * lam 1 + 1 / 20 = 0 := by
          rw [h1]; linear_combination -(1 / 25 : ℂ) * hs3' + (1 / 100 : ℂ) * hs7'
        have hw : lam 0 = 2 * s3 / 5 - lam 1 := by rw [h0, h1]; ring
        simpa [mu, hw, h2, hR, mul_assoc, mul_comm, mul_left_comm] using
          concreteOneMagnon_quad_sol hs3' ht1 (hsh 1) (hw ▸ hdI 1 0) (h2 ▸ hdI 1 2) (hR ▸ hRm 1)
      · have hcube : mu 2 ^ 3 = -1 := by
          have hm2 : -(s3 / 2) - Complex.I / 2 ≠ 0 := by simpa [h2, neg_div] using hsh 2
          dsimp [mu]; rw [h2, neg_div, div_pow, div_eq_iff (pow_ne_zero 3 hm2), neg_one_mul]
          linear_combination -(s3 / 4) * hs3' - (3 * s3 / 4) * hI
        rw [show mu 2 ^ 4 = -mu 2 from by
          rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, hcube, neg_one_mul]]
        dsimp [mu]; simp only [sub_self, zero_sub, zero_add, neg_div_self Complex.I_ne_zero]
        rw [mul_neg_one, neg_neg, div_mul_div_comm, div_mul_div_comm, ← neg_div,
          div_eq_div_iff (hsh 2) (mul_ne_zero (mul_ne_zero (hdI 2 0) (hdI 2 1)) (hRm 2)),
          h0, h1, h2, hR]
        linear_combination (-179 / 200 * Complex.I ^ 2 - 1127 / 3000 * s3 ^ 2 +
          23 / 3000 * s7 ^ 2 - 1127 / 1000) * hs3' + (23 / 1000 - 1 / 200 * Complex.I ^ 2) *
          hs7' + (1 / 2 * Complex.I ^ 2 - 161 / 50) * hI
    · obtain rfl : r = 0 := Subsingleton.elim r 0
      dsimp; rw [Fin.prod_univ_one]
      simp only [sub_self, zero_sub, zero_add, neg_div_self Complex.I_ne_zero, neg_neg, mul_one]
      rw [Fin.prod_univ_three, div_mul_div_comm, div_mul_div_comm, div_eq_one_iff_eq
          (mul_ne_zero (mul_ne_zero (hRp 0) (hRp 1)) (hRp 2)), h0, h1, h2, hR]
      linear_combination (-8 * Complex.I / 75) * hs3' + (Complex.I / 100) * hs7' +
        (-Complex.I / 4) * hI
  exact isoMonodromyForward_permRep3_nestedPropAmp mu lam Lam
    (fun k ↦ div_ne_zero (hah k) (hsh k)) hsol j

end Papers.arxiv_2205_03425

end
