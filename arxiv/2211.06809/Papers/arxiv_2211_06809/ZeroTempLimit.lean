module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bruno Hideki Fukushima-Kimura, Yoshinori Kamijima, Kazushi Kawamura, Akira Sakai,
"Stochastic optimization: Glauber dynamics versus stochastic cellular automata",
arXiv:2211.06809 (v1), https://arxiv.org/abs/2211.06809v1. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2211_06809.Dynamics

/-!
# Spectral Pinning Bound and Zero-Temperature SCA Gibbs Limit

Spectral lower bound $q_x \ge \lambda / 2$ (where $\lambda$ is the largest eigenvalue of $-J$),
subcube decomposition of the SCA pairwise Hamiltonian $H^{\mathrm{SCA}}_{J, h, q}(\sigma, \tau)$,
convergence $\lim_{\beta \to \infty} \|\pi^{\mathrm{SCA}}_{\beta, \boldsymbol{q}} -
\pi^{\mathrm{G}}_\infty\|_{\mathrm{TV}} = 0$ of the reversible pinned SCA Gibbs distribution to the
uniform ground-state distribution, and a quantitative adjacent-temperature total-variation
variation bound used in the logarithmic cooling schedule analysis of Theorem `\ref{thm:SAforSCA}`
of Fukushima-Kimura, Kamijima, Kawamura, and Sakai (`arXiv:2211.06809v1`).

## Main declarations

- **Spectral bound on $-J$**: `isingNegCouplingMaxEig`, `isingNegCouplingMaxEig_def`,
  `isingNegCouplingMaxEig_ge_eigenvalue`, `sum_neg_coupling_mul_le`.
- **Subcube decomposition & ground-state characterization**:
  `isingSCAPairEnergy_eq_subcube_avg_add`, `card_isingSubcube_eq`,
  `subcube_avg_isingHamiltonian`, `isingMinEnergy_le_isingSCAPairEnergy`,
  `isIsingGroundState_of_isingSCAPairEnergy_eq_isingMinEnergy`,
  `exists_card_isingSCAPairEnergy_eq_isingMinEnergy_const`.
- **Zero-temperature limit & adjacent-temperature TV bound**: `tendsto_isingSCAGibbsVec_atTop`,
  `tendsto_tvDistVec_isingSCAGibbsVec_atTop`, `exists_isingSCAGibbsVec_tvDist_sub_le`.

## Source correspondence

In `ISCIE.tex` (`\label{sec:MT}`, lines 273–290, Theorem
`\ref{thm:SAforSCA}`, referencing `[SCA21]`):
- Spectral pinning condition $q_x \ge \lambda / 2$:
  `isingNegCouplingMaxEig`, `sum_neg_coupling_mul_le`, `isingSCAPairEnergy_eq_subcube_avg_add`,
  `isingMinEnergy_le_isingSCAPairEnergy`,
  `isIsingGroundState_of_isingSCAPairEnergy_eq_isingMinEnergy`,
  `exists_card_isingSCAPairEnergy_eq_isingMinEnergy_const`.
- Zero-temperature equilibrium limit $\pi^{\mathrm{SCA}}_{\beta, \boldsymbol{q}} \to
  \pi^{\mathrm{G}}_\infty$ and adjacent-temperature TV variation bound:
  `tendsto_isingSCAGibbsVec_atTop`, `tendsto_tvDistVec_isingSCAGibbsVec_atTop`,
  `exists_isingSCAGibbsVec_tvDist_sub_le`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2211_06809

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology InnerProductSpace

/-! ### 1. Largest eigenvalue of $-J$ and Rayleigh quotient bound -/

section SpectralBound
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Largest real eigenvalue $\lambda = \lambda_{\max}(-J)$ of the negated coupling matrix $-J$,
defined as `0` when $V$ is empty. -/
noncomputable def isingNegCouplingMaxEig (J : Matrix V V ℝ) (hJ : J.IsSymm) : ℝ := by
  classical
  exact if hV : Nonempty V then
    let _ := hV
    Finset.univ.sup' Finset.univ_nonempty (isHermitian_iff_isSymm.mpr hJ.neg).eigenvalues
  else 0

/-- Definitional unfolding of `isingNegCouplingMaxEig`. -/
theorem isingNegCouplingMaxEig_def (J : Matrix V V ℝ) (hJ : J.IsSymm) :
    isingNegCouplingMaxEig J hJ = by
      classical
      exact if hV : Nonempty V then
        let _ := hV
        Finset.univ.sup' Finset.univ_nonempty (isHermitian_iff_isSymm.mpr hJ.neg).eigenvalues
      else 0 := rfl

/-- Every eigenvalue of $-J$ is bounded above by `isingNegCouplingMaxEig J hJ`. -/
theorem isingNegCouplingMaxEig_ge_eigenvalue (J : Matrix V V ℝ) (hJ : J.IsSymm) (i : V) :
    (isHermitian_iff_isSymm.mpr hJ.neg).eigenvalues i ≤ isingNegCouplingMaxEig J hJ := by
  have hV : Nonempty V := ⟨i⟩
  rw [isingNegCouplingMaxEig_def]
  split_ifs
  exact Finset.le_sup' (isHermitian_iff_isSymm.mpr hJ.neg).eigenvalues (Finset.mem_univ i)

private lemma neg_coupling_quadratic_eq_eigensum (J : Matrix V V ℝ) (hJ : J.IsSymm) (v : V → ℝ) :
    let hA := isHermitian_iff_isSymm.mpr hJ.neg
    let c := fun i : V ↦ hA.eigenvectorBasis.repr (WithLp.toLp 2 v) i
    (∑ x : V, ∑ y : V, (-J) x y * v x * v y = ∑ i : V, hA.eigenvalues i * c i ^ 2) ∧
      (∑ x : V, v x ^ 2 = ∑ i : V, c i ^ 2) := by
  intro hA c
  let b := hA.eigenvectorBasis
  let w : EuclideanSpace ℝ V := WithLp.toLp 2 v
  have hw : ∑ i : V, c i • b i = w := b.sum_repr w
  have hv_expand : v = ∑ i : V, c i • ⇑(b i) := by
    ext x
    have hx := congrArg (fun z : EuclideanSpace ℝ V ↦ z x) hw
    simpa [w, c] using hx.symm
  have hmul : (-J) *ᵥ v = ∑ i : V, (c i * hA.eigenvalues i) • ⇑(b i) := by
    rw [hv_expand, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis, smul_smul]
  have hmul_lp : WithLp.toLp 2 ((-J) *ᵥ v) = ∑ i : V, (c i * hA.eigenvalues i) • b i := by
    ext x
    have hx := congrArg (fun f : V → ℝ ↦ f x) hmul
    simpa using hx
  have hquad : ∑ x : V, ∑ y : V, (-J) x y * v x * v y = ⟪w, WithLp.toLp 2 ((-J) *ᵥ v)⟫_ℝ := by
    rw [EuclideanSpace.inner_toLp_toLp]
    simp only [star_trivial, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have hquad_eig : ⟪w, WithLp.toLp 2 ((-J) *ᵥ v)⟫_ℝ = ∑ i : V, hA.eigenvalues i * c i ^ 2 := by
    conv_lhs => rw [← hw, hmul_lp]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
    · intro j _ hji; rw [b.orthonormal.2 hji]; simp
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hnorm_eig : ⟪w, w⟫_ℝ = ∑ i : V, c i ^ 2 := by
    conv_lhs => rw [← hw]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
    · intro j _ hji; rw [b.orthonormal.2 hji]; simp
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hnorm_v : ⟪w, w⟫_ℝ = ∑ x : V, v x ^ 2 := by
    rw [EuclideanSpace.inner_toLp_toLp]
    simp only [star_trivial, dotProduct, sq]
  exact ⟨hquad.trans hquad_eig, hnorm_v.symm.trans hnorm_eig⟩

/-- Rayleigh quotient upper bound for $-J$: for every $v : V \to \mathbb{R}$,
$\langle v, (-J) v \rangle \le \lambda_{\max}(-J) \|v\|_2^2$. -/
theorem sum_neg_coupling_mul_le (J : Matrix V V ℝ) (hJ : J.IsSymm) (v : V → ℝ) :
    ∑ x : V, ∑ y : V, (-J) x y * v x * v y ≤ isingNegCouplingMaxEig J hJ * ∑ x : V, v x ^ 2 := by
  obtain ⟨hquad, hnorm⟩ := neg_coupling_quadratic_eq_eigensum J hJ v
  rw [hquad, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (isingNegCouplingMaxEig_ge_eigenvalue J hJ i) (sq_nonneg _)

end SpectralBound

/-! ### 2. Subcube decomposition of `isingSCAPairEnergy` and spectral pinning bound -/

section SubcubeDecomposition
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Algebraic decomposition of `isingSCAPairEnergy J h q σ τ` into the mean-spin energy on
$u = (s(\sigma) + s(\tau))/2$, the pinning surplus $\sum_x (q_x - \lambda/2) v_x^2$, and the
spectral gap term $\frac{1}{2}(\lambda \|v\|_2^2 - \langle v, (-J)v\rangle)$ for
$v = (s(\sigma) - s(\tau))/2$. -/
theorem isingSCAPairEnergy_eq_subcube_avg_add {J : Matrix V V ℝ} (h q : V → ℝ)
    (σ τ : V → Bool) (hJ : J.IsSymm) :
    let u : V → ℝ := fun x ↦ (isingSpin (σ x) + isingSpin (τ x)) / 2
    let v : V → ℝ := fun x ↦ (isingSpin (σ x) - isingSpin (τ x)) / 2
    isingSCAPairEnergy J h q σ τ =
      (-(1 / 2 : ℝ) * ∑ x : V, ∑ y : V, J x y * u x * u y - ∑ x : V, h x * u x) +
        ∑ x : V, (q x - isingNegCouplingMaxEig J hJ / 2) * v x ^ 2 +
        (1 / 2 : ℝ) *
          (isingNegCouplingMaxEig J hJ * ∑ x : V, v x ^ 2 -
            ∑ x : V, ∑ y : V, (-J) x y * v x * v y) := by
  intro u v
  have hcross : ∑ x : V, ∑ y : V, J x y * v x * u y = ∑ x : V, ∑ y : V, J x y * u x * v y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hJ.apply y x]; ring
  have hquad : -(1 / 2 : ℝ) * (∑ x : V, ∑ y : V, J x y * isingSpin (σ x) * isingSpin (τ y)) =
      -(1 / 2 : ℝ) * (∑ x : V, ∑ y : V, J x y * u x * u y) -
        (1 / 2 : ℝ) * (∑ x : V, ∑ y : V, (-J) x y * v x * v y) := by
    have hterm : ∑ x : V, ∑ y : V, J x y * isingSpin (σ x) * isingSpin (τ y) =
        (∑ x : V, ∑ y : V, J x y * u x * u y) - (∑ x : V, ∑ y : V, J x y * v x * v y) +
          (∑ x : V, ∑ y : V, J x y * v x * u y) - (∑ x : V, ∑ y : V, J x y * u x * v y) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [u, v]; ring
    rw [hterm, hcross]
    simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
    ring
  have hpin : (1 / 2 : ℝ) * (∑ x : V, q x * (1 - isingSpin (σ x) * isingSpin (τ x))) =
      ∑ x : V, q x * v x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hs1 : isingSpin (σ x) ^ 2 = 1 := isingSpin_sq (σ x)
    have hs2 : isingSpin (τ x) ^ 2 = 1 := isingSpin_sq (τ x)
    dsimp only [v]
    calc (1 / 2 : ℝ) * (q x * (1 - isingSpin (σ x) * isingSpin (τ x))) =
          q x * ((isingSpin (σ x) ^ 2 + isingSpin (τ x) ^ 2) / 2 -
            isingSpin (σ x) * isingSpin (τ x)) / 2 := by rw [hs1, hs2]; ring
      _ = q x * ((isingSpin (σ x) - isingSpin (τ x)) / 2) ^ 2 := by ring
  have hext : (1 / 2 : ℝ) * (∑ x : V, h x * (isingSpin (σ x) + isingSpin (τ x))) =
      ∑ x : V, h x * u x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; dsimp only [u]; ring
  rw [isingSCAPairEnergy_def, hquad, hpin, hext]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

private lemma card_filter_eq_on (P : V → Prop) [DecidablePred P] (σ : V → Bool) :
    (Finset.univ.filter (fun η : V → Bool ↦ ∀ x, P x → η x = σ x)).card =
      2 ^ (Finset.univ.filter (fun x : V ↦ ¬ P x)).card := by
  let D := Finset.univ.filter (fun x : V ↦ ¬ P x)
  let S := Finset.univ.filter (fun η : V → Bool ↦ ∀ x, P x → η x = σ x)
  have hbij : S.card = (Finset.univ : Finset (D → Bool)).card := by
    refine Finset.card_bij (fun η _ (d : D) ↦ η d.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro η₁ h₁ η₂ h₂ heq
      ext x
      by_cases hPx : P x
      · rw [(Finset.mem_filter.mp h₁).2 x hPx, (Finset.mem_filter.mp h₂).2 x hPx]
      · have hxD : x ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hPx⟩
        exact congrFun heq ⟨x, hxD⟩
    · intro f _
      refine ⟨fun x ↦ if hx : P x then σ x else
        f ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hPx ↦ by dsimp only; split_ifs; rfl⟩, ?_⟩
      ext ⟨x, hx⟩
      have hPx : ¬ P x := (Finset.mem_filter.mp hx).2
      simp [hPx]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-- Cardinality of the agreement subcube
$S(\sigma, \tau) = \{\eta \in \mathrm{Bool}^V \mid \forall x,\, \sigma_x = \tau_x \Rightarrow
\eta_x = \sigma_x\}$. -/
theorem card_isingSubcube_eq (σ τ : V → Bool) :
    (Finset.univ.filter (fun η : V → Bool ↦ ∀ x, σ x = τ x → η x = σ x)).card =
      2 ^ (Finset.univ.filter (fun x : V ↦ σ x ≠ τ x)).card :=
  card_filter_eq_on (fun x ↦ σ x = τ x) σ

private lemma sum_eq_zero_of_involution {α : Type*} (s : Finset α) (f : α → α) (g : α → ℝ)
    (hf_mem : ∀ a ∈ s, f a ∈ s) (hf_inv : ∀ a ∈ s, f (f a) = a)
    (hg_neg : ∀ a ∈ s, g (f a) = -g a) : ∑ a ∈ s, g a = 0 := by
  have h1 : ∑ a ∈ s, g (f a) = ∑ a ∈ s, g a := by
    refine Finset.sum_bij (fun a _ ↦ f a) hf_mem ?_ ?_ (fun _ _ ↦ rfl)
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [← hf_inv a₁ ha₁, ← hf_inv a₂ ha₂, heq]
    · intro b hb
      exact ⟨f b, hf_mem b hb, hf_inv b hb⟩
  have h2 : ∑ a ∈ s, g (f a) = -∑ a ∈ s, g a := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hg_neg
  linarith

private lemma sum_subcube_isingSpin (σ τ : V → Bool) (x : V) :
    let S := Finset.univ.filter (fun η : V → Bool ↦ ∀ z, σ z = τ z → η z = σ z)
    ∑ η ∈ S, isingSpin (η x) = (S.card : ℝ) * ((isingSpin (σ x) + isingSpin (τ x)) / 2) := by
  intro S
  by_cases hst : σ x = τ x
  · have hconst : ∀ η ∈ S, isingSpin (η x) = (isingSpin (σ x) + isingSpin (τ x)) / 2 := by
      intro η hη
      rw [(Finset.mem_filter.mp hη).2 x hst, hst]; ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  · have hu : (isingSpin (σ x) + isingSpin (τ x)) / 2 = 0 := by
      cases h1 : σ x <;> cases h2 : τ x <;> simp_all
    rw [hu, mul_zero]
    refine sum_eq_zero_of_involution S (fun η ↦ isingFlipSite η x) (fun η ↦ isingSpin (η x))
      ?_ (fun η _ ↦ isingFlipSite_isingFlipSite η x) (fun η _ ↦ by simp)
    intro η hη
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hsz ↦ ?_⟩
    have hzx : z ≠ x := fun h ↦ hst (h ▸ hsz)
    rw [isingFlipSite_ne η hzx, (Finset.mem_filter.mp hη).2 z hsz]

private lemma sum_subcube_isingSpin_mul (J : Matrix V V ℝ) (hdiag : ∀ x : V, J x x = 0)
    (σ τ : V → Bool) (x y : V) :
    let S := Finset.univ.filter (fun η : V → Bool ↦ ∀ z, σ z = τ z → η z = σ z)
    let u : V → ℝ := fun z ↦ (isingSpin (σ z) + isingSpin (τ z)) / 2
    ∑ η ∈ S, J x y * isingSpin (η x) * isingSpin (η y) = (S.card : ℝ) * (J x y * u x * u y) := by
  intro S u
  by_cases hxy : x = y
  · subst hxy; simp [hdiag x]
  by_cases hstx : σ x = τ x
  · by_cases hsty : σ y = τ y
    · have hconst : ∀ η ∈ S, J x y * isingSpin (η x) * isingSpin (η y) = J x y * u x * u y := by
        intro η hη
        rw [(Finset.mem_filter.mp hη).2 x hstx, (Finset.mem_filter.mp hη).2 y hsty]
        dsimp only [u]; rw [hstx, hsty]; ring
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    · have huy : u y = 0 := by dsimp only [u]; cases h1 : σ y <;> cases h2 : τ y <;> simp_all
      rw [huy, mul_zero, mul_zero]
      refine sum_eq_zero_of_involution S (fun η ↦ isingFlipSite η y)
        (fun η ↦ J x y * isingSpin (η x) * isingSpin (η y))
        ?_ (fun η _ ↦ isingFlipSite_isingFlipSite η y)
        (fun η _ ↦ by simp [isingFlipSite_ne η hxy])
      intro η hη
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hsz ↦ ?_⟩
      have hzy : z ≠ y := fun h ↦ hsty (h ▸ hsz)
      rw [isingFlipSite_ne η hzy, (Finset.mem_filter.mp hη).2 z hsz]
  · have hux : u x = 0 := by dsimp only [u]; cases h1 : σ x <;> cases h2 : τ x <;> simp_all
    rw [hux, mul_zero, zero_mul, mul_zero]
    refine sum_eq_zero_of_involution S (fun η ↦ isingFlipSite η x)
      (fun η ↦ J x y * isingSpin (η x) * isingSpin (η y))
      ?_ (fun η _ ↦ isingFlipSite_isingFlipSite η x)
      (fun η _ ↦ by simp [isingFlipSite_ne η (Ne.symm hxy)])
    intro η hη
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hsz ↦ ?_⟩
    have hzx : z ≠ x := fun h ↦ hstx (h ▸ hsz)
    rw [isingFlipSite_ne η hzx, (Finset.mem_filter.mp hη).2 z hsz]

/-- Average of `isingHamiltonian J h` over the agreement subcube $S(\sigma, \tau)$ equals the
Ising energy evaluated at the midpoint vector $u_x = (s(\sigma_x) + s(\tau_x))/2$. -/
theorem subcube_avg_isingHamiltonian {J : Matrix V V ℝ} (h : V → ℝ) (σ τ : V → Bool)
    (hdiag : ∀ x : V, J x x = 0) :
    let S := Finset.univ.filter (fun η : V → Bool ↦ ∀ x, σ x = τ x → η x = σ x)
    let u : V → ℝ := fun x ↦ (isingSpin (σ x) + isingSpin (τ x)) / 2
    (∑ η ∈ S, isingHamiltonian J h η) / (S.card : ℝ) =
      -(1 / 2 : ℝ) * ∑ x : V, ∑ y : V, J x y * u x * u y - ∑ x : V, h x * u x := by
  intro S u
  have hσS : σ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ σ, fun _ _ ↦ rfl⟩
  have hcard_ne : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨σ, hσS⟩)).ne'
  rw [div_eq_iff hcard_ne]
  simp only [isingHamiltonian_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hquad : ∑ x : V, ∑ η ∈ S, ∑ y : V, J x y * isingSpin (η x) * isingSpin (η y) =
      (S.card : ℝ) * ∑ x : V, ∑ y : V, J x y * u x * u y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ sum_subcube_isingSpin_mul J hdiag σ τ x y
  have hlin : ∑ η ∈ S, ∑ x : V, h x * isingSpin (η x) = (S.card : ℝ) * ∑ x : V, h x * u x := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum, sum_subcube_isingSpin σ τ x]; ring
  rw [hquad, hlin]; ring

private lemma subcube_avg_ge_isingMinEnergy {J : Matrix V V ℝ} (h : V → ℝ) (σ τ : V → Bool)
    (hdiag : ∀ x : V, J x x = 0) :
    let u : V → ℝ := fun x ↦ (isingSpin (σ x) + isingSpin (τ x)) / 2
    isingMinEnergy J h ≤
      -(1 / 2 : ℝ) * ∑ x : V, ∑ y : V, J x y * u x * u y - ∑ x : V, h x * u x := by
  intro u
  let S := Finset.univ.filter (fun η : V → Bool ↦ ∀ x, σ x = τ x → η x = σ x)
  have hσS : σ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ σ, fun _ _ ↦ rfl⟩
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨σ, hσS⟩)
  rw [← subcube_avg_isingHamiltonian h σ τ hdiag, le_div_iff₀ hcard_pos]
  calc isingMinEnergy J h * (S.card : ℝ) = ∑ _η ∈ S, isingMinEnergy J h := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ η ∈ S, isingHamiltonian J h η :=
        Finset.sum_le_sum fun η _ ↦ isingMinEnergy_le J h η

/-- Under the spectral pinning condition $q_x \ge \lambda_{\max}(-J) / 2$, the pairwise SCA
energy $H^{\mathrm{SCA}}_{J, h, q}(\sigma, \tau)$ is bounded below by `isingMinEnergy J h`. -/
theorem isingMinEnergy_le_isingSCAPairEnergy {J : Matrix V V ℝ} (h q : V → ℝ)
    (σ τ : V → Bool) (hJ : J.IsSymm) (hdiag : ∀ x : V, J x x = 0)
    (hq : ∀ x : V, isingNegCouplingMaxEig J hJ / 2 ≤ q x) :
    isingMinEnergy J h ≤ isingSCAPairEnergy J h q σ τ := by
  rw [isingSCAPairEnergy_eq_subcube_avg_add h q σ τ hJ]
  have h1 := subcube_avg_ge_isingMinEnergy h σ τ hdiag
  have h2 : 0 ≤ ∑ x : V, (q x - isingNegCouplingMaxEig J hJ / 2) *
      ((isingSpin (σ x) - isingSpin (τ x)) / 2) ^ 2 :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (sub_nonneg.mpr (hq x)) (sq_nonneg _)
  have h3 : 0 ≤ (1 / 2 : ℝ) * (isingNegCouplingMaxEig J hJ *
      ∑ x : V, ((isingSpin (σ x) - isingSpin (τ x)) / 2) ^ 2 -
      ∑ x : V, ∑ y : V, (-J) x y * ((isingSpin (σ x) - isingSpin (τ x)) / 2) *
        ((isingSpin (σ y) - isingSpin (τ y)) / 2)) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (sum_neg_coupling_mul_le J hJ _))
  linarith

/-- Under $q_x \ge \lambda_{\max}(-J) / 2$, any pair $(\sigma, \tau)$ achieving the minimum SCA
pair energy `isingMinEnergy J h` must have $\sigma$ as a ground state of `isingHamiltonian J h`. -/
theorem isIsingGroundState_of_isingSCAPairEnergy_eq_isingMinEnergy {J : Matrix V V ℝ}
    (h q : V → ℝ) {σ τ : V → Bool} (hJ : J.IsSymm) (hdiag : ∀ x : V, J x x = 0)
    (hq : ∀ x : V, isingNegCouplingMaxEig J hJ / 2 ≤ q x)
    (heq : isingSCAPairEnergy J h q σ τ = isingMinEnergy J h) :
    IsIsingGroundState J h σ := by
  let S := Finset.univ.filter (fun η : V → Bool ↦ ∀ x, σ x = τ x → η x = σ x)
  have hσS : σ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ σ, fun _ _ ↦ rfl⟩
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨σ, hσS⟩)
  have h1 := subcube_avg_ge_isingMinEnergy h σ τ hdiag
  have h2 : 0 ≤ ∑ x : V, (q x - isingNegCouplingMaxEig J hJ / 2) *
      ((isingSpin (σ x) - isingSpin (τ x)) / 2) ^ 2 :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (sub_nonneg.mpr (hq x)) (sq_nonneg _)
  have h3 : 0 ≤ (1 / 2 : ℝ) * (isingNegCouplingMaxEig J hJ *
      ∑ x : V, ((isingSpin (σ x) - isingSpin (τ x)) / 2) ^ 2 -
      ∑ x : V, ∑ y : V, (-J) x y * ((isingSpin (σ x) - isingSpin (τ x)) / 2) *
        ((isingSpin (σ y) - isingSpin (τ y)) / 2)) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (sum_neg_coupling_mul_le J hJ _))
  have hdecomp := isingSCAPairEnergy_eq_subcube_avg_add h q σ τ hJ
  have havg_eq : (∑ η ∈ S, isingHamiltonian J h η) / (S.card : ℝ) = isingMinEnergy J h := by
    rw [subcube_avg_isingHamiltonian h σ τ hdiag]; linarith
  have hsum_zero : ∑ η ∈ S, (isingHamiltonian J h η - isingMinEnergy J h) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      (div_eq_iff hcard_pos.ne').mp havg_eq, mul_comm, sub_self]
  have hσ_eq := (Finset.sum_eq_zero_iff_of_nonneg fun η _ ↦
    sub_nonneg.mpr (isingMinEnergy_le J h η)).mp hsum_zero σ hσS
  exact isIsingGroundState_iff_eq_isingMinEnergy.mpr (sub_eq_zero.mp hσ_eq)

private lemma neg_coupling_mulVec_of_rayleigh_eq (J : Matrix V V ℝ) (hJ : J.IsSymm) (v : V → ℝ)
    (heq : ∑ x : V, ∑ y : V, (-J) x y * v x * v y =
      isingNegCouplingMaxEig J hJ * ∑ x : V, v x ^ 2) :
    (-J) *ᵥ v = isingNegCouplingMaxEig J hJ • v := by
  let hA := isHermitian_iff_isSymm.mpr hJ.neg
  let b := hA.eigenvectorBasis
  let c := fun i : V ↦ b.repr (WithLp.toLp 2 v) i
  obtain ⟨hquad, hnorm⟩ := neg_coupling_quadratic_eq_eigensum J hJ v
  have hsum : ∑ i : V, (isingNegCouplingMaxEig J hJ - hA.eigenvalues i) * c i ^ 2 = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← hnorm, ← hquad]; linarith
  have hc_eig : ∀ i : V, hA.eigenvalues i * c i = isingNegCouplingMaxEig J hJ * c i := by
    intro i
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (isingNegCouplingMaxEig_ge_eigenvalue J hJ j)) (sq_nonneg _)).mp
      hsum i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hterm with hlam | hc0
    · rw [sub_eq_zero.mp hlam]
    · rw [sq_eq_zero_iff.mp hc0, mul_zero, mul_zero]
  have hw : ∑ i : V, c i • b i = WithLp.toLp 2 v := b.sum_repr (WithLp.toLp 2 v)
  have hv_expand : v = ∑ i : V, c i • ⇑(b i) := by
    ext x; simpa [c] using (congrArg (fun z : EuclideanSpace ℝ V ↦ z x) hw).symm
  rw [hv_expand, Matrix.mulVec_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [b]
  rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis, smul_smul, smul_smul,
    mul_comm (c i), hc_eig i]

private lemma eq_of_isingSCAPairEnergy_eq_isingMinEnergy_of_pos {J : Matrix V V ℝ}
    {h q : V → ℝ} {σ τ : V → Bool} (hJ : J.IsSymm) (hdiag : ∀ x : V, J x x = 0)
    (hq : ∀ x : V, isingNegCouplingMaxEig J hJ / 2 ≤ q x)
    (hlam : 0 < isingNegCouplingMaxEig J hJ)
    (heq : isingSCAPairEnergy J h q σ τ = isingMinEnergy J h) : τ = σ := by
  by_contra hne
  let u : V → ℝ := fun x ↦ (isingSpin (σ x) + isingSpin (τ x)) / 2
  let v : V → ℝ := fun x ↦ (isingSpin (σ x) - isingSpin (τ x)) / 2
  let S := Finset.univ.filter (fun η : V → Bool ↦ ∀ x, σ x = τ x → η x = σ x)
  have hσS : σ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ σ, fun _ _ ↦ rfl⟩
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨σ, hσS⟩)
  have h1 := subcube_avg_ge_isingMinEnergy h σ τ hdiag
  have h2 : 0 ≤ ∑ x : V, (q x - isingNegCouplingMaxEig J hJ / 2) * v x ^ 2 :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (sub_nonneg.mpr (hq x)) (sq_nonneg _)
  have h3 : 0 ≤ (1 / 2 : ℝ) * (isingNegCouplingMaxEig J hJ * ∑ x : V, v x ^ 2 -
      ∑ x : V, ∑ y : V, (-J) x y * v x * v y) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (sum_neg_coupling_mul_le J hJ v))
  have hdecomp := isingSCAPairEnergy_eq_subcube_avg_add h q σ τ hJ
  have havg_eq : (∑ η ∈ S, isingHamiltonian J h η) / (S.card : ℝ) = isingMinEnergy J h := by
    rw [subcube_avg_isingHamiltonian h σ τ hdiag]; linarith
  have hray_eq : ∑ x : V, ∑ y : V, (-J) x y * v x * v y =
      isingNegCouplingMaxEig J hJ * ∑ x : V, v x ^ 2 := by linarith
  have heig := neg_coupling_mulVec_of_rayleigh_eq J hJ v hray_eq
  have hsum_zero : ∑ η ∈ S, (isingHamiltonian J h η - isingMinEnergy J h) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      (div_eq_iff hcard_pos.ne').mp havg_eq, mul_comm, sub_self]
  have hS_min : ∀ η ∈ S, isingHamiltonian J h η = isingMinEnergy J h := fun η hη ↦
    sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun ζ _ ↦
      sub_nonneg.mpr (isingMinEnergy_le J h ζ)).mp hsum_zero η hη)
  have hcross_v : ∀ y : V, v y * (∑ x : V, J y x * u x + h y) =
      isingNegCouplingMaxEig J hJ * v y ^ 2 := by
    intro y
    by_cases hvy : v y = 0
    · simp [hvy]
    · have hsty : σ y ≠ τ y := fun heq_y ↦ hvy (by dsimp only [v]; rw [heq_y]; ring)
      have hflipS : isingFlipSite σ y ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hsz ↦ ?_⟩
        rw [isingFlipSite_ne σ (fun hzy ↦ hsty (by subst hzy; exact hsz))]
      have hdiff := isingHamiltonian_isingFlipSite_sub h σ hJ (hdiag y)
      rw [hS_min _ hflipS, hS_min _ hσS, sub_self, isingCavityField_def] at hdiff
      have hcav : ∑ x : V, J y x * isingSpin (σ x) + h y = 0 := by
        rcases mul_eq_zero.mp hdiff.symm with h0 | hs0
        · exact (mul_eq_zero.mp h0).resolve_left two_ne_zero
        · exfalso; cases hsy : σ y <;> simp [hsy] at hs0
      have hJv : ∑ x : V, J y x * v x = -(isingNegCouplingMaxEig J hJ * v y) := by
        have hy := congrFun heig y
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.neg_apply,
          neg_mul, Finset.sum_neg_distrib] at hy
        linarith
      have hu_eq : ∑ x : V, J y x * u x + h y = isingNegCouplingMaxEig J hJ * v y := by
        have hsplit : ∑ x : V, J y x * isingSpin (σ x) =
            (∑ x : V, J y x * u x) + ∑ x : V, J y x * v x := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          dsimp only [u, v]; ring
        linarith
      rw [hu_eq]; ring
  have hHσ : isingHamiltonian J h σ =
      isingMinEnergy J h - (1 / 2 : ℝ) * isingNegCouplingMaxEig J hJ * ∑ x : V, v x ^ 2 := by
    have hH_exp : isingHamiltonian J h σ =
        (-(1 / 2 : ℝ) * ∑ x : V, ∑ y : V, J x y * u x * u y - ∑ x : V, h x * u x) -
          ∑ y : V, v y * (∑ x : V, J y x * u x + h y) +
          (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, (-J) x y * v x * v y := by
      rw [isingHamiltonian_def]
      have hcross_uv : ∑ x : V, ∑ y : V, J x y * u x * v y =
          ∑ y : V, ∑ x : V, J y x * u x * v y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hJ.apply y x]
      have hquad_uv : ∑ x : V, ∑ y : V, J x y * isingSpin (σ x) * isingSpin (σ y) =
          (∑ x : V, ∑ y : V, J x y * u x * u y) + 2 * (∑ y : V, ∑ x : V, J y x * u x * v y) -
            ∑ x : V, ∑ y : V, (-J) x y * v x * v y := by
        have h1' : ∑ x : V, ∑ y : V, J x y * isingSpin (σ x) * isingSpin (σ y) =
            (∑ x : V, ∑ y : V, J x y * u x * u y) + (∑ x : V, ∑ y : V, J x y * u x * v y) +
              (∑ x : V, ∑ y : V, J x y * v x * u y) + ∑ x : V, ∑ y : V, J x y * v x * v y := by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          dsimp only [u, v]; ring
        have h2' : ∑ x : V, ∑ y : V, J x y * v x * u y = ∑ y : V, ∑ x : V, J y x * u x * v y := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hJ.apply y x]; ring
        rw [h1', hcross_uv, h2']
        simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]; ring
      have hlin_uv : ∑ x : V, h x * isingSpin (σ x) =
          (∑ x : V, h x * u x) + ∑ y : V, v y * h y := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_; dsimp only [u, v]; ring
      have h1'' : -(1 / 2 : ℝ) * (∑ x : V, ∑ y : V, J x y * u x * u y +
          2 * ∑ y : V, ∑ x : V, J y x * u x * v y - ∑ x : V, ∑ y : V, (-J) x y * v x * v y) =
          -(1 / 2 : ℝ) * ∑ x : V, ∑ y : V, J x y * u x * u y -
            (∑ y : V, ∑ x : V, v y * (J y x * u x)) +
            (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, (-J) x y * v x * v y := by
        have h2'' : ∑ y : V, ∑ x : V, J y x * u x * v y =
            ∑ y : V, ∑ x : V, v y * (J y x * u x) :=
          Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
        rw [h2'']; ring
      have h3'' : (∑ y : V, ∑ x : V, v y * (J y x * u x)) + ∑ y : V, v y * h y =
          ∑ y : V, v y * (∑ x : V, J y x * u x + h y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ by rw [mul_add, Finset.mul_sum]
      rw [hquad_uv, hlin_uv, h1'']; linarith
    have hcross_sum : ∑ y : V, v y * (∑ x : V, J y x * u x + h y) =
        isingNegCouplingMaxEig J hJ * ∑ y : V, v y ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ hcross_v y
    have havg_u : -(1 / 2 : ℝ) * ∑ x : V, ∑ y : V, J x y * u x * u y - ∑ x : V, h x * u x =
        isingMinEnergy J h := by
      rw [← subcube_avg_isingHamiltonian h σ τ hdiag]; exact havg_eq
    rw [hH_exp, havg_u, hray_eq, hcross_sum]; ring
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hne
  have hvx₀ : 0 < v x₀ ^ 2 := by
    have hne0 : v x₀ ≠ 0 := by
      dsimp only [v]; cases h1 : σ x₀ <;> cases h2 : τ x₀ <;> simp [h1, h2] at hx₀ ⊢; norm_num
    exact sq_pos_of_ne_zero hne0
  have hvsum : 0 < ∑ x : V, v x ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨x₀, Finset.mem_univ x₀, hvx₀⟩
  have hlt : isingHamiltonian J h σ < isingMinEnergy J h := by
    rw [hHσ]; nlinarith
  exact not_lt_of_ge (isingMinEnergy_le J h σ) hlt

private lemma eq_zero_of_isingNegCouplingMaxEig_nonpos {J : Matrix V V ℝ} (hJ : J.IsSymm)
    (hdiag : ∀ x : V, J x x = 0) (hlam : isingNegCouplingMaxEig J hJ ≤ 0) : J = 0 := by
  let hA := isHermitian_iff_isSymm.mpr hJ.neg
  have htr : ∑ i : V, hA.eigenvalues i = 0 := by
    simpa [Matrix.trace, hdiag] using hA.trace_eq_sum_eigenvalues.symm
  have heig0 : hA.eigenvalues = 0 := by
    ext i
    exact (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦
      (isingNegCouplingMaxEig_ge_eigenvalue J hJ j).trans hlam).mp htr i (Finset.mem_univ i)
  exact neg_eq_zero.mp (hA.eigenvalues_eq_zero_iff.mp heig0)

private lemma mem_partnerFinset_zero_iff {h q : V → ℝ} (hq : ∀ x : V, 0 ≤ q x)
    {σ τ : V → Bool} (hσ : σ ∈ isingGroundStateFinset (0 : Matrix V V ℝ) h) :
    isingSCAPairEnergy (0 : Matrix V V ℝ) h q σ τ = isingMinEnergy (0 : Matrix V V ℝ) h ↔
      ∀ x : V, ¬ (h x = 0 ∧ q x = 0) → τ x = σ x := by
  let E₀ := isingMinEnergy (0 : Matrix V V ℝ) h
  have hσE : isingHamiltonian (0 : Matrix V V ℝ) h σ = E₀ :=
    isIsingGroundState_iff_eq_isingMinEnergy.mp (mem_isingGroundStateFinset_iff.mp hσ)
  have hpair : isingSCAPairEnergy (0 : Matrix V V ℝ) h q σ τ =
      (1 / 2 : ℝ) * (isingHamiltonian (0 : Matrix V V ℝ) h σ +
        isingHamiltonian (0 : Matrix V V ℝ) h τ) +
        (1 / 2 : ℝ) * ∑ x : V, q x * (1 - isingSpin (σ x) * isingSpin (τ x)) := by
    rw [isingSCAPairEnergy_def, isingHamiltonian_def, isingHamiltonian_def]
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, zero_sub]
    have h1 : (1 / 2 : ℝ) * (-∑ i : V, h i * isingSpin (σ i) + -∑ i : V, h i * isingSpin (τ i)) =
        -(1 / 2 : ℝ) * ∑ i : V, h i * (isingSpin (σ i) + isingSpin (τ i)) := by
      rw [← neg_add, ← Finset.sum_add_distrib]
      have h2 : ∑ i : V, h i * (isingSpin (σ i) + isingSpin (τ i)) =
          ∑ i : V, (h i * isingSpin (σ i) + h i * isingSpin (τ i)) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h2]; ring
    linarith
  have hspin_le : ∀ x : V, 0 ≤ 1 - isingSpin (σ x) * isingSpin (τ x) := fun x ↦ by
    cases σ x <;> cases τ x <;> norm_num
  constructor
  · intro heq x hx
    have hτE : isingHamiltonian (0 : Matrix V V ℝ) h τ = E₀ := by
      have hτge := isingMinEnergy_le (0 : Matrix V V ℝ) h τ
      have hqge : 0 ≤ (1 / 2 : ℝ) * ∑ y : V, q y * (1 - isingSpin (σ y) * isingSpin (τ y)) :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ ↦ mul_nonneg (hq y) (hspin_le y))
      linarith
    have hqsum : ∑ y : V, q y * (1 - isingSpin (σ y) * isingSpin (τ y)) = 0 := by linarith
    have hqx : q x * (1 - isingSpin (σ x) * isingSpin (τ x)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ mul_nonneg (hq y) (hspin_le y)).mp
        hqsum x (Finset.mem_univ x)
    by_cases hq0 : q x = 0
    · have hh0 : h x ≠ 0 := fun hh ↦ hx ⟨hh, hq0⟩
      have hflip_ge : 0 ≤ isingHamiltonian (0 : Matrix V V ℝ) h (isingFlipSite σ x) -
          isingHamiltonian (0 : Matrix V V ℝ) h σ :=
        sub_nonneg.mpr (le_of_eq_of_le hσE (isingMinEnergy_le (0 : Matrix V V ℝ) h _))
      rw [isingHamiltonian_isingFlipSite_sub h σ Matrix.isSymm_zero (by simp),
        isingCavityField_def] at hflip_ge
      simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at hflip_ge
      have hdiff : ∑ y : V, h y * (isingSpin (σ y) - isingSpin (τ y)) = 0 := by
        have hsub : isingHamiltonian (0 : Matrix V V ℝ) h τ -
            isingHamiltonian (0 : Matrix V V ℝ) h σ = 0 := by linarith
        rw [isingHamiltonian_def, isingHamiltonian_def] at hsub
        simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, zero_sub] at hsub
        have hsum_eq : ∑ y : V, h y * (isingSpin (σ y) - isingSpin (τ y)) =
            (∑ y : V, h y * isingSpin (σ y)) - ∑ y : V, h y * isingSpin (τ y) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ ↦ by ring
        linarith
      have hterm_nonneg : ∀ y : V, 0 ≤ h y * (isingSpin (σ y) - isingSpin (τ y)) := by
        intro y
        have hfy : 0 ≤ 2 * h y * isingSpin (σ y) := by
          have := sub_nonneg.mpr (le_of_eq_of_le hσE
            (isingMinEnergy_le (0 : Matrix V V ℝ) h (isingFlipSite σ y)))
          rw [isingHamiltonian_isingFlipSite_sub h σ Matrix.isSymm_zero (by simp),
            isingCavityField_def] at this
          simpa using this
        cases h1 : σ y <;> cases h2 : τ y <;> simp_all; linarith
      have hx_term := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hterm_nonneg y).mp
        hdiff x (Finset.mem_univ x)
      cases h1 : σ x <;> cases h2 : τ x <;> simp_all; norm_num at hx_term
    · have hs_eq : 1 - isingSpin (σ x) * isingSpin (τ x) = 0 :=
        (mul_eq_zero.mp hqx).resolve_left hq0
      cases h1 : σ x <;> cases h2 : τ x <;> simp_all
  · intro hall
    have hq0 : ∑ x : V, q x * (1 - isingSpin (σ x) * isingSpin (τ x)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hxq : q x = 0
      · simp [hxq]
      · have htx : τ x = σ x := hall x fun hboth ↦ hxq hboth.2
        rw [htx]; cases σ x <;> norm_num
    have hHτ : isingHamiltonian (0 : Matrix V V ℝ) h τ =
        isingHamiltonian (0 : Matrix V V ℝ) h σ := by
      rw [isingHamiltonian_def, isingHamiltonian_def]
      simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, zero_sub]
      congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hxh : h x = 0
      · simp [hxh]
      · rw [hall x fun hboth ↦ hxh hboth.1]
    rw [hpair, hHτ, hσE, hq0]; ring

/-- Under $q_x \ge \lambda_{\max}(-J) / 2$, every ground state $\sigma$ has the exact same positive
number $m_0 > 0$ of minimizing partners $\tau$ with $H^{\mathrm{SCA}}_{J, h, q}(\sigma, \tau) =
E_{\min}$ ($m_0 = 1$ when $\lambda_{\max}(-J) > 0$, and $m_0 = 2^{|\{x \mid h_x = q_x = 0\}|}$ when
$J = 0$). -/
theorem exists_card_isingSCAPairEnergy_eq_isingMinEnergy_const {J : Matrix V V ℝ} (h : V → ℝ)
    {q : V → ℝ} (hJ : J.IsSymm) (hdiag : ∀ x : V, J x x = 0)
    (hq : ∀ x : V, isingNegCouplingMaxEig J hJ / 2 ≤ q x) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ σ ∈ isingGroundStateFinset J h,
      (Finset.univ.filter (fun τ : V → Bool ↦
        isingSCAPairEnergy J h q σ τ = isingMinEnergy J h)).card = m₀ := by
  by_cases hlam : 0 < isingNegCouplingMaxEig J hJ
  · refine ⟨1, Nat.one_pos, fun σ hσ ↦ ?_⟩
    have hset : Finset.univ.filter (fun τ : V → Bool ↦
        isingSCAPairEnergy J h q σ τ = isingMinEnergy J h) = {σ} := by
      ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨eq_of_isingSCAPairEnergy_eq_isingMinEnergy_of_pos hJ hdiag hq hlam, fun hτ ↦ ?_⟩
      rw [hτ, isingSCAPairEnergy_self]
      exact isIsingGroundState_iff_eq_isingMinEnergy.mp (mem_isingGroundStateFinset_iff.mp hσ)
    rw [hset, Finset.card_singleton]
  · push Not at hlam
    have hJ0 : J = 0 := eq_zero_of_isingNegCouplingMaxEig_nonpos hJ hdiag hlam
    have hq0 : ∀ x : V, 0 ≤ q x := by
      intro x
      let hA := isHermitian_iff_isSymm.mpr hJ.neg
      have htr : ∑ i : V, hA.eigenvalues i = 0 := by
        simpa [Matrix.trace, hdiag] using hA.trace_eq_sum_eigenvalues.symm
      have heig0 : hA.eigenvalues x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦
          (isingNegCouplingMaxEig_ge_eigenvalue J hJ j).trans hlam).mp htr x (Finset.mem_univ x)
      have hge := isingNegCouplingMaxEig_ge_eigenvalue J hJ x
      linarith [hq x]
    subst hJ0
    refine ⟨2 ^ (Finset.univ.filter (fun x : V ↦ h x = 0 ∧ q x = 0)).card,
      Nat.two_pow_pos _, fun σ hσ ↦ ?_⟩
    have hset : Finset.univ.filter (fun τ : V → Bool ↦
        isingSCAPairEnergy (0 : Matrix V V ℝ) h q σ τ = isingMinEnergy (0 : Matrix V V ℝ) h) =
        Finset.univ.filter (fun τ : V → Bool ↦ ∀ x : V, ¬ (h x = 0 ∧ q x = 0) → τ x = σ x) := by
      ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_partnerFinset_zero_iff hq0 hσ
    rw [hset, card_filter_eq_on]
    congr 2
    ext x; simp

end SubcubeDecomposition

/-! ### 3. Zero-temperature limit and quantitative adjacent-temperature TV bound -/

section ZeroTempLimit
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma tendsto_sum_univ_atTop {α : Type*} [Fintype α] {f : α → ℝ → ℝ} {g : α → ℝ}
    (hf : ∀ a, Tendsto (f a) atTop (nhds (g a))) :
    Tendsto (fun β ↦ ∑ a : α, f a β) atTop (nhds (∑ a : α, g a)) := by
  classical
  have h : ∀ s : Finset α, Tendsto (fun β ↦ ∑ a ∈ s, f a β) atTop (nhds (∑ a ∈ s, g a)) :=
    fun s ↦ Finset.induction_on s (by simp) fun a s has ih ↦ by
      simpa only [Finset.sum_insert has] using (hf a).add ih
  exact h Finset.univ

private lemma tendsto_exp_shifted_pairEnergy {J : Matrix V V ℝ} (h q : V → ℝ)
    (hJ : J.IsSymm) (hdiag : ∀ x : V, J x x = 0)
    (hq : ∀ x : V, isingNegCouplingMaxEig J hJ / 2 ≤ q x) (σ τ : V → Bool) :
    Tendsto (fun β : ℝ ↦ Real.exp (-β * (isingSCAPairEnergy J h q σ τ - isingMinEnergy J h)))
      atTop (nhds (if isingSCAPairEnergy J h q σ τ = isingMinEnergy J h then (1 : ℝ) else 0)) := by
  by_cases heq : isingSCAPairEnergy J h q σ τ = isingMinEnergy J h
  · simp [heq]
  · simp only [heq, ↓reduceIte]
    have hpos : 0 < isingSCAPairEnergy J h q σ τ - isingMinEnergy J h :=
      sub_pos.mpr ((isingMinEnergy_le_isingSCAPairEnergy h q σ τ hJ hdiag hq).lt_of_ne' heq)
    have hatBot := tendsto_neg_atTop_atBot.comp (Filter.Tendsto.atTop_mul_const hpos tendsto_id)
    simpa only [Function.comp_def, id_eq, neg_mul] using Real.tendsto_exp_atBot.comp hatBot

/-- As $\beta \to +\infty$ under the spectral pinning bound $q_x \ge \lambda_{\max}(-J) / 2$, the
reversible SCA Gibbs distribution `isingSCAGibbsVec β J h q` converges pointwise to the uniform
ground-state distribution `isingGroundUniformVec J h`. -/
theorem tendsto_isingSCAGibbsVec_atTop {J : Matrix V V ℝ} (h : V → ℝ) {q : V → ℝ}
    (hJ : J.IsSymm) (hdiag : ∀ x : V, J x x = 0)
    (hq : ∀ x : V, isingNegCouplingMaxEig J hJ / 2 ≤ q x) (σ : V → Bool) :
    Tendsto (fun β : ℝ ↦ isingSCAGibbsVec β J h q σ)
      atTop (nhds (isingGroundUniformVec J h σ)) := by
  obtain ⟨m₀, hm₀_pos, hm₀_card⟩ :=
    exists_card_isingSCAPairEnergy_eq_isingMinEnergy_const h hJ hdiag hq
  let E₀ := isingMinEnergy J h
  have hterm (β : ℝ) (σ' τ : V → Bool) :
      Real.exp (β * E₀) * Real.exp (-β * isingSCAPairEnergy J h q σ' τ) =
        Real.exp (-β * (isingSCAPairEnergy J h q σ' τ - E₀)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hrewrite (β : ℝ) : isingSCAGibbsVec β J h q σ =
      (∑ τ : V → Bool, Real.exp (-β * (isingSCAPairEnergy J h q σ τ - E₀))) /
        ∑ σ' : V → Bool, ∑ τ : V → Bool, Real.exp (-β * (isingSCAPairEnergy J h q σ' τ - E₀)) := by
    rw [isingSCAGibbsVec_def, isingSCAPartition_def, isingSCABoltzmannWeight_def,
      ← mul_div_mul_left _ _ (Real.exp_ne_zero (β * E₀)), Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun τ _ ↦ hterm β σ τ
    · refine Finset.sum_congr rfl fun σ' _ ↦ ?_
      rw [isingSCABoltzmannWeight_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ ↦ hterm β σ' τ
  simp_rw [hrewrite]
  have hrow_lim (σ' : V → Bool) :
      (∑ τ : V → Bool, if isingSCAPairEnergy J h q σ' τ = E₀ then (1 : ℝ) else 0) =
        if σ' ∈ isingGroundStateFinset J h then (m₀ : ℝ) else 0 := by
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    by_cases hσ' : σ' ∈ isingGroundStateFinset J h
    · simp only [hσ', ↓reduceIte]
      exact Nat.cast_inj.mpr (hm₀_card σ' hσ')
    · simp only [hσ', ↓reduceIte, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro τ _ heq
      exact hσ' (mem_isingGroundStateFinset_iff.mpr
        (isIsingGroundState_of_isingSCAPairEnergy_eq_isingMinEnergy h q hJ hdiag hq heq))
  have hnum (σ' : V → Bool) :
      Tendsto (fun β : ℝ ↦ ∑ τ : V → Bool, Real.exp (-β * (isingSCAPairEnergy J h q σ' τ - E₀)))
        atTop (nhds (if σ' ∈ isingGroundStateFinset J h then (m₀ : ℝ) else 0)) :=
    hrow_lim σ' ▸ tendsto_sum_univ_atTop fun τ ↦
      tendsto_exp_shifted_pairEnergy h q hJ hdiag hq σ' τ
  have hden_lim :
      (∑ σ' : V → Bool, if σ' ∈ isingGroundStateFinset J h then (m₀ : ℝ) else 0) =
        ((isingGroundStateFinset J h).card : ℝ) * (m₀ : ℝ) := by
    simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
  have hden : Tendsto (fun β : ℝ ↦
      ∑ σ' : V → Bool, ∑ τ : V → Bool, Real.exp (-β * (isingSCAPairEnergy J h q σ' τ - E₀)))
      atTop (nhds (((isingGroundStateFinset J h).card : ℝ) * (m₀ : ℝ))) :=
    hden_lim ▸ tendsto_sum_univ_atTop fun σ' ↦ hnum σ'
  have hden_ne : ((isingGroundStateFinset J h).card : ℝ) * (m₀ : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_pos.mpr (card_isingGroundStateFinset_pos J h)).ne'
      (Nat.cast_pos.mpr hm₀_pos).ne'
  have hlim : (if σ ∈ isingGroundStateFinset J h then (m₀ : ℝ) else 0) /
      (((isingGroundStateFinset J h).card : ℝ) * (m₀ : ℝ)) = isingGroundUniformVec J h σ := by
    rw [isingGroundUniformVec_apply]
    by_cases hσ : σ ∈ isingGroundStateFinset J h
    · simp only [hσ, ↓reduceIte]
      field_simp [(Nat.cast_pos.mpr hm₀_pos).ne']
    · simp [hσ]
  exact hlim ▸ (hnum σ).div hden hden_ne

/-- As $\beta \to +\infty$ under the spectral pinning bound $q_x \ge \lambda_{\max}(-J) / 2$, the
total-variation distance $\|\pi^{\mathrm{SCA}}_{\beta, \boldsymbol{q}} -
\pi^{\mathrm{G}}_\infty\|_{\mathrm{TV}}$ converges to $0$. -/
theorem tendsto_tvDistVec_isingSCAGibbsVec_atTop {J : Matrix V V ℝ} (h : V → ℝ) {q : V → ℝ}
    (hJ : J.IsSymm) (hdiag : ∀ x : V, J x x = 0)
    (hq : ∀ x : V, isingNegCouplingMaxEig J hJ / 2 ≤ q x) :
    Tendsto (fun β : ℝ ↦ tvDistVec (isingSCAGibbsVec β J h q) (isingGroundUniformVec J h))
      atTop (nhds 0) := by
  simp_rw [tvDistVec_apply]
  have hsum : Tendsto (fun β : ℝ ↦
      ∑ σ : V → Bool, |isingSCAGibbsVec β J h q σ - isingGroundUniformVec J h σ|)
      atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∑ _σ : V → Bool, (0 : ℝ) by simp]
    refine tendsto_sum_univ_atTop fun σ ↦ ?_
    simpa only [sub_self, abs_zero] using ((tendsto_isingSCAGibbsVec_atTop h hJ hdiag hq σ).sub
      (tendsto_const_nhds (x := isingGroundUniformVec J h σ))).abs
  simpa using hsum.const_mul (1 / 2 : ℝ)

private lemma exp_neg_sub_exp_neg_le {β₁ β₂ E Δ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂)
    (hE : Δ ≤ E) (hΔ : 0 < Δ) :
    Real.exp (-β₁ * E) - Real.exp (-β₂ * E) ≤ (β₂ - β₁) * E * Real.exp (-β₁ * Δ) := by
  have hEpos : 0 ≤ E := hΔ.le.trans hE
  have h1 : 1 - Real.exp (-(β₂ - β₁) * E) ≤ (β₂ - β₁) * E := by
    linarith [Real.add_one_le_exp (-(β₂ - β₁) * E)]
  have h2 : Real.exp (-β₁ * E) ≤ Real.exp (-β₁ * Δ) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h3 : Real.exp (-β₁ * E) - Real.exp (-β₂ * E) =
      Real.exp (-β₁ * E) * (1 - Real.exp (-(β₂ - β₁) * E)) := by
    rw [mul_one_sub, ← Real.exp_add]; congr 2; ring
  rw [h3]
  calc Real.exp (-β₁ * E) * (1 - Real.exp (-(β₂ - β₁) * E))
      ≤ Real.exp (-β₁ * E) * ((β₂ - β₁) * E) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ ≤ Real.exp (-β₁ * Δ) * ((β₂ - β₁) * E) :=
        mul_le_mul_of_nonneg_right h2 (mul_nonneg (sub_nonneg.mpr hβ) hEpos)
    _ = (β₂ - β₁) * E * Real.exp (-β₁ * Δ) := by ring

/-- Quantitative adjacent-temperature total-variation variation bound for `isingSCAGibbsVec`:
under $q_x \ge \lambda_{\max}(-J) / 2$, there exist constants $C \ge 0$ and $\Delta > 0$ such
that for all $0 \le \beta_1 \le \beta_2$,
$\|\pi^{\mathrm{SCA}}_{\beta_1, \boldsymbol{q}} -
\pi^{\mathrm{SCA}}_{\beta_2, \boldsymbol{q}}\|_{\mathrm{TV}} \le C (\beta_2 - \beta_1)
e^{-\beta_1 \Delta}$. -/
theorem exists_isingSCAGibbsVec_tvDist_sub_le {J : Matrix V V ℝ} (h : V → ℝ) {q : V → ℝ}
    (hJ : J.IsSymm) (hdiag : ∀ x : V, J x x = 0)
    (hq : ∀ x : V, isingNegCouplingMaxEig J hJ / 2 ≤ q x) :
    ∃ C Δ : ℝ, 0 ≤ C ∧ 0 < Δ ∧ ∀ ⦃β₁ β₂ : ℝ⦄, 0 ≤ β₁ → β₁ ≤ β₂ →
      tvDistVec (isingSCAGibbsVec β₁ J h q) (isingSCAGibbsVec β₂ J h q) ≤
        C * (β₂ - β₁) * Real.exp (-β₁ * Δ) := by
  let E₀ := isingMinEnergy J h
  let Etilde : (V → Bool) → (V → Bool) → ℝ := fun σ τ ↦ isingSCAPairEnergy J h q σ τ - E₀
  have hEtilde_nonneg : ∀ σ τ, 0 ≤ Etilde σ τ := fun σ τ ↦
    sub_nonneg.mpr (isingMinEnergy_le_isingSCAPairEnergy h q σ τ hJ hdiag hq)
  let wtilde : ℝ → (V → Bool) → ℝ := fun β σ ↦ ∑ τ : V → Bool, Real.exp (-β * Etilde σ τ)
  let Ztilde : ℝ → ℝ := fun β ↦ ∑ σ : V → Bool, wtilde β σ
  have hZtilde_ge_one : ∀ β : ℝ, 1 ≤ Ztilde β := by
    intro β
    obtain ⟨σ₀, hσ₀⟩ := exists_isingHamiltonian_eq_isingMinEnergy J h
    have h0 : Etilde σ₀ σ₀ = 0 := by
      dsimp only [Etilde, E₀]; rw [isingSCAPairEnergy_self, hσ₀, sub_self]
    calc (1 : ℝ) = Real.exp (-β * Etilde σ₀ σ₀) := by rw [h0, mul_zero, Real.exp_zero]
      _ ≤ wtilde β σ₀ :=
          Finset.single_le_sum (f := fun τ ↦ Real.exp (-β * Etilde σ₀ τ))
            (fun τ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ σ₀)
      _ ≤ Ztilde β :=
          Finset.single_le_sum (f := fun σ ↦ wtilde β σ)
            (fun σ _ ↦ Finset.sum_nonneg fun τ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ σ₀)
  have hgibbs_eq : ∀ β σ, isingSCAGibbsVec β J h q σ = wtilde β σ / Ztilde β := by
    intro β σ
    have hterm (σ' τ : V → Bool) :
        Real.exp (β * E₀) * Real.exp (-β * isingSCAPairEnergy J h q σ' τ) =
          Real.exp (-β * Etilde σ' τ) := by
      rw [← Real.exp_add]; congr 1; dsimp only [Etilde]; ring
    rw [isingSCAGibbsVec_def, isingSCAPartition_def, isingSCABoltzmannWeight_def,
      ← mul_div_mul_left _ _ (Real.exp_ne_zero (β * E₀)), Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun τ _ ↦ hterm σ τ
    · refine Finset.sum_congr rfl fun σ' _ ↦ ?_
      rw [isingSCABoltzmannWeight_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ ↦ hterm σ' τ
  have htv_le_Zdiff : ∀ ⦃β₁ β₂ : ℝ⦄, β₁ ≤ β₂ →
      tvDistVec (isingSCAGibbsVec β₁ J h q) (isingSCAGibbsVec β₂ J h q) ≤
        Ztilde β₁ - Ztilde β₂ := by
    intro β₁ β₂ hβ
    have hw_pos : ∀ β σ, 0 < wtilde β σ := fun β σ ↦
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hZ1_pos : 0 < Ztilde β₁ := lt_of_lt_of_le zero_lt_one (hZtilde_ge_one β₁)
    have hZ2_pos : 0 < Ztilde β₂ := lt_of_lt_of_le zero_lt_one (hZtilde_ge_one β₂)
    have hw_diff : ∀ σ, 0 ≤ wtilde β₁ σ - wtilde β₂ σ := fun σ ↦ sub_nonneg.mpr
      (Finset.sum_le_sum fun τ _ ↦ Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hβ) (hEtilde_nonneg σ τ)))
    have hZ_diff : Ztilde β₁ - Ztilde β₂ = ∑ σ : V → Bool, (wtilde β₁ σ - wtilde β₂ σ) := by
      dsimp only [Ztilde]; rw [Finset.sum_sub_distrib]
    have hZ_diff_nonneg : 0 ≤ Ztilde β₁ - Ztilde β₂ :=
      hZ_diff ▸ Finset.sum_nonneg fun σ _ ↦ hw_diff σ
    rw [tvDistVec_apply]
    have hterm_le : ∀ σ : V → Bool,
        |isingSCAGibbsVec β₁ J h q σ - isingSCAGibbsVec β₂ J h q σ| ≤
          ((wtilde β₁ σ - wtilde β₂ σ) * Ztilde β₂ +
            wtilde β₂ σ * (Ztilde β₁ - Ztilde β₂)) / (Ztilde β₁ * Ztilde β₂) := by
      intro σ
      rw [hgibbs_eq β₁ σ, hgibbs_eq β₂ σ, div_sub_div _ _ hZ1_pos.ne' hZ2_pos.ne',
        abs_div, abs_of_pos (mul_pos hZ1_pos hZ2_pos)]
      refine div_le_div_of_nonneg_right ?_ (mul_pos hZ1_pos hZ2_pos).le
      have hsplit : wtilde β₁ σ * Ztilde β₂ - Ztilde β₁ * wtilde β₂ σ =
          (wtilde β₁ σ - wtilde β₂ σ) * Ztilde β₂ - wtilde β₂ σ * (Ztilde β₁ - Ztilde β₂) := by
        generalize wtilde β₁ σ = w₁, wtilde β₂ σ = w₂, Ztilde β₁ = z₁, Ztilde β₂ = z₂; ring
      rw [hsplit]
      calc |(wtilde β₁ σ - wtilde β₂ σ) * Ztilde β₂ - wtilde β₂ σ * (Ztilde β₁ - Ztilde β₂)|
          ≤ |(wtilde β₁ σ - wtilde β₂ σ) * Ztilde β₂| + |wtilde β₂ σ * (Ztilde β₁ - Ztilde β₂)| :=
            abs_sub _ _
        _ = (wtilde β₁ σ - wtilde β₂ σ) * Ztilde β₂ + wtilde β₂ σ * (Ztilde β₁ - Ztilde β₂) := by
            rw [abs_of_nonneg (mul_nonneg (hw_diff σ) hZ2_pos.le),
              abs_of_nonneg (mul_nonneg (hw_pos β₂ σ).le hZ_diff_nonneg)]
    calc (1 / 2 : ℝ) * ∑ σ : V → Bool, |isingSCAGibbsVec β₁ J h q σ - isingSCAGibbsVec β₂ J h q σ|
        ≤ (1 / 2 : ℝ) * ∑ σ : V → Bool,
            ((wtilde β₁ σ - wtilde β₂ σ) * Ztilde β₂ +
              wtilde β₂ σ * (Ztilde β₁ - Ztilde β₂)) / (Ztilde β₁ * Ztilde β₂) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hterm_le σ) (by norm_num)
      _ = (Ztilde β₁ - Ztilde β₂) / Ztilde β₁ := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
            ← hZ_diff]
          field_simp [hZ1_pos.ne', hZ2_pos.ne']; ring
      _ ≤ (Ztilde β₁ - Ztilde β₂) / 1 :=
          div_le_div_of_nonneg_left hZ_diff_nonneg zero_lt_one (hZtilde_ge_one β₁)
      _ = Ztilde β₁ - Ztilde β₂ := div_one _
  let posSet := (Finset.univ ×ˢ Finset.univ).filter
    (fun p : (V → Bool) × (V → Bool) ↦ 0 < Etilde p.1 p.2)
  by_cases hpos : posSet.Nonempty
  · let Δ := posSet.inf' hpos (fun p ↦ Etilde p.1 p.2)
    let C := ∑ p ∈ posSet, Etilde p.1 p.2
    have hΔ_pos : 0 < Δ := (Finset.lt_inf'_iff hpos).mpr fun p hp ↦ (Finset.mem_filter.mp hp).2
    have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun p _ ↦ hEtilde_nonneg p.1 p.2
    refine ⟨C, Δ, hC_nonneg, hΔ_pos, fun {β₁ β₂} hβ₁ hβ ↦ ?_⟩
    refine (htv_le_Zdiff hβ).trans ?_
    have hZ_pair : Ztilde β₁ - Ztilde β₂ =
        ∑ p ∈ Finset.univ ×ˢ Finset.univ,
          (Real.exp (-β₁ * Etilde p.1 p.2) - Real.exp (-β₂ * Etilde p.1 p.2)) := by
      dsimp only [Ztilde]
      rw [Finset.sum_product, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      dsimp only [wtilde]; rw [← Finset.sum_sub_distrib]
    rw [hZ_pair, ← Finset.sum_filter_add_sum_filter_not (Finset.univ ×ˢ Finset.univ)
      (fun p : (V → Bool) × (V → Bool) ↦ 0 < Etilde p.1 p.2)]
    have hzero_part : ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun p : (V → Bool) × (V → Bool) ↦ ¬ 0 < Etilde p.1 p.2),
        (Real.exp (-β₁ * Etilde p.1 p.2) - Real.exp (-β₂ * Etilde p.1 p.2)) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hle0 : Etilde p.1 p.2 ≤ 0 := not_lt.mp (Finset.mem_filter.mp hp).2
      have heq0 : Etilde p.1 p.2 = 0 := le_antisymm hle0 (hEtilde_nonneg p.1 p.2)
      simp [heq0]
    rw [hzero_part, add_zero]
    calc ∑ p ∈ posSet, (Real.exp (-β₁ * Etilde p.1 p.2) - Real.exp (-β₂ * Etilde p.1 p.2))
        ≤ ∑ p ∈ posSet, (β₂ - β₁) * Etilde p.1 p.2 * Real.exp (-β₁ * Δ) :=
          Finset.sum_le_sum fun p hp ↦
            exp_neg_sub_exp_neg_le hβ₁ hβ (Finset.inf'_le _ hp) hΔ_pos
      _ = C * (β₂ - β₁) * Real.exp (-β₁ * Δ) := by
          simp only [C, Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ ↦ by ring
  · refine ⟨0, 1, le_rfl, zero_lt_one, fun {β₁ β₂} _ hβ ↦ ?_⟩
    refine (htv_le_Zdiff hβ).trans ?_
    have h0 : Ztilde β₁ - Ztilde β₂ = 0 := by
      dsimp only [Ztilde]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      dsimp only [wtilde]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun τ _ ↦ ?_
      have hnot : ¬ 0 < Etilde σ τ := fun hlt ↦
        hpos ⟨(σ, τ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_univ σ, Finset.mem_univ τ⟩, hlt⟩⟩
      have heq0 : Etilde σ τ = 0 := le_antisymm (not_lt.mp hnot) (hEtilde_nonneg σ τ)
      simp [heq0]
    simp [h0]

end ZeroTempLimit

end Papers.arxiv_2211_06809
