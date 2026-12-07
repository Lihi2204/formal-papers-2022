module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maali Alkadhem, Misha Feigin,
   "Commutativity equations and their trigonometric solutions", arXiv:2210.03111,
   https://arxiv.org/abs/2210.03111, DOI: https://doi.org/10.1098/rspa.2024.0168. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03111.EuclideanTrigLemma24
public import Papers.arxiv_2210_03111.IdentityField

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Section 5: Restricted Trigonometric Solutions of the Commutativity Equations

This module formalizes the restriction procedure of Section 5 (`main.tex:1080-1242`) of Maali
Alkadhem and Misha Feigin, *Commutativity equations and their trigonometric solutions*
(`arXiv:2210.03111v1`), under standard Lean axioms:

1. Orthonormal coordinates $\xi \mapsto \sum_{p=1}^n \xi^p f_p$ on a non-isotropic intersection of
   mirrors $W_{\mathcal{B}} = \{x \in \mathbb{C}^N \mid (\beta, x) = 0 \ \forall \beta \in
   \mathcal{B}\}$, projected configuration `restrictedConfig`, summed multiplicities
   `restrictedMultiplicity`, and equivalence of formula `\eqref{F_B solution for FF}` with
   `coordTrigPrepotential`.
2. Explicit tangent-space multiplication formula `\eqref{prod 2}` for `coordTrigPrepotential`,
   a concrete 3-dimensional counterexample (`not_exists_tendsto_lemma52Counter`) showing that the
   unrestricted limit in **Lemma 5.2** (`\label{the limit of * for FF}`, `main.tex:1190-1199`) can
   fail along tangential approaches to a mirror when $u(x), v(x)$ are non-constant polynomial
   extensions tangent to $W_{\mathcal{B}}$ along $W_{\mathcal{B}}$, together with sharp repaired
   convergence theorems (`tendsto_tangentMul_const_orthogonal` for constant fields on
   $W_{\mathcal{B}}$ and `tendsto_tangentMul_ray_of_differentiableAt` along non-tangential rays).
3. **Lemma 5.3** (`\label{closedalgebra FF}`, `restrictedAmbientMul_mem_orthogonalSubspace`):
   closure of the restricted tangent product on $W_{\mathcal{B}}$ under non-vanishing collinear
   weights $C_\delta^{\alpha_0} \neq 0$ on a spanning subset $S \subseteq \mathcal{B}$.
4. **Theorem 5.1** (`\label{restricted system and commutativity equations}`,
   `satisfiesCommutativityOn_restrictedConfig`): if `coordTrigPrepotential A c` satisfies the
   commutativity equations and $C_\delta^{\alpha_0} \neq 0$ on a spanning subset
   $S \subseteq \mathcal{B}$, then the restricted prepotential $F_{\mathcal{B}}$ satisfies the
   commutativity equations on its analytic domain.

## Main declarations

- `Papers.«arxiv-2210.03111».orthogonalSubspace`: mirror intersection $W_{\mathcal{B}}$.
- `Papers.«arxiv-2210.03111».IsOrthonormalFrame`: orthonormal basis frame $f_1, \dots, f_n$ in
  $\mathbb{C}^N$ with respect to `stdComplexBilin N`.
- `Papers.«arxiv-2210.03111».restrictedConfig`, `Papers.«arxiv-2210.03111».restrictedMultiplicity`:
  projected configuration and summed multiplicities on $\mathbb{C}^n$.
- `Papers.«arxiv-2210.03111».not_exists_tendsto_lemma52Counter`: parabolic counterexample to the
  unrestricted limit statement in Lemma 5.2 (`main.tex:1190-1199`).
- `Papers.«arxiv-2210.03111».tendsto_tangentMul_const_orthogonal`,
  `Papers.«arxiv-2210.03111».tendsto_tangentMul_ray_of_differentiableAt`: sharp repaired versions
  of Lemma 5.2.
- `Papers.«arxiv-2210.03111».restrictedAmbientMul_mem_orthogonalSubspace`: Lemma 5.3
  (`\label{closedalgebra FF}`).
- `Papers.«arxiv-2210.03111».satisfiesCommutativityOn_restrictedConfig`: Theorem 5.1
  (`\label{restricted system and commutativity equations}`).

## Source correspondence

- Theorem 5.1 `\label{restricted system and commutativity equations}`
  (`main.tex:1126-1151`)
- Lemma 5.2 `\label{the limit of * for FF}` (`main.tex:1190-1199`)
- Lemma 5.3 `\label{closedalgebra FF}` (`main.tex:1203-1205`)

## Formalization notes

Lemma 5.2 (`main.tex:1190-1199`) omits a non-tangential approach hypothesis (or mirror-wise
tangency of the extensions $u(x), v(x)$); see `README.md#formalization-notes`. Lemma 5.3 and
Theorem 5.1 hold in full generality as stated in the paper.
-/

public section

namespace Papers.arxiv_2210_03111

open Filter Topology
open scoped BigOperators Matrix

noncomputable section

/-! ### Orthonormal Frames and Restricted Configurations -/

section SubspaceRestriction

/-- Orthogonal subspace $W_{\mathcal{B}} = \{x \in \mathbb{C}^N \mid (\beta, x) = 0 \ \forall
\beta \in \mathcal{B}\}$ (`main.tex:1093`). -/
def orthogonalSubspace {N : ℕ} (B : Finset (Fin N → ℂ)) : Submodule ℂ (Fin N → ℂ) where
  carrier := {x | ∀ β ∈ B, stdComplexBilin N β x = 0}
  add_mem' ha hb β hβ := by rw [map_add, ha β hβ, hb β hβ, add_zero]
  zero_mem' β _ := map_zero _
  smul_mem' c _ hx β hβ := by rw [map_smul, hx β hβ, smul_zero]

@[simp]
theorem mem_orthogonalSubspace {N : ℕ} {B : Finset (Fin N → ℂ)} {x : Fin N → ℂ} :
    x ∈ orthogonalSubspace B ↔ ∀ β ∈ B, stdComplexBilin N β x = 0 :=
  Iff.rfl

/-- An $n$-tuple $f_1, \dots, f_n \in \mathbb{C}^N$ is orthonormal with respect to
`stdComplexBilin N` (`main.tex:1115`). -/
def IsOrthonormalFrame {n N : ℕ} (f : Fin n → (Fin N → ℂ)) : Prop :=
  ∀ p q : Fin n, stdComplexBilin N (f p) (f q) = if p = q then 1 else 0

@[simp]
theorem isOrthonormalFrame_iff {n N : ℕ} (f : Fin n → (Fin N → ℂ)) :
    IsOrthonormalFrame f ↔
      ∀ p q : Fin n, stdComplexBilin N (f p) (f q) = if p = q then 1 else 0 :=
  Iff.rfl

/-- Coordinate embedding $\xi \mapsto \sum_{p=1}^n \xi^p f_p \in \mathbb{C}^N$ associated with a
frame $f : \mathrm{Fin}\, n \to (\mathrm{Fin}\, N \to \mathbb{C})$ (`main.tex:1116, 1229`). -/
def embedCoord {n N : ℕ} (f : Fin n → (Fin N → ℂ)) (ξ : Fin n → ℂ) : Fin N → ℂ :=
  ∑ p : Fin n, ξ p • f p

@[simp]
theorem embedCoord_apply {n N : ℕ} (f : Fin n → (Fin N → ℂ)) (ξ : Fin n → ℂ) (i : Fin N) :
    embedCoord f ξ i = ∑ p : Fin n, ξ p * f p i := by
  simp [embedCoord]

/-- Coordinate projection $\alpha \mapsto ((\alpha, f_1), \dots, (\alpha, f_n)) \in \mathbb{C}^n$
onto the frame $f$ (`main.tex:1227`). -/
def projCoord {n N : ℕ} (f : Fin n → (Fin N → ℂ)) (α : Fin N → ℂ) : Fin n → ℂ :=
  fun p ↦ stdComplexBilin N α (f p)

@[simp]
theorem projCoord_apply {n N : ℕ} (f : Fin n → (Fin N → ℂ)) (α : Fin N → ℂ) (p : Fin n) :
    projCoord f α p = stdComplexBilin N α (f p) := by
  rfl

/-- Bilinear pairing identity $(\alpha, \sum_p \xi^p f_p) = (\pi_f(\alpha), \xi)$ relating the
ambient and projected bilinear forms. -/
theorem stdComplexBilin_embedCoord {n N : ℕ} (f : Fin n → (Fin N → ℂ))
    (α : Fin N → ℂ) (ξ : Fin n → ℂ) :
    stdComplexBilin N α (embedCoord f ξ) = stdComplexBilin n (projCoord f α) ξ := by
  simp only [embedCoord, map_sum, map_smul, smul_eq_mul, stdComplexBilin_apply, projCoord_apply]
  exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _

/-- Left-inverse property $\pi_f(\sum_p \xi^p f_p) = \xi$ for an orthonormal frame. -/
theorem projCoord_embedCoord {n N : ℕ} {f : Fin n → (Fin N → ℂ)}
    (hf : IsOrthonormalFrame f) (ξ : Fin n → ℂ) :
    projCoord f (embedCoord f ξ) = ξ := by
  have horth := (isOrthonormalFrame_iff f).mp hf
  ext q
  simp only [projCoord_apply, embedCoord, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, horth _ q,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Reconstruction $w = \sum_p (w, f_p) f_p$ for every vector $w$ in the span of an orthonormal
frame $f$. -/
theorem embedCoord_projCoord_of_mem_span {n N : ℕ} {f : Fin n → (Fin N → ℂ)}
    (hf : IsOrthonormalFrame f) {w : Fin N → ℂ}
    (hw : w ∈ Submodule.span ℂ (Set.range f)) :
    embedCoord f (projCoord f w) = w := by
  have horth := (isOrthonormalFrame_iff f).mp hf
  refine Submodule.span_induction (fun v ⟨p, hp⟩ ↦ ?_)
    (by ext i; simp [embedCoord_apply, projCoord_apply])
    (fun a b _ _ ha hb ↦ ?_)
    (fun c a _ ha ↦ ?_) hw
  · subst hp
    ext i
    simp only [embedCoord_apply, projCoord_apply, horth p, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · have hadd : embedCoord f (projCoord f (a + b)) =
        embedCoord f (projCoord f a) + embedCoord f (projCoord f b) := by
      ext i; simp [embedCoord_apply, projCoord_apply, map_add, add_mul, Finset.sum_add_distrib]
    rw [hadd, ha, hb]
  · have hsmul : embedCoord f (projCoord f (c • a)) =
        c • embedCoord f (projCoord f a) := by
      ext i
      simp only [embedCoord_apply, projCoord_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [hsmul, ha]

/-- Membership `embedCoord f ξ ∈ orthogonalSubspace B` whenever every frame vector lies in
`orthogonalSubspace B`. -/
theorem embedCoord_mem_orthogonalSubspace {n N : ℕ} {B : Finset (Fin N → ℂ)}
    {f : Fin n → (Fin N → ℂ)} (hf : ∀ p : Fin n, f p ∈ orthogonalSubspace B) (ξ : Fin n → ℂ) :
    embedCoord f ξ ∈ orthogonalSubspace B :=
  Submodule.sum_mem _ fun p _ ↦ (orthogonalSubspace B).smul_mem (ξ p) (hf p)

/-- Projected configuration $\widetilde{\mathcal{A}} = \{\pi_f(\alpha) \mid \alpha \in
\mathcal{A} \setminus \mathcal{B}\} \subseteq \mathbb{C}^n$ (`main.tex:1139`). -/
@[expose]
def restrictedConfig {n N : ℕ} (A B : Finset (Fin N → ℂ))
    (f : Fin n → (Fin N → ℂ)) : Finset (Fin n → ℂ) :=
  by classical exact (A \ B).image (projCoord f)

theorem restrictedConfig_def {n N : ℕ} (A B : Finset (Fin N → ℂ))
    (f : Fin n → (Fin N → ℂ)) :
    restrictedConfig A B f = (by classical exact (A \ B).image (projCoord f)) := rfl

/-- Summed restricted multiplicity $\tilde{c}(\gamma) = \sum_{\alpha \in \mathcal{A} \setminus
\mathcal{B},\, \pi_f(\alpha) = \gamma} c_\alpha$ (`main.tex:1139`). -/
@[expose]
def restrictedMultiplicity {n N : ℕ} (A B : Finset (Fin N → ℂ))
    (f : Fin n → (Fin N → ℂ)) (c : (Fin N → ℂ) → ℂ) (γ : Fin n → ℂ) : ℂ :=
  by classical exact ∑ α ∈ A \ B with projCoord f α = γ, c α

theorem restrictedMultiplicity_def {n N : ℕ} (A B : Finset (Fin N → ℂ))
    (f : Fin n → (Fin N → ℂ)) (c : (Fin N → ℂ) → ℂ) (γ : Fin n → ℂ) :
    restrictedMultiplicity A B f c γ =
      (by classical exact ∑ α ∈ A \ B with projCoord f α = γ, c α) := rfl

/-- Equivalence of formula `\eqref{F_B solution for FF}` (`main.tex:1139`) with
`coordTrigPrepotential` on the projected configuration. -/
theorem restrictedPrepotential_eq_coordTrigPrepotential {n N : ℕ}
    (A B : Finset (Fin N → ℂ)) (f : Fin n → (Fin N → ℂ)) (c : (Fin N → ℂ) → ℂ)
    (ξ : Fin n → ℂ) :
    (by classical exact
      ∑ α ∈ A \ B, c α * trigKernel (stdComplexBilin N α (embedCoord f ξ))) =
      coordTrigPrepotential (restrictedConfig A B f) (restrictedMultiplicity A B f c) ξ := by
  classical
  have hmaps : ∀ α ∈ A \ B, projCoord f α ∈ (A \ B).image (projCoord f) :=
    fun α hα ↦ Finset.mem_image_of_mem _ hα
  change (∑ α ∈ A \ B, c α * trigKernel (stdComplexBilin N α (embedCoord f ξ))) = _
  simp_rw [stdComplexBilin_embedCoord]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, coordTrigPrepotential_apply]
  have hcfg : restrictedConfig A B f = (A \ B).image (projCoord f) := by
    dsimp [restrictedConfig]
  rw [hcfg]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hmul : restrictedMultiplicity A B f c γ = ∑ α ∈ A \ B with projCoord f α = γ, c α := by
    dsimp [restrictedMultiplicity]
  rw [hmul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [(Finset.mem_filter.mp hα).2]

/-- Characterization of `TrigAnalyticDomain` for the projected configuration via `embedCoord`. -/
theorem mem_trigAnalyticDomain_restrictedConfig_iff {n N : ℕ}
    (A B : Finset (Fin N → ℂ)) (f : Fin n → (Fin N → ℂ)) (ξ : Fin n → ℂ) :
    ξ ∈ TrigAnalyticDomain (stdComplexBilin n) (restrictedConfig A B f) ↔
      ∀ α ∈ A \ B,
        1 - Complex.exp (-2 * Complex.I * stdComplexBilin N α (embedCoord f ξ)) ∈
          Complex.slitPlane := by
  classical
  rw [mem_trigAnalyticDomain]
  have hcfg : restrictedConfig A B f = (A \ B).image (projCoord f) := by
    dsimp [restrictedConfig]
  rw [hcfg]
  constructor
  · intro h α hα
    rw [stdComplexBilin_embedCoord]
    exact h (projCoord f α) (Finset.mem_image_of_mem _ hα)
  · intro h γ hγ
    rcases Finset.mem_image.mp hγ with ⟨α, hα, rfl⟩
    rw [← stdComplexBilin_embedCoord]
    exact h α hα

end SubspaceRestriction

/-! ### Tangent Multiplication Formula `\eqref{prod 2}` and Lemma 5.2 Analysis -/

section TangentMulAndLemma52

/-- Explicit formula `\eqref{prod 2}` (`main.tex:1172-1182`) for the tangent-space multiplication
of `coordTrigPrepotential A c`:
$u \ast_x v = \sum_{\alpha \in \mathcal{A}} c_\alpha (\alpha, u) (\alpha, v) \cot(\alpha, x)
\alpha$. -/
theorem tangentMul_coordTrigPrepotential {N : ℕ} (A : Finset (Fin N → ℂ))
    (c : (Fin N → ℂ) → ℂ) {x : Fin N → ℂ}
    (hx : x ∈ TrigAnalyticDomain (stdComplexBilin N) A) (u v : Fin N → ℂ) :
    tangentMul (coordTrigPrepotential A c) x u v =
      ∑ α ∈ A,
        (c α * stdComplexBilin N α u * stdComplexBilin N α v *
          Complex.cot (stdComplexBilin N α x)) • α := by
  ext k
  rw [tangentMul_apply]
  simp only [thirdPartial_coordTrigPrepotential A c hx, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, stdComplexBilin_apply]
  calc (∑ i : Fin N, ∑ j : Fin N, u i * v j *
          ∑ α ∈ A, c α * α i * α j * α k * Complex.cot (∑ m : Fin N, α m * x m))
      = ∑ i : Fin N, ∑ j : Fin N, ∑ α ∈ A,
          u i * v j * (c α * α i * α j * α k * Complex.cot (∑ m : Fin N, α m * x m)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    _ = ∑ i : Fin N, ∑ α ∈ A, ∑ j : Fin N,
          u i * v j * (c α * α i * α j * α k * Complex.cot (∑ m : Fin N, α m * x m)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ α ∈ A, ∑ i : Fin N, ∑ j : Fin N,
          u i * v j * (c α * α i * α j * α k * Complex.cot (∑ m : Fin N, α m * x m)) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hu_mul : c α * (∑ i : Fin N, α i * u i) = ∑ i : Fin N, c α * (α i * u i) :=
          Finset.mul_sum _ _ _
        rw [hu_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Ambient restricted multiplication formula from Lemma 5.2 (`main.tex:1195`):
$\sum_{\alpha \in \mathcal{A} \setminus \mathcal{B}} c_\alpha (\alpha, u_0) (\alpha, v_0)
\cot(\alpha, x_0) \alpha$. -/
def restrictedAmbientMul {N : ℕ} (A B : Finset (Fin N → ℂ)) (c : (Fin N → ℂ) → ℂ)
    (x₀ u₀ v₀ : Fin N → ℂ) : Fin N → ℂ :=
  by classical exact
    ∑ α ∈ A \ B,
      (c α * stdComplexBilin N α u₀ * stdComplexBilin N α v₀ *
        Complex.cot (stdComplexBilin N α x₀)) • α

@[simp]
theorem restrictedAmbientMul_apply {N : ℕ} (A B : Finset (Fin N → ℂ)) (c : (Fin N → ℂ) → ℂ)
    (x₀ u₀ v₀ : Fin N → ℂ) :
    restrictedAmbientMul A B c x₀ u₀ v₀ =
      (by classical exact
        ∑ α ∈ A \ B,
          (c α * stdComplexBilin N α u₀ * stdComplexBilin N α v₀ *
            Complex.cot (stdComplexBilin N α x₀)) • α) := by
  rfl

/-- Whenever either $u$ or $v$ belongs to $W_{\mathcal{B}}$, all $\beta \in \mathcal{B}$ terms in
`tangentMul (coordTrigPrepotential A c) x u v` vanish identically on `TrigAnalyticDomain`. -/
theorem tangentMul_eq_sum_sdiff_of_mem_orthogonalSubspace_right {N : ℕ}
    {A B : Finset (Fin N → ℂ)} (hBA : B ⊆ A) (c : (Fin N → ℂ) → ℂ)
    {x : Fin N → ℂ} (hx : x ∈ TrigAnalyticDomain (stdComplexBilin N) A)
    (u : Fin N → ℂ) {v : Fin N → ℂ} (hv : v ∈ orthogonalSubspace B) :
    tangentMul (coordTrigPrepotential A c) x u v =
      (by classical exact
        ∑ α ∈ A \ B,
          (c α * stdComplexBilin N α u * stdComplexBilin N α v *
            Complex.cot (stdComplexBilin N α x)) • α) := by
  classical
  have hunion : B ∪ (A \ B) = A := Finset.union_sdiff_of_subset hBA
  conv_lhs =>
    rw [tangentMul_coordTrigPrepotential A c hx u v, ← hunion,
      Finset.sum_union Finset.disjoint_sdiff]
  have hB0 : (∑ α ∈ B,
      (c α * stdComplexBilin N α u * stdComplexBilin N α v *
        Complex.cot (stdComplexBilin N α x)) • α) = 0 :=
    Finset.sum_eq_zero fun β hβ ↦ by
      rw [mem_orthogonalSubspace.mp hv β hβ, mul_zero, zero_mul, zero_smul]
  rw [hB0, zero_add]

/-- **Sharp Repaired Lemma 5.2 (Constant / Mirror-Orthogonal Fields)**: for constant vectors
$u_0, v_0 \in W_{\mathcal{B}}$, the unrestricted limit of $u_0 \ast_x v_0$ as $x \to x_0$ across
all of `TrigAnalyticDomain` exists and equals `restrictedAmbientMul A B c x₀ u₀ v₀`. -/
theorem tendsto_tangentMul_const_orthogonal {N : ℕ} {A B : Finset (Fin N → ℂ)}
    (hBA : B ⊆ A) (c : (Fin N → ℂ) → ℂ) {x₀ u₀ v₀ : Fin N → ℂ}
    (hx₀_reg : ∀ α ∈ A \ B, Complex.sin (stdComplexBilin N α x₀) ≠ 0)
    (hv₀ : v₀ ∈ orthogonalSubspace B) :
    Tendsto (fun x ↦ tangentMul (coordTrigPrepotential A c) x u₀ v₀)
      (𝓝 x₀ ⊓ 𝓟 (TrigAnalyticDomain (stdComplexBilin N) A))
      (𝓝 (restrictedAmbientMul A B c x₀ u₀ v₀)) := by
  classical
  have hcot_c : ∀ α ∈ A \ B,
      ContinuousAt (fun x : Fin N → ℂ ↦ Complex.cot (stdComplexBilin N α x)) x₀ := by
    intro α hα
    have hL : Continuous (stdComplexBilin N α) :=
      LinearMap.continuous_of_finiteDimensional _
    have hfn : (fun x : Fin N → ℂ ↦ Complex.cot (stdComplexBilin N α x)) =
        fun x ↦ Complex.cos (stdComplexBilin N α x) / Complex.sin (stdComplexBilin N α x) :=
      funext fun _ ↦ Complex.cot_eq_cos_div_sin _
    rw [hfn]
    exact (Complex.continuous_cos.comp hL).continuousAt.div
      (Complex.continuous_sin.comp hL).continuousAt (hx₀_reg α hα)
  have hsum_c : ContinuousAt
      (fun x : Fin N → ℂ ↦ ∑ α ∈ A \ B,
        (c α * stdComplexBilin N α u₀ * stdComplexBilin N α v₀ *
          Complex.cot (stdComplexBilin N α x)) • α) x₀ :=
    continuousAt_sum_finset (A \ B) fun α hα ↦
      (continuousAt_const.mul (hcot_c α hα)).smul continuousAt_const
  have ht : Tendsto
      (fun x : Fin N → ℂ ↦ ∑ α ∈ A \ B,
        (c α * stdComplexBilin N α u₀ * stdComplexBilin N α v₀ *
          Complex.cot (stdComplexBilin N α x)) • α)
      (𝓝 x₀ ⊓ 𝓟 (TrigAnalyticDomain (stdComplexBilin N) A))
      (𝓝 (restrictedAmbientMul A B c x₀ u₀ v₀)) := by
    have hval : restrictedAmbientMul A B c x₀ u₀ v₀ =
        ∑ α ∈ A \ B,
          (c α * stdComplexBilin N α u₀ * stdComplexBilin N α v₀ *
            Complex.cot (stdComplexBilin N α x₀)) • α := by
      rw [restrictedAmbientMul_apply]
    rw [hval]
    exact hsum_c.tendsto.mono_left inf_le_left
  refine ht.congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with x hx
  exact (tangentMul_eq_sum_sdiff_of_mem_orthogonalSubspace_right hBA c hx u₀ hv₀).symm

/-- **Sharp Repaired Lemma 5.2 (Non-Tangential Ray Limit)**: for any extensions $u, v$
differentiable at $x_0 \in W_{\mathcal{B}}$ with $u(x_0), v(x_0) \in W_{\mathcal{B}}$, along any
ray $x_0 + \varepsilon \eta$ transverse to all mirrors of $\mathcal{B}$
($(\beta, \eta) \neq 0$ for all $\beta \in \mathcal{B}$), $u(x) \ast_x v(x)$ converges to
`restrictedAmbientMul A B c x₀ (u x₀) (v x₀)` as $\varepsilon \to 0$. -/
theorem tendsto_tangentMul_ray_of_differentiableAt {N : ℕ} {A B : Finset (Fin N → ℂ)}
    (hBA : B ⊆ A) (c : (Fin N → ℂ) → ℂ) {x₀ η : Fin N → ℂ}
    {u v : (Fin N → ℂ) → (Fin N → ℂ)}
    (hx₀_B : x₀ ∈ orthogonalSubspace B)
    (hx₀_reg : ∀ α ∈ A \ B, Complex.sin (stdComplexBilin N α x₀) ≠ 0)
    (hη : ∀ β ∈ B, stdComplexBilin N β η ≠ 0)
    (hu_diff : DifferentiableAt ℂ u x₀) (hv_diff : DifferentiableAt ℂ v x₀)
    (hu₀ : u x₀ ∈ orthogonalSubspace B) (hv₀ : v x₀ ∈ orthogonalSubspace B) :
    Tendsto
      (fun ε : ℂ ↦ tangentMul (coordTrigPrepotential A c)
        (x₀ + ε • η) (u (x₀ + ε • η)) (v (x₀ + ε • η)))
      (𝓝[≠] (0 : ℂ) ⊓
        𝓟 {ε : ℂ | x₀ + ε • η ∈ TrigAnalyticDomain (stdComplexBilin N) A})
      (𝓝 (restrictedAmbientMul A B c x₀ (u x₀) (v x₀))) := by
  classical
  let l := 𝓝[≠] (0 : ℂ) ⊓
    𝓟 {ε : ℂ | x₀ + ε • η ∈ TrigAnalyticDomain (stdComplexBilin N) A}
  have hl_ne : l ≤ 𝓝[≠] 0 := inf_le_left
  have hpath_c : Continuous (fun ε : ℂ ↦ x₀ + ε • η) := by fun_prop
  -- Terms `β ∈ B` vanish as `O(ε) * O(ε) * O(ε⁻¹) = O(ε) → 0`:
  have hB_lim : ∀ β ∈ B, Tendsto
      (fun ε : ℂ ↦ (c β * stdComplexBilin N β (u (x₀ + ε • η)) *
        stdComplexBilin N β (v (x₀ + ε • η)) *
        Complex.cot (stdComplexBilin N β (x₀ + ε • η))) • β)
      (𝓝[≠] 0) (𝓝 0) := by
    intro β hβ
    let Lβ : (Fin N → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (stdComplexBilin N β)
    let fu : ℂ → ℂ := fun ε ↦ Lβ (u (x₀ + ε • η))
    let fv : ℂ → ℂ := fun ε ↦ Lβ (v (x₀ + ε • η))
    have hpath_d : HasDerivAt (fun ε : ℂ ↦ x₀ + ε • η) η 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const η).const_add x₀
    have hfu_0 : fu 0 = 0 := by
      dsimp [fu, Lβ]; rw [zero_smul, add_zero]; exact mem_orthogonalSubspace.mp hu₀ β hβ
    have hfv_0 : fv 0 = 0 := by
      dsimp [fv, Lβ]; rw [zero_smul, add_zero]; exact mem_orthogonalSubspace.mp hv₀ β hβ
    have hfu_d : HasDerivAt fu (Lβ (fderiv ℂ u x₀ η)) 0 := by
      have hd : HasDerivAt (u ∘ fun ε : ℂ ↦ x₀ + ε • η) (fderiv ℂ u x₀ η) 0 := by
        refine HasFDerivAt.comp_hasDerivAt 0 ?_ hpath_d
        simpa only [zero_smul, add_zero] using hu_diff.hasFDerivAt
      exact Lβ.hasFDerivAt.comp_hasDerivAt 0 hd
    have hfv_c : Tendsto fv (𝓝[≠] 0) (𝓝 0) := by
      have hv0_c : ContinuousAt v (x₀ + (0 : ℂ) • η) := by
        simpa only [zero_smul, add_zero] using hv_diff.continuousAt
      have hc : ContinuousAt fv 0 :=
        ContinuousAt.comp (x := (0 : ℂ)) Lβ.continuous.continuousAt
          (ContinuousAt.comp (x := (0 : ℂ)) hv0_c hpath_c.continuousAt)
      have hfv_t := hc.tendsto
      rw [hfv_0] at hfv_t
      exact tendsto_nhdsWithin_of_tendsto_nhds hfv_t
    have hfu_slope : Tendsto (fun ε : ℂ ↦ ε⁻¹ * fu ε) (𝓝[≠] 0) (𝓝 (Lβ (fderiv ℂ u x₀ η))) := by
      simpa [hfu_0] using hfu_d.tendsto_slope_zero
    have hcot_β : Tendsto
        (fun ε : ℂ ↦ ε * Complex.cot (stdComplexBilin N β (x₀ + ε • η)))
        (𝓝[≠] 0) (𝓝 (stdComplexBilin N β η)⁻¹) := by
      have harg : ∀ ε : ℂ, stdComplexBilin N β (x₀ + ε • η) = stdComplexBilin N β η * ε :=
        fun ε ↦ by
          rw [map_add, map_smul, mem_orthogonalSubspace.mp hx₀_B β hβ, zero_add, smul_eq_mul,
            mul_comm]
      simp_rw [harg]
      exact tendsto_mul_cot_nhdsNE_zero (hη β hβ)
    have hsc : Tendsto
        (fun ε : ℂ ↦ c β * (ε⁻¹ * fu ε) * fv ε *
          (ε * Complex.cot (stdComplexBilin N β (x₀ + ε • η))))
        (𝓝[≠] 0)
        (𝓝 (c β * Lβ (fderiv ℂ u x₀ η) * 0 * (stdComplexBilin N β η)⁻¹)) :=
      (((tendsto_const_nhds.mul hfu_slope).mul hfv_c).mul hcot_β)
    rw [mul_zero, zero_mul] at hsc
    have hsc' : Tendsto
        (fun ε : ℂ ↦ c β * stdComplexBilin N β (u (x₀ + ε • η)) *
          stdComplexBilin N β (v (x₀ + ε • η)) *
          Complex.cot (stdComplexBilin N β (x₀ + ε • η)))
        (𝓝[≠] 0) (𝓝 0) := by
      refine hsc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      change c β * (ε⁻¹ * stdComplexBilin N β (u (x₀ + ε • η))) *
          stdComplexBilin N β (v (x₀ + ε • η)) *
          (ε * Complex.cot (stdComplexBilin N β (x₀ + ε • η))) = _
      have hε_inv : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε
      linear_combination c β * stdComplexBilin N β (u (x₀ + ε • η)) *
        stdComplexBilin N β (v (x₀ + ε • η)) *
        Complex.cot (stdComplexBilin N β (x₀ + ε • η)) * hε_inv
    simpa using hsc'.smul_const β
  -- Terms `α ∈ A \ B` converge by continuity at `ε = 0`:
  have hAB_lim : ∀ α ∈ A \ B, Tendsto
      (fun ε : ℂ ↦ (c α * stdComplexBilin N α (u (x₀ + ε • η)) *
        stdComplexBilin N α (v (x₀ + ε • η)) *
        Complex.cot (stdComplexBilin N α (x₀ + ε • η))) • α)
      (𝓝[≠] 0)
      (𝓝 ((c α * stdComplexBilin N α (u x₀) * stdComplexBilin N α (v x₀) *
        Complex.cot (stdComplexBilin N α x₀)) • α)) := by
    intro α hα
    have hL : Continuous (stdComplexBilin N α) :=
      LinearMap.continuous_of_finiteDimensional _
    have hu0_c : ContinuousAt u (x₀ + (0 : ℂ) • η) := by
      simpa only [zero_smul, add_zero] using hu_diff.continuousAt
    have hv0_c : ContinuousAt v (x₀ + (0 : ℂ) • η) := by
      simpa only [zero_smul, add_zero] using hv_diff.continuousAt
    have hu_c : ContinuousAt (fun ε : ℂ ↦ stdComplexBilin N α (u (x₀ + ε • η))) 0 :=
      ContinuousAt.comp (x := (0 : ℂ)) hL.continuousAt
        (ContinuousAt.comp (x := (0 : ℂ)) hu0_c hpath_c.continuousAt)
    have hv_c : ContinuousAt (fun ε : ℂ ↦ stdComplexBilin N α (v (x₀ + ε • η))) 0 :=
      ContinuousAt.comp (x := (0 : ℂ)) hL.continuousAt
        (ContinuousAt.comp (x := (0 : ℂ)) hv0_c hpath_c.continuousAt)
    have hcot_c : ContinuousAt (fun ε : ℂ ↦ Complex.cot (stdComplexBilin N α (x₀ + ε • η))) 0 := by
      have hfn : (fun ε : ℂ ↦ Complex.cot (stdComplexBilin N α (x₀ + ε • η))) =
          fun ε ↦ Complex.cos (stdComplexBilin N α (x₀ + ε • η)) /
            Complex.sin (stdComplexBilin N α (x₀ + ε • η)) :=
        funext fun _ ↦ Complex.cot_eq_cos_div_sin _
      rw [hfn]
      exact (Complex.continuous_cos.comp (hL.comp hpath_c)).continuousAt.div
        (Complex.continuous_sin.comp (hL.comp hpath_c)).continuousAt
        (by simpa using hx₀_reg α hα)
    have htot_c : ContinuousAt
        (fun ε : ℂ ↦ (c α * stdComplexBilin N α (u (x₀ + ε • η)) *
          stdComplexBilin N α (v (x₀ + ε • η)) *
          Complex.cot (stdComplexBilin N α (x₀ + ε • η))) • α) 0 :=
      (((continuousAt_const.mul hu_c).mul hv_c).mul hcot_c).smul continuousAt_const
    have h0_eq : (c α * stdComplexBilin N α (u (x₀ + (0 : ℂ) • η)) *
        stdComplexBilin N α (v (x₀ + (0 : ℂ) • η)) *
        Complex.cot (stdComplexBilin N α (x₀ + (0 : ℂ) • η))) • α =
        (c α * stdComplexBilin N α (u x₀) * stdComplexBilin N α (v x₀) *
          Complex.cot (stdComplexBilin N α x₀)) • α := by simp
    exact tendsto_nhdsWithin_of_tendsto_nhds (h0_eq ▸ htot_c.tendsto)
  have hsum_lim : Tendsto
      (fun ε : ℂ ↦ ∑ α ∈ A,
        (c α * stdComplexBilin N α (u (x₀ + ε • η)) *
          stdComplexBilin N α (v (x₀ + ε • η)) *
          Complex.cot (stdComplexBilin N α (x₀ + ε • η))) • α)
      (𝓝[≠] 0) (𝓝 (restrictedAmbientMul A B c x₀ (u x₀) (v x₀))) := by
    have hunion : B ∪ (A \ B) = A := Finset.union_sdiff_of_subset hBA
    have hdisj : Disjoint B (A \ B) := Finset.disjoint_sdiff
    have hfn_split : (fun ε : ℂ ↦ ∑ α ∈ A,
        (c α * stdComplexBilin N α (u (x₀ + ε • η)) *
          stdComplexBilin N α (v (x₀ + ε • η)) *
          Complex.cot (stdComplexBilin N α (x₀ + ε • η))) • α) =
        fun ε : ℂ ↦ (∑ β ∈ B,
          (c β * stdComplexBilin N β (u (x₀ + ε • η)) *
            stdComplexBilin N β (v (x₀ + ε • η)) *
            Complex.cot (stdComplexBilin N β (x₀ + ε • η))) • β) +
          (∑ α ∈ A \ B,
            (c α * stdComplexBilin N α (u (x₀ + ε • η)) *
              stdComplexBilin N α (v (x₀ + ε • η)) *
              Complex.cot (stdComplexBilin N α (x₀ + ε • η))) • α) := by
      ext ε
      rw [← Finset.sum_union hdisj, hunion]
    rw [hfn_split]
    have h1 : Tendsto (fun ε : ℂ ↦ ∑ β ∈ B,
        (c β * stdComplexBilin N β (u (x₀ + ε • η)) *
          stdComplexBilin N β (v (x₀ + ε • η)) *
          Complex.cot (stdComplexBilin N β (x₀ + ε • η))) • β)
        (𝓝[≠] 0) (𝓝 0) := by
      simpa using tendsto_sum_finset B hB_lim
    have h2 := tendsto_sum_finset (A \ B) hAB_lim
    have hsum := h1.add h2
    have hrhs : 0 + (∑ α ∈ A \ B,
        (c α * stdComplexBilin N α (u x₀) * stdComplexBilin N α (v x₀) *
          Complex.cot (stdComplexBilin N α x₀)) • α) =
        restrictedAmbientMul A B c x₀ (u x₀) (v x₀) := by
      rw [zero_add, restrictedAmbientMul_apply]
    rwa [hrhs] at hsum
  refine (hsum_lim.mono_left hl_ne).congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with ε hε
  exact (tangentMul_coordTrigPrepotential A c hε _ _).symm

/-! #### Parabolic Counterexample to Unrestricted Lemma 5.2 (`main.tex:1190-1199`) -/

/-- Ambient orthogonal root configuration $\mathcal{A} = \{e_0, e_1, e_2\} \subset \mathbb{C}^3$
for the parabolic counterexample to unrestricted Lemma 5.2. -/
def lemma52CounterA : Finset (Fin 3 → ℂ) :=
  by classical exact {stdBasisVec 0, stdBasisVec 1, stdBasisVec 2}

/-- Subsystem $\mathcal{B} = \{e_1, e_2\} \subset \mathcal{A}$ with mirror intersection
$W_{\mathcal{B}} = \mathbb{C} e_0$. -/
def lemma52CounterB : Finset (Fin 3 → ℂ) :=
  by classical exact {stdBasisVec 1, stdBasisVec 2}

/-- Regular basepoint $x_0 = (\frac{\pi}{4}, 0, 0) \in M_{\mathcal{B}}$ on $W_{\mathcal{B}}$. -/
def lemma52CounterPoint : Fin 3 → ℂ :=
  ![(Real.pi : ℂ) / 4, 0, 0]

/-- Polynomial vector field $u(x) = (1, x_2, 0)$ on $\mathbb{C}^3$, tangent to $W_{\mathcal{B}}$
at every point of $W_{\mathcal{B}}$ with $u(x_0) = e_0 \in W_{\mathcal{B}}$. -/
def lemma52CounterField (x : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![1, x 2, 0]

private lemma mem_lemma52CounterA_iff (α : Fin 3 → ℂ) :
    α ∈ lemma52CounterA ↔ α = stdBasisVec 0 ∨ α = stdBasisVec 1 ∨ α = stdBasisVec 2 := by
  classical simp [lemma52CounterA]

private lemma mem_lemma52CounterB_iff (α : Fin 3 → ℂ) :
    α ∈ lemma52CounterB ↔ α = stdBasisVec 1 ∨ α = stdBasisVec 2 := by
  classical simp [lemma52CounterB]

/-- Verification that `(lemma52CounterA, 1)`, `lemma52CounterB`, `lemma52CounterPoint`, and
`lemma52CounterField` satisfy all standing hypotheses of Section 5 and Lemma 5.2
(`main.tex:1086-1199`). -/
theorem lemma52CounterHypotheses :
    (∀ α ∈ lemma52CounterA, α ≠ 0) ∧
      SatisfiesCommutativityOn (coordTrigPrepotential lemma52CounterA (fun _ ↦ 1))
        (TrigAnalyticDomain (stdComplexBilin 3) lemma52CounterA) ∧
      HasNonzeroCollinearWeights lemma52CounterA (fun _ ↦ 1) ∧
      IsSubsystem lemma52CounterA lemma52CounterB ∧
      lemma52CounterPoint ∈ orthogonalSubspace lemma52CounterB ∧
      (∀ α ∈ lemma52CounterA, α ∉ lemma52CounterB →
        1 - Complex.exp (-2 * Complex.I * stdComplexBilin 3 α lemma52CounterPoint) ∈
          Complex.slitPlane) ∧
      ContDiff ℂ ⊤ lemma52CounterField ∧
      (∀ y ∈ orthogonalSubspace lemma52CounterB,
        lemma52CounterField y ∈ orthogonalSubspace lemma52CounterB) ∧
      lemma52CounterField lemma52CounterPoint = stdBasisVec 0 := by
  have h0 : ∀ α ∈ lemma52CounterA, α ≠ 0 := by
    intro α hα h00
    rcases (mem_lemma52CounterA_iff α).mp hα with rfl | rfl | rfl
    · simpa [stdBasisVec_apply] using congrFun h00 0
    · simpa [stdBasisVec_apply] using congrFun h00 1
    · simpa [stdBasisVec_apply] using congrFun h00 2
  have hcomm : SatisfiesCommutativityOn (coordTrigPrepotential lemma52CounterA (fun _ ↦ 1))
      (TrigAnalyticDomain (stdComplexBilin 3) lemma52CounterA) := by
    refine (satisfiesCommutativityOn_iff _ _).mpr fun x hx ↦ ?_
    refine (satisfiesCommutativityAt_coordTrigPrepotential_iff _ _ hx).mpr fun a b ↦ ?_
    rw [cotangentBivectorSum_apply]
    refine Finset.sum_eq_zero fun α hα ↦ Finset.sum_eq_zero fun β hβ ↦ ?_
    have horth : α = β ∨ stdComplexBilin 3 α β = 0 := by
      rcases (mem_lemma52CounterA_iff α).mp hα with rfl | rfl | rfl <;>
        rcases (mem_lemma52CounterA_iff β).mp hβ with rfl | rfl | rfl <;>
        first | exact Or.inl rfl | (right; simp [stdComplexBilin_apply, stdBasisVec_apply])
    rcases horth with rfl | h00
    · rw [wedge2_self, smul_zero]
    · rw [h00, mul_zero, zero_mul, zero_mul, zero_mul, zero_smul]
  have hw : HasNonzeroCollinearWeights lemma52CounterA (fun _ ↦ 1) := by
    rw [hasNonzeroCollinearWeights_iff]
    intro α hα δ hδ hδne α₀ hα₀
    have hcol_eq : collinearSet lemma52CounterA α = {α} := by
      classical
      ext γ
      rw [mem_collinearSet, Finset.mem_singleton]
      refine ⟨fun ⟨hγA, hcol⟩ ↦ ?_, fun h ↦ ⟨h.symm ▸ hα, h.symm ▸ IsCollinear.refl α⟩⟩
      rcases (isCollinear_iff γ α).mp hcol with ⟨k, hk0, hγeq⟩
      rcases (mem_lemma52CounterA_iff α).mp hα with rfl | rfl | rfl <;>
        rcases (mem_lemma52CounterA_iff γ).mp hγA with rfl | rfl | rfl
      · rfl
      · exfalso; exact hk0 (by simpa [stdBasisVec_apply] using (congrFun hγeq 0).symm)
      · exfalso; exact hk0 (by simpa [stdBasisVec_apply] using (congrFun hγeq 0).symm)
      · exfalso; exact hk0 (by simpa [stdBasisVec_apply] using (congrFun hγeq 1).symm)
      · rfl
      · exfalso; exact hk0 (by simpa [stdBasisVec_apply] using (congrFun hγeq 1).symm)
      · exfalso; exact hk0 (by simpa [stdBasisVec_apply] using (congrFun hγeq 2).symm)
      · exfalso; exact hk0 (by simpa [stdBasisVec_apply] using (congrFun hγeq 2).symm)
      · rfl
    rw [hcol_eq] at hδ hα₀
    have hα₀_eq : α₀ = α := Finset.mem_singleton.mp hα₀
    have hδ_eq : δ = {α} := by
      rcases hδne with ⟨γ, hγ⟩
      have hγα := Finset.mem_singleton.mp (hδ hγ)
      subst hγα
      exact Finset.Subset.antisymm hδ (Finset.singleton_subset_iff.mpr hγ)
    rw [hα₀_eq, hδ_eq, collinearWeight_apply, Finset.sum_singleton,
      collinearRatio_spec (h0 α hα) (one_smul ℂ α).symm]
    norm_num
  have hsub : IsSubsystem lemma52CounterA lemma52CounterB := by
    rw [isSubsystem_iff]
    refine ⟨Submodule.span ℂ (lemma52CounterB : Set (Fin 3 → ℂ)), fun α ↦ ?_⟩
    rw [mem_lemma52CounterB_iff, mem_lemma52CounterA_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl),
          Submodule.subset_span (by rw [Finset.mem_coe, mem_lemma52CounterB_iff]; simp)⟩
      · exact ⟨Or.inr (Or.inr rfl),
          Submodule.subset_span (by rw [Finset.mem_coe, mem_lemma52CounterB_iff]; simp)⟩
    · rintro ⟨rfl | rfl | rfl, hsp⟩
      · exfalso
        have h0_coord : ∀ w ∈ Submodule.span ℂ (lemma52CounterB : Set (Fin 3 → ℂ)), w 0 = 0 := by
          intro w hw
          refine Submodule.span_induction (fun v hv ↦ ?_) (by simp)
            (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun c a _ ha ↦ by simp [ha]) hw
          rcases (mem_lemma52CounterB_iff v).mp hv with rfl | rfl <;> simp [stdBasisVec_apply]
        have h10 : (stdBasisVec (0 : Fin 3) : Fin 3 → ℂ) 0 = 0 := h0_coord _ hsp
        simp [stdBasisVec_apply] at h10
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hx₀_B : lemma52CounterPoint ∈ orthogonalSubspace lemma52CounterB := by
    rw [mem_orthogonalSubspace]
    intro β hβ
    rcases (mem_lemma52CounterB_iff β).mp hβ with rfl | rfl <;>
      simp [stdComplexBilin_apply, stdBasisVec_apply, lemma52CounterPoint]
  have hx₀_slit : ∀ α ∈ lemma52CounterA, α ∉ lemma52CounterB →
      1 - Complex.exp (-2 * Complex.I * stdComplexBilin 3 α lemma52CounterPoint) ∈
        Complex.slitPlane := by
    intro α hα hnotB
    rcases (mem_lemma52CounterA_iff α).mp hα with rfl | h12
    · have hpair : stdComplexBilin 3 (stdBasisVec 0) lemma52CounterPoint =
          (Real.pi : ℂ) / 4 := by
        simp [stdComplexBilin_apply, stdBasisVec_apply, lemma52CounterPoint]
      rw [hpair, Complex.mem_slitPlane_iff]
      right
      have harg : -2 * Complex.I * ((Real.pi : ℂ) / 4) =
          ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I]
      have hsin : Complex.sin ((-Real.pi / 2 : ℝ) : ℂ) = -1 := by
        rw [← Complex.ofReal_sin, neg_div, Real.sin_neg, Real.sin_pi_div_two]
        simp
      have hcos : Complex.cos ((-Real.pi / 2 : ℝ) : ℂ) = 0 := by
        rw [← Complex.ofReal_cos, neg_div, Real.cos_neg, Real.cos_pi_div_two]
        simp
      rw [hcos, hsin]
      simp
    · exact False.elim (hnotB ((mem_lemma52CounterB_iff α).mpr h12))
  have hu_smooth : ContDiff ℂ ⊤ lemma52CounterField := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_const
    · simpa [lemma52CounterField] using (contDiff_apply ℂ (fun _ : Fin 3 ↦ ℂ) (2 : Fin 3))
    · exact contDiff_const
  have hu_tan : ∀ y ∈ orthogonalSubspace lemma52CounterB,
      lemma52CounterField y ∈ orthogonalSubspace lemma52CounterB := by
    intro y hy
    have hy2 : y 2 = 0 := by
      have h := mem_orthogonalSubspace.mp hy (stdBasisVec 2)
        ((mem_lemma52CounterB_iff _).mpr (Or.inr rfl))
      simpa [stdComplexBilin_apply, stdBasisVec_apply] using h
    rw [mem_orthogonalSubspace]
    intro β hβ
    rcases (mem_lemma52CounterB_iff β).mp hβ with rfl | rfl <;>
      simp [stdComplexBilin_apply, stdBasisVec_apply, lemma52CounterField, hy2]
  have hu_val : lemma52CounterField lemma52CounterPoint = stdBasisVec 0 := by
    ext i; fin_cases i <;> simp [lemma52CounterField, lemma52CounterPoint, stdBasisVec_apply]
  exact ⟨h0, hcomm, hw, hsub, hx₀_B, hx₀_slit, hu_smooth, hu_tan, hu_val⟩

private lemma real_angle_mem_slitPlane {θ : ℝ} (hpos : 0 < θ) (hlt : θ < Real.pi / 2) :
    1 - Complex.exp (-2 * Complex.I * (θ : ℂ)) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  have harg : -2 * Complex.I * (θ : ℂ) = ((-2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have him : (1 - (↑(Real.cos (-2 * θ)) + ↑(Real.sin (-2 * θ)) * Complex.I)).im =
      Real.sin (2 * θ) := by
    have hodd : Real.sin (-2 * θ) = -Real.sin (2 * θ) := by
      rw [show -2 * θ = -(2 * θ) by ring, Real.sin_neg]
    simp only [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add,
      zero_sub, hodd, neg_neg]
  rw [him]
  exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'

/-- **Counterexample to Unrestricted Lemma 5.2** (`main.tex:1190-1199`): for the polynomial
extension $u(x) = (1, x_2, 0)$ tangent to $W_{\mathcal{B}}$ along $W_{\mathcal{B}}$, the product
$u(x) \ast_x u(x)$ has NO unrestricted limit as $x \to x_0$ inside `TrigAnalyticDomain`
(approaching along $x_a(t) = (\frac{\pi}{4}, a t^2, t)$ yields distinct limits with $1$-st
component $a^{-1}$ for $a = 1$ and $a = 2$). -/
theorem not_exists_tendsto_lemma52Counter :
    ¬∃ L : Fin 3 → ℂ,
      Tendsto
        (fun x ↦ tangentMul (coordTrigPrepotential lemma52CounterA (fun _ ↦ 1))
          x (lemma52CounterField x) (lemma52CounterField x))
        (𝓝 lemma52CounterPoint ⊓
          𝓟 (TrigAnalyticDomain (stdComplexBilin 3) lemma52CounterA))
        (𝓝 L) := by
  rintro ⟨L, hL⟩
  let γ : ℝ → ℝ → (Fin 3 → ℂ) := fun a t ↦ ![(Real.pi : ℂ) / 4, ((a * t ^ 2 : ℝ) : ℂ), (t : ℂ)]
  have hγ_nhds_all : ∀ a : ℝ, Tendsto (γ a) (𝓝[>] 0) (𝓝 lemma52CounterPoint) := fun a ↦ by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simp [γ, lemma52CounterPoint]
    · have hc : Continuous (fun t : ℝ ↦ ((a * t ^ 2 : ℝ) : ℂ)) := by fun_prop
      simpa [γ, lemma52CounterPoint] using hc.continuousAt.tendsto (x := (0 : ℝ))
    · have hc : Continuous (fun t : ℝ ↦ (t : ℂ)) := Complex.continuous_ofReal
      simpa [γ, lemma52CounterPoint] using hc.continuousAt.tendsto (x := (0 : ℝ))
  have hγ_dom_all : ∀ a : ℝ, 0 < a → ∀ᶠ t : ℝ in 𝓝[>] 0,
      γ a t ∈ TrigAnalyticDomain (stdComplexBilin 3) lemma52CounterA := fun a ha ↦ by
    have hbound : 0 < min (Real.pi / 4) (Real.sqrt (Real.pi / (4 * a))) :=
      lt_min (by positivity) (Real.sqrt_pos.mpr (div_pos Real.pi_pos (by positivity)))
    filter_upwards [Ioo_mem_nhdsGT hbound] with t ⟨ht0, ht_top⟩
    have ht_lt1 : t < Real.pi / 2 :=
      lt_trans (lt_of_lt_of_le ht_top (min_le_left _ _)) (by linarith [Real.pi_pos])
    have hat_lt : a * t ^ 2 < Real.pi / 2 := by
      have ht_sq : t ^ 2 < Real.pi / (4 * a) := by
        have hle := lt_of_lt_of_le ht_top (min_le_right _ _)
        have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (Real.pi / (4 * a))]) hle
        rwa [Real.sq_sqrt (div_nonneg Real.pi_pos.le (by positivity))] at hsq
      rw [div_mul_eq_div_div] at ht_sq
      have hmul := (lt_div_iff₀ ha).mp ht_sq
      linarith [Real.pi_pos]
    rw [mem_trigAnalyticDomain]
    intro α hα
    rcases (mem_lemma52CounterA_iff α).mp hα with rfl | rfl | rfl
    · have h0_eq : stdComplexBilin 3 (stdBasisVec 0) (γ a t) =
          stdComplexBilin 3 (stdBasisVec 0) lemma52CounterPoint := by
        simp [stdComplexBilin_apply, stdBasisVec_apply, γ, lemma52CounterPoint]
      rw [h0_eq]
      exact lemma52CounterHypotheses.2.2.2.2.2.1 (stdBasisVec 0)
        ((mem_lemma52CounterA_iff _).mpr (Or.inl rfl))
        (by rw [mem_lemma52CounterB_iff]; intro h; rcases h with h | h <;>
          [simpa [stdBasisVec_apply] using congrFun h 0;
           simpa [stdBasisVec_apply] using congrFun h 0])
    · have h1_eq : stdComplexBilin 3 (stdBasisVec 1) (γ a t) = ((a * t ^ 2 : ℝ) : ℂ) := by
        simp [stdComplexBilin_apply, stdBasisVec_apply, γ]
      rw [h1_eq]
      exact real_angle_mem_slitPlane (mul_pos ha (sq_pos_of_pos ht0)) hat_lt
    · have h2_eq : stdComplexBilin 3 (stdBasisVec 2) (γ a t) = (t : ℂ) := by
        simp [stdComplexBilin_apply, stdBasisVec_apply, γ]
      rw [h2_eq]
      exact real_angle_mem_slitPlane ht0 ht_lt1
  have hcurve_lim : ∀ a : ℝ, 0 < a →
      Tendsto (fun t : ℝ ↦
        (tangentMul (coordTrigPrepotential lemma52CounterA (fun _ ↦ 1))
          (γ a t) (lemma52CounterField (γ a t)) (lemma52CounterField (γ a t))) 1)
        (𝓝[>] (0 : ℝ)) (𝓝 ((a : ℂ)⁻¹)) := by
    intro a ha
    have hcot_lim : Tendsto (fun ε : ℂ ↦ ε * Complex.cot ((a : ℂ) * ε))
        (𝓝[≠] 0) (𝓝 ((a : ℂ)⁻¹)) :=
      tendsto_mul_cot_nhdsNE_zero (Complex.ofReal_ne_zero.mpr ha.ne')
    have hsq_tend : Tendsto (fun t : ℝ ↦ ((t ^ 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by
          have hc : Continuous (fun t : ℝ ↦ ((t ^ 2 : ℝ) : ℂ)) := by fun_prop
          simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.continuousAt.tendsto (x := (0 : ℝ))),
          eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦
            Complex.ofReal_ne_zero.mpr (sq_pos_of_pos ht).ne'⟩
    refine (hcot_lim.comp hsq_tend).congr' ?_
    filter_upwards [hγ_dom_all a ha] with t ht_dom
    dsimp only [Function.comp_apply]
    rw [tangentMul_coordTrigPrepotential _ _ ht_dom]
    classical
    have hA_sum : ∀ g : (Fin 3 → ℂ) → (Fin 3 → ℂ),
        (∑ α ∈ lemma52CounterA, g α) 1 = g (stdBasisVec 0) 1 + g (stdBasisVec 1) 1 +
          g (stdBasisVec 2) 1 := by
      intro g
      have h01 : (stdBasisVec 0 : Fin 3 → ℂ) ≠ stdBasisVec 1 := fun h ↦ by
        simpa [stdBasisVec_apply] using congrFun h 0
      have h02 : (stdBasisVec 0 : Fin 3 → ℂ) ≠ stdBasisVec 2 := fun h ↦ by
        simpa [stdBasisVec_apply] using congrFun h 0
      have h12 : (stdBasisVec 1 : Fin 3 → ℂ) ≠ stdBasisVec 2 := fun h ↦ by
        simpa [stdBasisVec_apply] using congrFun h 1
      have hA_def : lemma52CounterA = {stdBasisVec 0, stdBasisVec 1, stdBasisVec 2} := by
        dsimp [lemma52CounterA]
      rw [hA_def, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton, Pi.add_apply, Pi.add_apply, add_assoc]
    rw [hA_sum]
    simp only [Pi.smul_apply, stdBasisVec_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      smul_eq_mul, mul_zero, mul_one, zero_add, add_zero, stdComplexBilin_apply,
      Fin.sum_univ_three, lemma52CounterField, γ]
    push_cast; ring_nf
  have hL_coord : ∀ a : ℝ, 0 < a → L 1 = (a : ℂ)⁻¹ := fun a ha ↦ by
    have hγ_inf : Tendsto (γ a) (𝓝[>] 0)
        (𝓝 lemma52CounterPoint ⊓
          𝓟 (TrigAnalyticDomain (stdComplexBilin 3) lemma52CounterA)) :=
      tendsto_inf.mpr ⟨hγ_nhds_all a, tendsto_principal.mpr (hγ_dom_all a ha)⟩
    have hcomp1 := ((continuous_apply (1 : Fin 3)).tendsto L).comp (hL.comp hγ_inf)
    exact tendsto_nhds_unique hcomp1 (hcurve_lim a ha)
  have h1 := hL_coord 1 zero_lt_one
  have h2 := hL_coord 2 zero_lt_two
  rw [h1] at h2
  norm_num at h2

end TangentMulAndLemma52

/-! ### Lemma 5.3 (Tangent-Space Closure) and Theorem 5.1 (Restricted Commutativity) -/

section Lemma53AndTheorem51

private lemma exists_stdComplexBilin_eq_one_and_mem_orth_sub {N : ℕ}
    (p : Submodule ℂ (Fin N → ℂ)) {u : Fin N → ℂ} (hu : u ∉ p) :
    ∃ z : Fin N → ℂ, stdComplexBilin N u z = 1 ∧ ∀ w ∈ p, stdComplexBilin N w z = 0 := by
  obtain ⟨f, hfu, hfp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hu inferInstance
  let z₀ : Fin N → ℂ := fun i ↦ f (stdBasisVec i)
  have hz₀ : ∀ w : Fin N → ℂ, stdComplexBilin N w z₀ = f w := fun w ↦ by
    conv_rhs => rw [show w = ∑ i : Fin N, w i • stdBasisVec i by ext m; simp [stdBasisVec_apply],
      map_sum]
    simp [z₀, stdComplexBilin_apply]
  refine ⟨(f u)⁻¹ • z₀, by rw [map_smul, hz₀ u, smul_eq_mul, inv_mul_cancel₀ hfu], fun w hw ↦ ?_⟩
  have hfw : f w = 0 := by
    have hm : f w ∈ Submodule.map f p := Submodule.mem_map_of_mem hw
    rwa [hfp, Submodule.mem_bot] at hm
  rw [map_smul, hz₀ w, hfw, smul_zero]

/-- **Lemma 5.3** (`\label{closedalgebra FF}`, `main.tex:1203-1205`): if
`coordTrigPrepotential A c` satisfies the commutativity equations, $\mathcal{B} \subseteq
\mathcal{A}$ is a subsystem spanned by $S \subseteq \mathcal{B}$, and $C_\delta^{\alpha_0} \neq 0$
for all $\alpha \in S$, then for every regular basepoint $x_0 \in M_{\mathcal{B}}$ and all tangent
vectors $u, v \in W_{\mathcal{B}}$, the restricted product `restrictedAmbientMul A B c x₀ u v`
belongs to $W_{\mathcal{B}}$. -/
theorem restrictedAmbientMul_mem_orthogonalSubspace {N : ℕ} {A B S : Finset (Fin N → ℂ)}
    {c : (Fin N → ℂ) → ℂ} (h0 : ∀ α ∈ A, α ≠ 0)
    (hsub : IsSubsystem A B) (hS_sub : S ⊆ B)
    (hS_span : Submodule.span ℂ (S : Set (Fin N → ℂ)) =
      Submodule.span ℂ (B : Set (Fin N → ℂ)))
    (hw : HasNonzeroCollinearWeightsOn A S c)
    (hcomm : SatisfiesCommutativityOn (coordTrigPrepotential A c)
      (TrigAnalyticDomain (stdComplexBilin N) A))
    {x₀ u v : Fin N → ℂ}
    (hx₀_B : x₀ ∈ orthogonalSubspace B)
    (hx₀_reg : ∀ α ∈ A \ B, Complex.sin (stdComplexBilin N α x₀) ≠ 0)
    (hu : u ∈ orthogonalSubspace B) (hv : v ∈ orthogonalSubspace B) :
    restrictedAmbientMul A B c x₀ u v ∈ orthogonalSubspace B := by
  classical
  have hcot := cotangentBivectorSum_eq_zero_on_trigRegDomain_of_satisfiesCommutativityOn h0 hcomm
  rcases (isSubsystem_iff A B).mp hsub with ⟨W_sub, hBW⟩
  have hBA : B ⊆ A := fun α hα ↦ ((hBW α).mp hα).1
  -- Suffices to check `(β₀, L) = 0` for all `β₀ ∈ S`, since `span S = span B`:
  suffices hS_orth : ∀ β₀ ∈ S, stdComplexBilin N β₀ (restrictedAmbientMul A B c x₀ u v) = 0 by
    rw [mem_orthogonalSubspace]
    intro β hβ
    have hβ_sp : β ∈ Submodule.span ℂ (S : Set (Fin N → ℂ)) := by
      rw [hS_span]; exact Submodule.subset_span hβ
    refine Submodule.span_induction (fun s hs ↦ hS_orth s hs)
      (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add, LinearMap.add_apply, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [map_smul, LinearMap.smul_apply, ha, smul_zero]) hβ_sp
  intro β₀ hβ₀S
  have hβ₀B : β₀ ∈ B := hS_sub hβ₀S
  have hβ₀A : β₀ ∈ A := hBA hβ₀B
  -- Collinear set `collinearSet A β₀` is contained in `B` because `B` is a subsystem:
  have hcol_sub_B : collinearSet A β₀ ⊆ B := by
    have hβ₀W : β₀ ∈ W_sub := ((hBW β₀).mp hβ₀B).2
    intro γ hγ
    rcases (isCollinear_iff γ β₀).mp (mem_collinearSet.mp hγ).2 with ⟨k, _, rfl⟩
    exact (hBW _).mpr ⟨(mem_collinearSet.mp hγ).1, W_sub.smul_mem k hβ₀W⟩
  -- Pick `w` with `(β₀, w) = 1`:
  obtain ⟨w, hβ₀w, _⟩ := exists_stdComplexBilin_eq_one_and_mem_orth_sub ⊥
    (show β₀ ∉ (⊥ : Submodule ℂ (Fin N → ℂ)) by simp [h0 β₀ hβ₀A])
  -- Pick `z ∈ ker (β₀, ·)` separating all `γ ∈ B \ collinearSet A β₀`:
  let Hβ₀ : Submodule ℂ (Fin N → ℂ) := LinearMap.ker (stdComplexBilin N β₀)
  let B_other := B \ collinearSet A β₀
  let forms : Finset (Hβ₀ →ₗ[ℂ] ℂ) :=
    B_other.image fun γ ↦ (stdComplexBilin N γ).comp Hβ₀.subtype
  obtain ⟨z, hz_forms⟩ := exists_forall_apply_ne_zero forms (fun f hf hf0 ↦ by
    rcases Finset.mem_image.mp hf with ⟨γ, hγo, rfl⟩
    have hγB : γ ∈ B := (Finset.mem_sdiff.mp hγo).1
    have hγ_ncol : ¬IsCollinear γ β₀ := fun hc ↦
      (Finset.mem_sdiff.mp hγo).2 (mem_collinearSet.mpr ⟨hBA hγB, hc⟩)
    obtain ⟨zγ, hγz, hzβ₀⟩ := exists_stdComplexBilin_eq_one_and_mem_orth_sub (ℂ ∙ β₀)
      (fun hm ↦ by
        rcases Submodule.mem_span_singleton.mp hm with ⟨k, hk⟩
        exact hγ_ncol ((isCollinear_iff γ β₀).mpr
          ⟨k, fun hk0 ↦ h0 γ (hBA hγB) (by simp [← hk, hk0]), hk.symm⟩))
    have hzH : zγ ∈ Hβ₀ := hzβ₀ β₀ (Submodule.mem_span_singleton_self β₀)
    have hval := LinearMap.congr_fun hf0 ⟨zγ, hzH⟩
    dsimp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.zero_apply] at hval
    exact one_ne_zero (hγz.symm.trans hval))
  have hz_β₀ : stdComplexBilin N β₀ z.1 = 0 := z.2
  have hz_other : ∀ γ ∈ B_other, stdComplexBilin N γ z.1 ≠ 0 := fun γ hγ ↦
    hz_forms _ (Finset.mem_image_of_mem _ hγ)
  -- Perturb `y(ε) := x₀ + ε • z.1` along `ker (β₀, ·)` (`ε ∈ 𝓝[≠] 0`):
  let y : ℂ → Fin N → ℂ := fun ε ↦ x₀ + ε • z.1
  have hy_β₀ : ∀ ε : ℂ, Complex.sin (stdComplexBilin N β₀ (y ε)) = 0 := fun ε ↦ by
    rw [show stdComplexBilin N β₀ (y ε) = 0 by
      simp [y, map_add, map_smul, mem_orthogonalSubspace.mp hx₀_B β₀ hβ₀B, hz_β₀],
      Complex.sin_zero]
  have hev_noncol : ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ α ∈ A, ¬IsCollinear α β₀ →
      Complex.sin (stdComplexBilin N α (y ε)) ≠ 0 := by
    have hAB_ev : ∀ᶠ ε : ℂ in 𝓝 0, ∀ α ∈ A \ B,
        Complex.sin (stdComplexBilin N α (y ε)) ≠ 0 :=
      (Filter.eventually_all_finset (A \ B)).mpr fun α hα ↦ by
        have hc : Continuous (fun ε : ℂ ↦ Complex.sin (stdComplexBilin N α (y ε))) := by
          have hL : Continuous (stdComplexBilin N α) :=
            LinearMap.continuous_of_finiteDimensional _
          have hp : Continuous y := by dsimp [y]; fun_prop
          exact Complex.continuous_sin.comp (hL.comp hp)
        exact hc.continuousAt.eventually_ne (by simpa [y] using hx₀_reg α hα)
    have hBo_ev : ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ γ ∈ B_other,
        Complex.sin (stdComplexBilin N γ (y ε)) ≠ 0 :=
      (Filter.eventually_all_finset B_other).mpr fun γ hγ ↦ by
        have hγB : γ ∈ B := (Finset.mem_sdiff.mp hγ).1
        have hpos : 0 < Real.pi / ‖stdComplexBilin N γ z.1‖ :=
          div_pos Real.pi_pos (norm_pos_iff.mpr (hz_other γ hγ))
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hpos),
          self_mem_nhdsWithin] with ε hball hε0 hs0
        have hlin : stdComplexBilin N γ (y ε) = ε * stdComplexBilin N γ z.1 := by
          simp [y, map_add, map_smul, mem_orthogonalSubspace.mp hx₀_B γ hγB]
        rw [hlin] at hs0
        rcases Complex.sin_eq_zero_iff.mp hs0 with ⟨n, hn⟩
        have hn_ne : n ≠ 0 := fun hn0 ↦ by
          rw [hn0, Int.cast_zero, zero_mul] at hn
          exact mul_ne_zero hε0 (hz_other γ hγ) hn
        have hge1 : (1 : ℝ) ≤ ‖(n : ℂ)‖ := by
          rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hn_ne
        have hnorm_eq := congrArg norm hn.symm
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hnorm_eq
        have hlt_prod : ‖ε‖ * ‖stdComplexBilin N γ z.1‖ < Real.pi :=
          (lt_div_iff₀ (norm_pos_iff.mpr (hz_other γ hγ))).mp (by simpa using hball)
        have hge_prod : Real.pi ≤ ‖(n : ℂ)‖ * Real.pi :=
          le_mul_of_one_le_left Real.pi_pos.le hge1
        linarith
    filter_upwards [nhdsWithin_le_nhds hAB_ev, hBo_ev] with ε h1 h2 α hα hncol
    by_cases hαB : α ∈ B
    · exact h2 α (Finset.mem_sdiff.mpr ⟨hαB, fun hm ↦ hncol (mem_collinearSet.mp hm).2⟩)
    · exact h1 α (Finset.mem_sdiff.mpr ⟨hα, hαB⟩)
  -- Apply `cotangentBivectorSum_mirror_residue_at` with `a = u`, `b = w`, and pair with `(w, v)`:
  let φ := wedgeEvalLinear (stdComplexBilin N) w v
  have hev_zero : (fun ε : ℂ ↦ ∑ α ∈ A \ B,
      c α * stdComplexBilin N β₀ α * stdComplexBilin N α u * stdComplexBilin N α v *
        Complex.cot (stdComplexBilin N α (y ε))) =ᶠ[𝓝[≠] 0] fun _ ↦ 0 := by
    filter_upwards [hev_noncol] with ε hε
    have hm_res := cotangentBivectorSum_mirror_residue_at h0 hcot hβ₀A
      ((hasNonzeroCollinearWeightsOn_iff A S c).mp hw β₀ hβ₀S)
      (hy_β₀ ε) hε u w
    have hφ_res : φ (∑ α ∈ A \ collinearSet A β₀,
        (c α * stdComplexBilin N β₀ α * Complex.cot (stdComplexBilin N α (y ε)) *
          wedgeForm (stdComplexBilin N) β₀ α u w) • wedge2 β₀ α) = 0 := by
      rw [hm_res, map_zero]
    have hsplit_set : A \ collinearSet A β₀ = B_other ∪ (A \ B) := by
      ext α
      simp only [B_other, Finset.mem_sdiff, Finset.mem_union]
      refine ⟨fun ⟨hαA, hnotC⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hαB : α ∈ B
        · exact Or.inl ⟨hαB, hnotC⟩
        · exact Or.inr ⟨hαA, hαB⟩
      · rcases h with ⟨hαB, hnotC⟩ | ⟨hαA, hnotB⟩
        · exact ⟨hBA hαB, hnotC⟩
        · exact ⟨hαA, fun hC ↦ hnotB (hcol_sub_B hC)⟩
    have hdisj_set : Disjoint B_other (A \ B) :=
      Finset.disjoint_left.mpr fun α h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
    rw [hsplit_set, Finset.sum_union hdisj_set, map_add] at hφ_res
    -- All `B_other` terms vanish identically because `u ∈ orthogonalSubspace B` and `β₀ ∈ B`:
    have hBo_zero : φ (∑ γ ∈ B_other,
        (c γ * stdComplexBilin N β₀ γ * Complex.cot (stdComplexBilin N γ (y ε)) *
          wedgeForm (stdComplexBilin N) β₀ γ u w) • wedge2 β₀ γ) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun γ hγ ↦ ?_
      have hwf0 : wedgeForm (stdComplexBilin N) β₀ γ u w = 0 := by
        rw [wedgeForm_apply, mem_orthogonalSubspace.mp hu β₀ hβ₀B,
          mem_orthogonalSubspace.mp hu γ (Finset.mem_sdiff.mp hγ).1]
        ring
      rw [hwf0, mul_zero, zero_smul, map_zero]
    rw [hBo_zero, zero_add, map_sum] at hφ_res
    -- On `A \ B`, `wedgeForm β₀ α u w = -(α, u)` and `φ (wedge2 β₀ α) = (α, v)`:
    have hAB_simp : (∑ α ∈ A \ B,
        φ ((c α * stdComplexBilin N β₀ α * Complex.cot (stdComplexBilin N α (y ε)) *
          wedgeForm (stdComplexBilin N) β₀ α u w) • wedge2 β₀ α)) =
        -(∑ α ∈ A \ B, c α * stdComplexBilin N β₀ α * stdComplexBilin N α u *
          stdComplexBilin N α v * Complex.cot (stdComplexBilin N α (y ε))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hwf1 : wedgeForm (stdComplexBilin N) β₀ α u w = -stdComplexBilin N α u := by
        rw [wedgeForm_apply, mem_orthogonalSubspace.mp hu β₀ hβ₀B, hβ₀w]; ring
      have hφ1 : φ (wedge2 β₀ α) = stdComplexBilin N α v := by
        dsimp only [φ]
        rw [wedgeEvalLinear_wedge2, wedgeForm_apply, hβ₀w,
          mem_orthogonalSubspace.mp hv β₀ hβ₀B]; ring
      rw [map_smul, smul_eq_mul, hwf1, hφ1]; ring
    rw [hAB_simp] at hφ_res
    exact neg_eq_zero.mp hφ_res
  -- Pass to `ε → 0`:
  have hlim_sum : Tendsto
      (fun ε : ℂ ↦ ∑ α ∈ A \ B,
        c α * stdComplexBilin N β₀ α * stdComplexBilin N α u * stdComplexBilin N α v *
          Complex.cot (stdComplexBilin N α (y ε)))
      (𝓝[≠] 0)
      (𝓝 (∑ α ∈ A \ B,
        c α * stdComplexBilin N β₀ α * stdComplexBilin N α u * stdComplexBilin N α v *
          Complex.cot (stdComplexBilin N α x₀))) := by
    refine tendsto_sum_finset (A \ B) fun α hα ↦ ?_
    have hc : ContinuousAt (fun ε : ℂ ↦ Complex.cot (stdComplexBilin N α (y ε))) 0 := by
      have hL : Continuous (stdComplexBilin N α) :=
        LinearMap.continuous_of_finiteDimensional _
      have hpath : Continuous y := by dsimp [y]; fun_prop
      have hfn : (fun ε : ℂ ↦ Complex.cot (stdComplexBilin N α (y ε))) =
          fun ε ↦ Complex.cos (stdComplexBilin N α (y ε)) /
            Complex.sin (stdComplexBilin N α (y ε)) :=
        funext fun _ ↦ Complex.cot_eq_cos_div_sin _
      rw [hfn]
      exact (Complex.continuous_cos.comp (hL.comp hpath)).continuousAt.div
        (Complex.continuous_sin.comp (hL.comp hpath)).continuousAt
        (by simpa [y] using hx₀_reg α hα)
    have hy0 : Complex.cot (stdComplexBilin N α (y 0)) =
        Complex.cot (stdComplexBilin N α x₀) := by simp [y]
    exact tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds (hy0 ▸ hc.tendsto))
  have hlim0 := tendsto_nhds_unique hlim_sum (tendsto_const_nhds.congr' hev_zero.symm)
  have hexp : stdComplexBilin N β₀ (restrictedAmbientMul A B c x₀ u v) =
      ∑ α ∈ A \ B,
        c α * stdComplexBilin N β₀ α * stdComplexBilin N α u * stdComplexBilin N α v *
          Complex.cot (stdComplexBilin N α x₀) := by
    have hmul_def : restrictedAmbientMul A B c x₀ u v =
        ∑ α ∈ A \ B,
          (c α * stdComplexBilin N α u * stdComplexBilin N α v *
            Complex.cot (stdComplexBilin N α x₀)) • α := by
      rw [restrictedAmbientMul_apply]
    rw [hmul_def, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_smul, smul_eq_mul]; ring
  rw [hexp, hlim0]

/-- Projection identity relating `restrictedAmbientMul` on $W_{\mathcal{B}}$ to `tangentMul` of
the projected prepotential on $\mathbb{C}^n$ (`main.tex:1231-1234`). -/
theorem projCoord_restrictedAmbientMul_eq_tangentMul {n N : ℕ}
    (A B : Finset (Fin N → ℂ)) (f : Fin n → (Fin N → ℂ)) (c : (Fin N → ℂ) → ℂ)
    {ξ : Fin n → ℂ}
    (hξ : ξ ∈ TrigAnalyticDomain (stdComplexBilin n) (restrictedConfig A B f))
    (ξ₁ ξ₂ : Fin n → ℂ) :
    projCoord f (restrictedAmbientMul A B c (embedCoord f ξ)
        (embedCoord f ξ₁) (embedCoord f ξ₂)) =
      tangentMul
        (coordTrigPrepotential (restrictedConfig A B f) (restrictedMultiplicity A B f c))
        ξ ξ₁ ξ₂ := by
  classical
  have hmaps : ∀ α ∈ A \ B, projCoord f α ∈ (A \ B).image (projCoord f) :=
    fun α hα ↦ Finset.mem_image_of_mem _ hα
  have hcfg : restrictedConfig A B f = (A \ B).image (projCoord f) := by
    dsimp [restrictedConfig]
  rw [tangentMul_coordTrigPrepotential _ _ hξ]
  ext r
  have hmul_def : restrictedAmbientMul A B c (embedCoord f ξ)
      (embedCoord f ξ₁) (embedCoord f ξ₂) =
      ∑ α ∈ A \ B,
        (c α * stdComplexBilin N α (embedCoord f ξ₁) *
          stdComplexBilin N α (embedCoord f ξ₂) *
          Complex.cot (stdComplexBilin N α (embedCoord f ξ))) • α := by
    rw [restrictedAmbientMul_apply]
  rw [projCoord_apply, hmul_def, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, stdComplexBilin_embedCoord,
    ← projCoord_apply f _ r]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, hcfg, Finset.sum_apply]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hmc : restrictedMultiplicity A B f c γ = ∑ α ∈ A \ B with projCoord f α = γ, c α := by
    dsimp [restrictedMultiplicity]
  rw [Pi.smul_apply, smul_eq_mul, hmc, Finset.sum_mul, Finset.sum_mul,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [(Finset.mem_filter.mp hα).2]

private lemma eventually_ray_mem_trigAnalyticDomain_of_orthogonal {N : ℕ}
    {A B : Finset (Fin N → ℂ)} {x₀ η : Fin N → ℂ}
    (hx₀_B : x₀ ∈ orthogonalSubspace B)
    (hx₀_slit : ∀ α ∈ A \ B,
      1 - Complex.exp (-2 * Complex.I * stdComplexBilin N α x₀) ∈ Complex.slitPlane)
    (hη_re : ∀ β ∈ B, (stdComplexBilin N β η).re ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      (x₀ + (t : ℂ) • η) ∈ TrigAnalyticDomain (stdComplexBilin N) A := by
  classical
  let x_t : ℝ → Fin N → ℂ := fun t ↦ x₀ + (t : ℂ) • η
  have hAB_ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ α ∈ A \ B,
      1 - Complex.exp (-2 * Complex.I * stdComplexBilin N α (x_t t)) ∈ Complex.slitPlane :=
    (Filter.eventually_all_finset (A \ B)).mpr fun α hα ↦ by
      have hc : Continuous (fun t : ℝ ↦
          1 - Complex.exp (-2 * Complex.I * stdComplexBilin N α (x_t t))) := by
        have hL : Continuous (stdComplexBilin N α) :=
          LinearMap.continuous_of_finiteDimensional _
        have hp : Continuous x_t := by dsimp [x_t]; fun_prop
        fun_prop
      exact (Complex.isOpen_slitPlane.preimage hc).mem_nhds (by simpa [x_t] using hx₀_slit α hα)
  have hB_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ β ∈ B,
      1 - Complex.exp (-2 * Complex.I * stdComplexBilin N β (x_t t)) ∈ Complex.slitPlane :=
    (Filter.eventually_all_finset B).mpr fun β hβ ↦ by
      have hpos : 0 < Real.pi / (2 * |(stdComplexBilin N β η).re|) :=
        div_pos Real.pi_pos (mul_pos two_pos (abs_pos.mpr (hη_re β hβ)))
      filter_upwards [Ioo_mem_nhdsGT hpos] with t ⟨ht0, httop⟩
      rw [Complex.mem_slitPlane_iff]
      right
      have harg : -2 * Complex.I * stdComplexBilin N β (x_t t) =
          -2 * Complex.I * (t : ℂ) * stdComplexBilin N β η := by
        simp only [x_t, map_add, map_smul, mem_orthogonalSubspace.mp hx₀_B β hβ, zero_add,
          smul_eq_mul]; ring
      rw [harg]
      intro him0
      have hexp_im :
          (Complex.exp (-2 * Complex.I * (t : ℂ) * stdComplexBilin N β η)).im = 0 := by
        have h1 : (1 - Complex.exp (-2 * Complex.I * (t : ℂ) * stdComplexBilin N β η)).im =
            -(Complex.exp (-2 * Complex.I * (t : ℂ) * stdComplexBilin N β η)).im := by simp
        linarith
      rw [Complex.exp_im, mul_eq_zero] at hexp_im
      rcases Real.sin_eq_zero_iff.mp (hexp_im.resolve_left (Real.exp_ne_zero _)) with ⟨k, hk⟩
      have him_val : (-2 * Complex.I * (t : ℂ) * stdComplexBilin N β η).im =
          -(2 * t * (stdComplexBilin N β η).re) := by
        have h2 : -2 * Complex.I * (t : ℂ) * stdComplexBilin N β η =
            -((2 * t : ℝ) : ℂ) * (Complex.I * stdComplexBilin N β η) := by push_cast; ring
        rw [h2]; simp
      rw [him_val] at hk
      have habs_lt : |-(2 * t * (stdComplexBilin N β η).re)| < Real.pi := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos ht0]
        have hmul := (lt_div_iff₀ (mul_pos two_pos (abs_pos.mpr (hη_re β hβ)))).mp httop
        linarith
      by_cases hk0 : k = 0
      · rw [hk0, Int.cast_zero, zero_mul] at hk
        exact mul_ne_zero (mul_ne_zero two_ne_zero ht0.ne') (hη_re β hβ) (by linarith)
      · have hge1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
        have habs_ge : Real.pi ≤ |(k : ℝ) * Real.pi| := by
          rw [abs_mul, abs_of_pos Real.pi_pos]
          exact le_mul_of_one_le_left Real.pi_pos.le hge1
        rw [hk] at habs_ge
        linarith
  filter_upwards [nhdsWithin_le_nhds hAB_ev, hB_ev] with t h1 h2
  refine mem_trigAnalyticDomain.mpr fun α hα ↦ ?_
  by_cases hαB : α ∈ B
  · exact h2 α hαB
  · exact h1 α (Finset.mem_sdiff.mpr ⟨hα, hαB⟩)

private lemma tendsto_tangentMul_real_ray_sdiff {N : ℕ} {A B : Finset (Fin N → ℂ)}
    (hBA : B ⊆ A) (c : (Fin N → ℂ) → ℂ) {x₀ η : Fin N → ℂ}
    (hx₀_reg : ∀ α ∈ A \ B, Complex.sin (stdComplexBilin N α x₀) ≠ 0)
    (hev_dom : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (x₀ + (t : ℂ) • η) ∈ TrigAnalyticDomain (stdComplexBilin N) A)
    (Y : ℝ → Fin N → ℂ) (Y₀ z_f : Fin N → ℂ)
    (hzf : z_f ∈ orthogonalSubspace B)
    (hY : Tendsto Y (𝓝[>] 0) (𝓝 Y₀)) :
    Tendsto
      (fun t : ℝ ↦ tangentMul (coordTrigPrepotential A c) (x₀ + (t : ℂ) • η) (Y t) z_f)
      (𝓝[>] 0) (𝓝 (restrictedAmbientMul A B c x₀ Y₀ z_f)) := by
  classical
  let x_t : ℝ → Fin N → ℂ := fun t ↦ x₀ + (t : ℂ) • η
  have hcot_t : ∀ α ∈ A \ B,
      Tendsto (fun t : ℝ ↦ Complex.cot (stdComplexBilin N α (x_t t)))
        (𝓝[>] 0) (𝓝 (Complex.cot (stdComplexBilin N α x₀))) := fun α hα ↦ by
    have hL : Continuous (stdComplexBilin N α) := LinearMap.continuous_of_finiteDimensional _
    have hp : Continuous x_t := by dsimp [x_t]; fun_prop
    have hc : ContinuousAt (fun t : ℝ ↦ Complex.cot (stdComplexBilin N α (x_t t))) 0 := by
      have hfn : (fun t : ℝ ↦ Complex.cot (stdComplexBilin N α (x_t t))) =
          fun t ↦ Complex.cos (stdComplexBilin N α (x_t t)) /
            Complex.sin (stdComplexBilin N α (x_t t)) :=
        funext fun _ ↦ Complex.cot_eq_cos_div_sin _
      rw [hfn]
      exact (Complex.continuous_cos.comp (hL.comp hp)).continuousAt.div
        (Complex.continuous_sin.comp (hL.comp hp)).continuousAt
        (by simpa [x_t] using hx₀_reg α hα)
    have hx0_eq : Complex.cot (stdComplexBilin N α (x_t 0)) =
        Complex.cot (stdComplexBilin N α x₀) := by simp [x_t]
    exact tendsto_nhdsWithin_of_tendsto_nhds (hx0_eq ▸ hc.tendsto)
  have hsum : Tendsto
      (fun t : ℝ ↦ ∑ α ∈ A \ B,
        (c α * stdComplexBilin N α (Y t) * stdComplexBilin N α z_f *
          Complex.cot (stdComplexBilin N α (x_t t))) • α)
      (𝓝[>] 0)
      (𝓝 (∑ α ∈ A \ B,
        (c α * stdComplexBilin N α Y₀ * stdComplexBilin N α z_f *
          Complex.cot (stdComplexBilin N α x₀)) • α)) :=
    tendsto_sum_finset (A \ B) fun α hα ↦ by
      have hL : Continuous (stdComplexBilin N α) := LinearMap.continuous_of_finiteDimensional _
      have hLY : Tendsto (fun t : ℝ ↦ stdComplexBilin N α (Y t)) (𝓝[>] 0)
          (𝓝 (stdComplexBilin N α Y₀)) := (hL.tendsto Y₀).comp hY
      exact ((((tendsto_const_nhds.mul hLY).mul tendsto_const_nhds).mul
        (hcot_t α hα)).smul_const α)
  have hrhs : (∑ α ∈ A \ B,
      (c α * stdComplexBilin N α Y₀ * stdComplexBilin N α z_f *
        Complex.cot (stdComplexBilin N α x₀)) • α) =
      restrictedAmbientMul A B c x₀ Y₀ z_f := by
    rw [restrictedAmbientMul_apply]
  rw [hrhs] at hsum
  refine hsum.congr' ?_
  filter_upwards [hev_dom] with t ht
  exact (tangentMul_eq_sum_sdiff_of_mem_orthogonalSubspace_right hBA c ht (Y t) hzf).symm

/-- **Theorem 5.1** (`\label{restricted system and commutativity equations}`,
`main.tex:1126-1151`): if `coordTrigPrepotential A c` satisfies the commutativity equations,
$0 \notin \mathcal{A}$, $\mathcal{B} \subseteq \mathcal{A}$ is a subsystem with spanning subset
$S \subseteq \mathcal{B}$ satisfying $C_\delta^{\alpha_0} \neq 0$, and $f_1, \dots, f_n$ is an
orthonormal basis of $W_{\mathcal{B}}$, then the restricted trigonometric prepotential on
$\mathbb{C}^n$ satisfies the commutativity equations on its analytic domain. -/
theorem satisfiesCommutativityOn_restrictedConfig {n N : ℕ}
    {A B S : Finset (Fin N → ℂ)} {f : Fin n → (Fin N → ℂ)} {c : (Fin N → ℂ) → ℂ}
    (h0 : ∀ α ∈ A, α ≠ 0)
    (hsub : IsSubsystem A B) (hS_sub : S ⊆ B)
    (hS_span : Submodule.span ℂ (S : Set (Fin N → ℂ)) =
      Submodule.span ℂ (B : Set (Fin N → ℂ)))
    (hw : HasNonzeroCollinearWeightsOn A S c)
    (hf_orth : IsOrthonormalFrame f)
    (hf_span : Submodule.span ℂ (Set.range f) = orthogonalSubspace B)
    (hcomm : SatisfiesCommutativityOn (coordTrigPrepotential A c)
      (TrigAnalyticDomain (stdComplexBilin N) A)) :
    SatisfiesCommutativityOn
      (coordTrigPrepotential (restrictedConfig A B f) (restrictedMultiplicity A B f c))
      (TrigAnalyticDomain (stdComplexBilin n) (restrictedConfig A B f)) := by
  classical
  rcases (isSubsystem_iff A B).mp hsub with ⟨_, hBW_sub⟩
  have hBA : B ⊆ A := fun α hα ↦ ((hBW_sub α).mp hα).1
  have hf_in_B : ∀ p : Fin n, f p ∈ orthogonalSubspace B := fun p ↦ by
    rw [← hf_span]; exact Submodule.subset_span ⟨p, rfl⟩
  refine (satisfiesCommutativityOn_iff _ _).mpr fun ξ hξ ↦ ?_
  let F_til := coordTrigPrepotential (restrictedConfig A B f) (restrictedMultiplicity A B f c)
  have hC3 : ContDiffAt ℂ 3 F_til ξ := contDiffAt_coordTrigPrepotential _ _ hξ
  refine (tangentMul_assoc_iff_commutativity hC3).mp fun ξ₁ ξ₂ ξ₃ ↦ ?_
  let x₀ := embedCoord f ξ
  have hx₀_B : x₀ ∈ orthogonalSubspace B := embedCoord_mem_orthogonalSubspace hf_in_B ξ
  have hx₀_slit : ∀ α ∈ A \ B,
      1 - Complex.exp (-2 * Complex.I * stdComplexBilin N α x₀) ∈ Complex.slitPlane :=
    (mem_trigAnalyticDomain_restrictedConfig_iff A B f ξ).mp hξ
  have hx₀_reg : ∀ α ∈ A \ B, Complex.sin (stdComplexBilin N α x₀) ≠ 0 := fun α hα ↦ by
    have hm : x₀ ∈ TrigAnalyticDomain (stdComplexBilin N) (A \ B) :=
      mem_trigAnalyticDomain.mpr hx₀_slit
    exact mem_trigRegDomain.mp (trigAnalyticDomain_subset_trigRegDomain _ _ hm) α hα
  obtain ⟨η, hη_re⟩ := exists_forall_re_stdComplexBilin_ne_zero
    (A := B) (fun β hβ ↦ h0 β (hBA hβ))
  have hev_dom := eventually_ray_mem_trigAnalyticDomain_of_orthogonal hx₀_B hx₀_slit hη_re
  let u := embedCoord f ξ₁
  let v := embedCoord f ξ₂
  let w := embedCoord f ξ₃
  have huB : u ∈ orthogonalSubspace B := embedCoord_mem_orthogonalSubspace hf_in_B ξ₁
  have hvB : v ∈ orthogonalSubspace B := embedCoord_mem_orthogonalSubspace hf_in_B ξ₂
  have hwB : w ∈ orthogonalSubspace B := embedCoord_mem_orthogonalSubspace hf_in_B ξ₃
  let F := coordTrigPrepotential A c
  have huv_lim := tendsto_tangentMul_real_ray_sdiff hBA c hx₀_reg hev_dom
    (fun _ ↦ u) u v hvB tendsto_const_nhds
  have hvw_lim := tendsto_tangentMul_real_ray_sdiff hBA c hx₀_reg hev_dom
    (fun _ ↦ v) v w hwB tendsto_const_nhds
  have hlhs_lim := tendsto_tangentMul_real_ray_sdiff hBA c hx₀_reg hev_dom
    _ _ w hwB huv_lim
  have hrhs_lim : Tendsto
      (fun t : ℝ ↦ tangentMul F (x₀ + (t : ℂ) • η) u
        (tangentMul F (x₀ + (t : ℂ) • η) v w))
      (𝓝[>] 0) (𝓝 (restrictedAmbientMul A B c x₀ u (restrictedAmbientMul A B c x₀ v w))) := by
    have hcomm_lim := tendsto_tangentMul_real_ray_sdiff hBA c hx₀_reg hev_dom
      _ _ u huB hvw_lim
    have heq_lim : restrictedAmbientMul A B c x₀ (restrictedAmbientMul A B c x₀ v w) u =
        restrictedAmbientMul A B c x₀ u (restrictedAmbientMul A B c x₀ v w) := by
      simp only [restrictedAmbientMul_apply]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      congr 1; ring
    rw [heq_lim] at hcomm_lim
    refine hcomm_lim.congr' ?_
    filter_upwards [hev_dom] with t ht
    exact tangentMul_comm (contDiffAt_coordTrigPrepotential A c ht) _ u
  have hev_assoc :
      (fun t : ℝ ↦ tangentMul F (x₀ + (t : ℂ) • η)
        (tangentMul F (x₀ + (t : ℂ) • η) u v) w) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ tangentMul F (x₀ + (t : ℂ) • η) u
        (tangentMul F (x₀ + (t : ℂ) • η) v w) := by
    filter_upwards [hev_dom] with t ht
    have hcomm_at := (satisfiesCommutativityOn_iff _ _).mp hcomm (x₀ + (t : ℂ) • η) ht
    exact (tangentMul_assoc_iff_commutativity
      (contDiffAt_coordTrigPrepotential A c ht)).mpr hcomm_at u v w
  have hamb_assoc :
      restrictedAmbientMul A B c x₀ (restrictedAmbientMul A B c x₀ u v) w =
        restrictedAmbientMul A B c x₀ u (restrictedAmbientMul A B c x₀ v w) :=
    tendsto_nhds_unique hlhs_lim (hrhs_lim.congr' hev_assoc.symm)
  -- Reconstruct `restrictedAmbientMul` via `embedCoord` using Lemma 5.3:
  have huv_in_B : restrictedAmbientMul A B c x₀ u v ∈ orthogonalSubspace B :=
    restrictedAmbientMul_mem_orthogonalSubspace h0 hsub hS_sub hS_span hw hcomm
      hx₀_B hx₀_reg huB hvB
  have hvw_in_B : restrictedAmbientMul A B c x₀ v w ∈ orthogonalSubspace B :=
    restrictedAmbientMul_mem_orthogonalSubspace h0 hsub hS_sub hS_span hw hcomm
      hx₀_B hx₀_reg hvB hwB
  have huv_eq : restrictedAmbientMul A B c x₀ u v =
      embedCoord f (tangentMul F_til ξ ξ₁ ξ₂) := by
    rw [← projCoord_restrictedAmbientMul_eq_tangentMul A B f c hξ ξ₁ ξ₂]
    exact (embedCoord_projCoord_of_mem_span hf_orth (hf_span.symm ▸ huv_in_B)).symm
  have hvw_eq : restrictedAmbientMul A B c x₀ v w =
      embedCoord f (tangentMul F_til ξ ξ₂ ξ₃) := by
    rw [← projCoord_restrictedAmbientMul_eq_tangentMul A B f c hξ ξ₂ ξ₃]
    exact (embedCoord_projCoord_of_mem_span hf_orth (hf_span.symm ▸ hvw_in_B)).symm
  have hproj_eq := congrArg (projCoord f) hamb_assoc
  dsimp only [x₀, u, v, w] at huv_eq hvw_eq hproj_eq
  rw [huv_eq, hvw_eq,
    projCoord_restrictedAmbientMul_eq_tangentMul A B f c hξ (tangentMul F_til ξ ξ₁ ξ₂) ξ₃,
    projCoord_restrictedAmbientMul_eq_tangentMul A B f c hξ ξ₁
      (tangentMul F_til ξ ξ₂ ξ₃)] at hproj_eq
  exact hproj_eq

end Lemma53AndTheorem51

end

end Papers.arxiv_2210_03111
