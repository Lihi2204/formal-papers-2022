module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni de Felice, Bob Coecke, "Quantum
   Linear Optics via String Diagrams", arXiv:2204.12985, https://arxiv.org/abs/2204.12985, DOI:
   https://doi.org/10.4204/EPTCS.394.6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2204_12985.FockPermanent

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hilbert-Space $\ell^2$ Embeddings, Unitary Action, and Unbounded Operators (Sections 3–4)

This module connects the algebraic Fock spaces `FreeFock m` and `BosonicFock m` (in
`ModuleCat.{0} ℂ`) to the genuine Mathlib Hilbert spaces $\ell^2([m]^*)$ (`FreeFockL2 m`) and
$\ell^2(\mathbb{N}^m)$ (`BosonicFockL2 m`, matching `main.tex:373-374, 524`), proving:

* Dense inner-product-preserving linear embeddings `freeFockToL2` and `bosonicFockToL2` into
  `lp (fun _ ↦ ℂ) 2`.
* Exact Hilbert adjointness `bosonicFockMap_adjoint` for arbitrary matrices $A$:
  $\langle \mathcal{B}(A) v, w \rangle = \langle v, \mathcal{B}(A^\dagger) w \rangle$.
* Isometry and unique unitary extension
  `bosonicFockUnitaryL2 : BosonicFockL2 m ≃ₗᵢ[ℂ] BosonicFockL2 m` for every unitary $U \in U(m)$.
* Unboundedness witness `not_exists_bounded_bosonicFockMap_scalar`: for $\lvert r \rvert > 1$ (e.g.
  $r = 2$), $\mathcal{B}(r)$ is unbounded on $\ell^2(\mathbb{N})$ and therefore admits no bounded
  linear extension to `BosonicFockL2 1 →L[ℂ] BosonicFockL2 1` (witnessing why the full functors
  $\mathcal{F}, \mathcal{B}$ on $\mathbf{Mat}_\oplus$ and $\mathbf{QPath}$ must target
  $\mathbf{Vect}_\otimes = \mathrm{ModuleCat}\;\mathbb{C}$ rather than bounded operators in
  $\mathbf{Hilb}_\otimes$, clarifying `main.tex:520-530`).

## References

* Giovanni de Felice, Bob Coecke, *Quantum Linear Optics via String Diagrams*, QPL 2022,
  arXiv:2204.12985v1, DOI:10.4204/EPTCS.394.6.
-/

open scoped ComplexConjugate lp Matrix TensorProduct

namespace Papers.arxiv_2204_12985

public section

/-! ### 1. Dense Isometric Embedding of Finitely Supported Functions into $\ell^2(\alpha)$ -/

/-- Genuine complex Hilbert space $\ell^2(\alpha) = \ell^2(\alpha, \mathbb{C})$. -/
abbrev L2Hilbert (α : Type*) : Type _ := lp (fun _ : α ↦ ℂ) 2

/-- Free Fock Hilbert space $\ell^2([m]^*)$ (`main.tex:373-374`). -/
abbrev FreeFockL2 (m : ℕ) : Type _ := L2Hilbert (List (Fin m))

/-- Bosonic Fock Hilbert space $\ell^2(\mathbb{N}^m)$ (`main.tex:524` for $m = 1$). -/
abbrev BosonicFockL2 (m : ℕ) : Type _ := L2Hilbert (Fin m → ℕ)

/-- Canonical linear embedding `(α →₀ ℂ) →ₗ[ℂ] L2Hilbert α` sending each basis vector `|a⟩` to
`lp.single 2 a 1`. -/
noncomputable def finsuppL2Embed (α : Type*) [DecidableEq α] : (α →₀ ℂ) →ₗ[ℂ] L2Hilbert α :=
  Finsupp.lsum ℂ fun a ↦ LinearMap.toSpanSingleton ℂ (L2Hilbert α) (lp.single 2 a (1 : ℂ))

theorem finsuppL2Embed_single {α : Type*} [DecidableEq α] (a : α) (c : ℂ) :
    finsuppL2Embed α (Finsupp.single a c) = lp.single 2 a c := by
  rw [finsuppL2Embed, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, ← lp.single_smul,
    smul_eq_mul, mul_one]

theorem finsuppL2Embed_apply_eval {α : Type*} [DecidableEq α] (v : α →₀ ℂ) (a : α) :
    (finsuppL2Embed α v) a = v a := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ ih₁ ih₂ =>
    rw [map_add, lp.coeFn_add, Pi.add_apply, Finsupp.add_apply, ih₁, ih₂]
  | single b c =>
    rw [finsuppL2Embed_single, lp.single_apply, Finsupp.single_apply]
    simp [Pi.single_apply, eq_comm]

theorem finsuppL2Embed_inner_single_left {α : Type*} [DecidableEq α]
    (a : α) (c : ℂ) (w : α →₀ ℂ) :
    @inner ℂ (L2Hilbert α) _ (finsuppL2Embed α (Finsupp.single a c)) (finsuppL2Embed α w) =
      star c * w a := by
  rw [finsuppL2Embed_single, lp.inner_single_left, finsuppL2Embed_apply_eval]
  simp [inner, mul_comm]

theorem finsuppL2Embed_inner {α : Type*} [DecidableEq α] (v w : α →₀ ℂ) :
    @inner ℂ (L2Hilbert α) _ (finsuppL2Embed α v) (finsuppL2Embed α w) =
      v.sum fun a c ↦ star c * w a := by
  induction v using Finsupp.induction_linear with
  | zero => simp [inner_zero_left]
  | add v₁ v₂ ih₁ ih₂ =>
    rw [map_add, inner_add_left, ih₁, ih₂]
    refine (Finsupp.sum_add_index' (fun _ ↦ by simp) (fun a c₁ c₂ ↦ by
      simp only [star_add, add_mul])).symm
  | single a c =>
    rw [finsuppL2Embed_inner_single_left, Finsupp.sum_single_index (by simp)]

theorem finsuppL2Embed_norm_sq {α : Type*} [DecidableEq α] (v : α →₀ ℂ) :
    ‖finsuppL2Embed α v‖ ^ 2 = ∑ a ∈ v.support, ‖v a‖ ^ 2 := by
  have hre : ‖finsuppL2Embed α v‖ ^ 2 =
      RCLike.re (@inner ℂ (L2Hilbert α) _ (finsuppL2Embed α v) (finsuppL2Embed α v)) :=
    norm_sq_eq_re_inner (finsuppL2Embed α v)
  rw [hre, finsuppL2Embed_inner]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hmul : star (v a) * v a = ((‖v a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hmul, RCLike.re_to_complex, Complex.ofReal_re]

theorem finsuppL2Embed_denseRange (α : Type*) [DecidableEq α] :
    DenseRange (finsuppL2Embed α) := by
  rw [DenseRange, Dense]
  intro f
  rw [mem_closure_iff_nhds]
  intro U hU
  have hsum : HasSum (fun i : α ↦ lp.single 2 i (f i)) f :=
    lp.hasSum_single (by norm_num) f
  rcases (hsum.eventually (Filter.mem_of_superset hU fun _ hx ↦ hx)).exists with ⟨s, hs⟩
  refine ⟨∑ i ∈ s, lp.single 2 i (f i), hs, ?_⟩
  refine ⟨∑ i ∈ s, Finsupp.single i (f i), ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ finsuppL2Embed_single i (f i)

/-! ### 2. `FreeFock` and `BosonicFock` Hilbert-Space Embeddings & Unitary Action -/

/-- Canonical dense isometric embedding of the algebraic free Fock space `FreeFock m` into
$\ell^2([m]^*)$. -/
noncomputable abbrev freeFockToL2 (m : ℕ) : FreeFock m →ₗ[ℂ] FreeFockL2 m :=
  finsuppL2Embed (List (Fin m))

/-- Canonical dense isometric embedding of the algebraic bosonic Fock space `BosonicFock m` into
$\ell^2(\mathbb{N}^m)$. -/
noncomputable abbrev bosonicFockToL2 (m : ℕ) : BosonicFock m →ₗ[ℂ] BosonicFockL2 m :=
  finsuppL2Embed (Fin m → ℕ)

private lemma permanent_conjTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Mᴴ.permanent = starRingEnd ℂ M.permanent := by
  unfold Matrix.permanent
  rw [map_sum]
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_prod, ← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [Matrix.conjTranspose_apply]

theorem bosonicAmplitude_conjTranspose {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (I : Occupation m n) (J : Occupation k n) :
    bosonicAmplitude Aᴴ J I = starRingEnd ℂ (bosonicAmplitude A I J) := by
  rw [bosonicFock_amplitude_eq_permanent, bosonicFock_amplitude_eq_permanent]
  have hsub : submatrixOcc Aᴴ J I = (submatrixOcc A I J)ᴴ := by
    ext i j; rfl
  rw [hsub, permanent_conjTranspose, map_div₀, Complex.conj_ofReal, mul_comm (occFactorial J.1 : ℝ)]

private lemma bosonicAmplitude_occ_cast {m k n₁ n₂ : ℕ} (h : n₁ = n₂)
    (A : Matrix (Fin m) (Fin k) ℂ) (I₁ : Occupation m n₁) (J₁ : Occupation k n₁)
    (I₂ : Occupation m n₂) (J₂ : Occupation k n₂)
    (hI : I₁.1 = I₂.1) (hJ : J₁.1 = J₂.1) :
    bosonicAmplitude A I₁ J₁ = bosonicAmplitude A I₂ J₂ := by
  subst h
  have : I₁ = I₂ := Subtype.ext hI
  have : J₁ = J₂ := Subtype.ext hJ
  subst_vars
  rfl

/-- **Hilbert adjoint identity for $\mathcal{B}(A)$**: for any matrix $A : m \times k$ and
algebraic Fock states $v \in \mathcal{B}(\mathbb{C}^m)$, $w \in \mathcal{B}(\mathbb{C}^k)$,
$\langle \mathcal{B}(A) v, w \rangle = \langle v, \mathcal{B}(A^\dagger) w \rangle$. -/
theorem bosonicFockMap_adjoint {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (v : BosonicFock m) (w : BosonicFock k) :
    @inner ℂ (BosonicFockL2 k) _
        (bosonicFockToL2 k (bosonicFockMap A v)) (bosonicFockToL2 k w) =
      @inner ℂ (BosonicFockL2 m) _
        (bosonicFockToL2 m v) (bosonicFockToL2 m (bosonicFockMap Aᴴ w)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [inner_zero_left]
  | add v₁ v₂ ih₁ ih₂ =>
    rw [map_add, map_add, inner_add_left, ih₁, ih₂, map_add, inner_add_left]
  | single s c =>
    induction w using Finsupp.induction_linear with
    | zero => simp [inner_zero_right]
    | add w₁ w₂ ih₁ ih₂ =>
      rw [map_add, inner_add_right, ih₁, ih₂, map_add, map_add, inner_add_right]
    | single t d =>
      have hc : Finsupp.single s c = c • Finsupp.single s (1 : ℂ) := by simp
      have hd : Finsupp.single t d = d • Finsupp.single t (1 : ℂ) := by simp
      rw [hc, hd, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
      congr 2
      rw [bosonicFockMap_single, bosonicFockMap_single, map_sum, map_sum,
        sum_inner, inner_sum]
      by_cases hsum : ∑ j : Fin k, t j = ∑ i : Fin m, s i
      · have hleft : ∑ J : Occupation k (∑ i : Fin m, s i),
            @inner ℂ (BosonicFockL2 k) _
              (bosonicFockToL2 k (bosonicAmplitude A ⟨s, rfl⟩ J • Finsupp.single J.1 1))
              (bosonicFockToL2 k (Finsupp.single t 1)) =
            starRingEnd ℂ (bosonicAmplitude A ⟨s, rfl⟩ ⟨t, hsum⟩) := by
          rw [Finset.sum_eq_single ⟨t, hsum⟩]
          · rw [map_smul, inner_smul_left, finsuppL2Embed_inner_single_left]
            simp
          · intro J _ hne
            rw [map_smul, inner_smul_left, finsuppL2Embed_inner_single_left]
            have hne' : J.1 ≠ t := fun h ↦ hne (Subtype.ext h)
            simp [hne']
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have hright : ∑ I : Occupation m (∑ j : Fin k, t j),
            @inner ℂ (BosonicFockL2 m) _
              (bosonicFockToL2 m (Finsupp.single s 1))
              (bosonicFockToL2 m (bosonicAmplitude Aᴴ ⟨t, rfl⟩ I • Finsupp.single I.1 1)) =
            bosonicAmplitude Aᴴ ⟨t, rfl⟩ ⟨s, hsum.symm⟩ := by
          rw [Finset.sum_eq_single ⟨s, hsum.symm⟩]
          · rw [map_smul, inner_smul_right, finsuppL2Embed_inner_single_left]
            simp
          · intro I _ hne
            rw [map_smul, inner_smul_right, finsuppL2Embed_inner_single_left]
            have hne' : s ≠ I.1 := fun h ↦ hne (Subtype.ext h.symm)
            simp [hne']
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hleft, hright, bosonicAmplitude_conjTranspose]
        congr 1
        exact bosonicAmplitude_occ_cast hsum.symm A ⟨s, rfl⟩ ⟨t, hsum⟩ ⟨s, hsum.symm⟩ ⟨t, rfl⟩
          rfl rfl
      · have hleft : ∑ J : Occupation k (∑ i : Fin m, s i),
            @inner ℂ (BosonicFockL2 k) _
              (bosonicFockToL2 k (bosonicAmplitude A ⟨s, rfl⟩ J • Finsupp.single J.1 1))
              (bosonicFockToL2 k (Finsupp.single t 1)) = 0 := by
          refine Finset.sum_eq_zero fun J _ ↦ ?_
          rw [map_smul, inner_smul_left, finsuppL2Embed_inner_single_left]
          have hne : J.1 ≠ t := fun h ↦ hsum (by rw [← h, J.2])
          simp [hne]
        have hright : ∑ I : Occupation m (∑ j : Fin k, t j),
            @inner ℂ (BosonicFockL2 m) _
              (bosonicFockToL2 m (Finsupp.single s 1))
              (bosonicFockToL2 m (bosonicAmplitude Aᴴ ⟨t, rfl⟩ I • Finsupp.single I.1 1)) = 0 := by
          refine Finset.sum_eq_zero fun I _ ↦ ?_
          rw [map_smul, inner_smul_right, finsuppL2Embed_inner_single_left]
          have hne : s ≠ I.1 := fun h ↦ hsum (by rw [h, I.2])
          simp [hne]
        rw [hleft, hright]

/-- For every unitary $U \in U(m)$, `bosonicFockMap U` preserves the $\ell^2$ inner product on
`BosonicFock m`. -/
theorem bosonicFockMap_inner_of_unitary {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (v w : BosonicFock m) :
    @inner ℂ (BosonicFockL2 m) _
        (bosonicFockToL2 m (bosonicFockMap U v)) (bosonicFockToL2 m (bosonicFockMap U w)) =
      @inner ℂ (BosonicFockL2 m) _ (bosonicFockToL2 m v) (bosonicFockToL2 m w) := by
  rw [bosonicFockMap_adjoint]
  have hcomp : bosonicFockMap Uᴴ (bosonicFockMap U w) = w := by
    have hmul : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    change (bosonicFockMap Uᴴ ∘ₗ bosonicFockMap U) w = w
    rw [← bosonicFockMap_mul, show Uᴴ = star U from rfl, hmul, bosonicFockMap_one,
      LinearMap.id_apply]
  rw [hcomp]

/-- For every unitary $U \in U(m)$, `bosonicFockMap U` preserves the $\ell^2$ norm on
`BosonicFock m` (generalizing `sum_norm_sq_bosonicAmplitude_eq_one` to arbitrary states). -/
theorem bosonicFockMap_norm_of_unitary {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (v : BosonicFock m) :
    ‖bosonicFockToL2 m (bosonicFockMap U v)‖ = ‖bosonicFockToL2 m v‖ := by
  have hsq : ‖bosonicFockToL2 m (bosonicFockMap U v)‖ ^ 2 = ‖bosonicFockToL2 m v‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), bosonicFockMap_inner_of_unitary hU,
      ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  nlinarith [norm_nonneg (bosonicFockToL2 m (bosonicFockMap U v)),
    norm_nonneg (bosonicFockToL2 m v)]

/-- Algebraic linear equivalence `BosonicFock m ≃ₗ[ℂ] BosonicFock m` induced by a unitary
$U \in U(m)$. -/
noncomputable def bosonicFockLinearEquiv {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) : BosonicFock m ≃ₗ[ℂ] BosonicFock m where
  toLinearMap := bosonicFockMap U
  invFun := bosonicFockMap Uᴴ
  left_inv v := by
    change (bosonicFockMap Uᴴ ∘ₗ bosonicFockMap U) v = v
    rw [← bosonicFockMap_mul, show Uᴴ = star U from rfl, Matrix.mem_unitaryGroup_iff.mp hU,
      bosonicFockMap_one, LinearMap.id_apply]
  right_inv v := by
    change (bosonicFockMap U ∘ₗ bosonicFockMap Uᴴ) v = v
    rw [← bosonicFockMap_mul, show Uᴴ = star U from rfl, Matrix.mem_unitaryGroup_iff'.mp hU,
      bosonicFockMap_one, LinearMap.id_apply]

/-- **Unitary Hilbert-space extension**: every unitary $U \in U(m)$ (in particular $\mathcal{U}(c)$
for every $c \in \mathbf{LO}$) extends uniquely to a unitary operator
`BosonicFockL2 m ≃ₗᵢ[ℂ] BosonicFockL2 m` on the genuine Hilbert space $\ell^2(\mathbb{N}^m)$. -/
noncomputable def bosonicFockUnitaryL2 {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    BosonicFockL2 m ≃ₗᵢ[ℂ] BosonicFockL2 m :=
  (bosonicFockLinearEquiv hU).extendOfIsometry
    (bosonicFockToL2 m) (bosonicFockToL2 m)
    (finsuppL2Embed_denseRange _) (finsuppL2Embed_denseRange _)
    (bosonicFockMap_norm_of_unitary hU)

theorem bosonicFockUnitaryL2_apply_embed {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (v : BosonicFock m) :
    bosonicFockUnitaryL2 hU (bosonicFockToL2 m v) = bosonicFockToL2 m (bosonicFockMap U v) :=
  LinearEquiv.extendOfIsometry_eq (bosonicFockLinearEquiv hU)
    (bosonicFockToL2 m) (bosonicFockToL2 m)
    (finsuppL2Embed_denseRange _) (finsuppL2Embed_denseRange _)
    (bosonicFockMap_norm_of_unitary hU) v

/-! ### 3. Unboundedness Obstruction for Non-Contractive `MatPlus` Morphisms on $\ell^2(\mathbb{N})$
-/

private lemma permanent_const_matrix_l2 (n : ℕ) (r : ℂ) :
    (Matrix.of (fun (_ _ : Fin n) ↦ r)).permanent = (n.factorial : ℂ) * r ^ n := by
  unfold Matrix.permanent
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ∏ i : Fin n, (Matrix.of (fun (_ _ : Fin n) ↦ r)) (σ i) i = r ^ n := fun _ ↦ by
    simp [Finset.prod_const]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- **Unboundedness of $\mathcal{B}(r)$ on $\ell^2(\mathbb{N})$ (`main.tex:530`)**: whenever
$\lVert r \rVert > 1$, the single-mode scalar endomorphism
`bosonicFockMap (Matrix.of (fun _ _ ↦ r))`
sends the unit basis vectors $\ket{n}$ to vectors of $\ell^2$-norm $\lVert r \rVert^n \to \infty$,
so no bounded linear operator $T : \ell^2(\mathbb{N}) \to_b \ell^2(\mathbb{N})$ agrees with
$\mathcal{B}(r)$ on all number states $\ket{n}$. -/
theorem not_exists_bounded_bosonicFockMap_scalar {r : ℂ} (hr : 1 < ‖r‖) :
    ¬ ∃ T : BosonicFockL2 1 →L[ℂ] BosonicFockL2 1,
      ∀ n : ℕ, T (lp.single 2 (fun _ : Fin 1 ↦ n) 1) =
        bosonicFockToL2 1
          (bosonicFockMap (Matrix.of (fun (_ _ : Fin 1) ↦ r))
            (Finsupp.single (fun _ : Fin 1 ↦ n) 1)) := by
  rintro ⟨T, hT⟩
  have hle : ∀ n : ℕ, ‖r‖ ^ n ≤ ‖T‖ := by
    intro n
    have hcalc : bosonicFockToL2 1
        (bosonicFockMap (Matrix.of (fun (_ _ : Fin 1) ↦ r))
          (Finsupp.single (fun _ : Fin 1 ↦ n) 1)) =
        lp.single 2 (fun _ : Fin 1 ↦ n) (r ^ n) := by
      have hsingle : bosonicFockMap (Matrix.of (fun (_ _ : Fin 1) ↦ r))
            (Finsupp.single (fun _ : Fin 1 ↦ n) 1) =
          Finsupp.single (fun _ : Fin 1 ↦ n) (r ^ n) := by
        rw [bosonicFockMap_single]
        have heq : bosonicAmplitude (Matrix.of (fun (_ _ : Fin 1) ↦ r))
            ⟨fun _ ↦ n, rfl⟩ ⟨fun _ ↦ n, rfl⟩ = r ^ n := by
          rw [bosonicFock_amplitude_eq_permanent]
          have hsub : submatrixOcc (Matrix.of (fun (_ _ : Fin 1) ↦ r))
                ⟨fun _ ↦ n, rfl⟩ ⟨fun _ ↦ n, rfl⟩ =
              Matrix.of (fun (_ _ : Fin (∑ _ : Fin 1, n)) ↦ r) := by
            ext i j; rfl
          rw [hsub, permanent_const_matrix_l2]
          have hfac : occFactorial (fun _ : Fin 1 ↦ n) = n.factorial := by
            rw [occFactorial_eq, Fin.prod_univ_one]
          have hsum : (∑ _ : Fin 1, n) = n := by simp
          rw [hfac, hsum]
          have hsq : (Real.sqrt ((n.factorial : ℝ) * (n.factorial : ℝ)) : ℂ) =
              (n.factorial : ℂ) := by
            rw [Real.sqrt_mul_self (Nat.cast_nonneg _), Complex.ofReal_natCast]
          have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          rw [hsq, mul_div_cancel_left₀ _ hne]
        rw [Finset.sum_eq_single ⟨fun _ ↦ n, rfl⟩]
        · rw [heq, Finsupp.smul_single, smul_eq_mul, mul_one]
        · intro J _ hne
          exfalso; apply hne; ext i; fin_cases i
          simpa using J.2
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hsingle, finsuppL2Embed_single]
    have hnorm := T.le_opNorm (lp.single 2 (fun _ : Fin 1 ↦ n) 1)
    rw [hT n, hcalc, lp.norm_single (by norm_num), lp.norm_single (by norm_num),
      norm_one, mul_one, norm_pow] at hnorm
    exact hnorm
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖T‖ hr
  exact not_le.mpr hn (hle n)

/-- Concrete witness of `not_exists_bounded_bosonicFockMap_scalar` at $r = 2$. -/
theorem not_exists_bounded_bosonicFockMap_two :
    ¬ ∃ T : BosonicFockL2 1 →L[ℂ] BosonicFockL2 1,
      ∀ n : ℕ, T (lp.single 2 (fun _ : Fin 1 ↦ n) 1) =
        bosonicFockToL2 1
          (bosonicFockMap (Matrix.of (fun (_ _ : Fin 1) ↦ (2 : ℂ)))
            (Finsupp.single (fun _ : Fin 1 ↦ n) 1)) :=
  not_exists_bounded_bosonicFockMap_scalar (r := 2) (by norm_num)

end

end Papers.arxiv_2204_12985
