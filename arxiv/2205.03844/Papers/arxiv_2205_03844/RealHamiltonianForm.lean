module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir S. Gerdjikov, Georgi G. Grahovski,
   Alexander A. Stefanov, "Real Hamiltonian forms of affine Toda field theories: spectral
   aspects", arXiv:2205.03844 (v1), https://arxiv.org/abs/2205.03844, DOI:
   https://doi.org/10.1134/S0040577922080037. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03844.AffineToda
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real Hamiltonian Forms of Affine Toda Field Theories

This module formalizes Section 3.1 (`\label{ssec:rHF}`) and Section 6 (dual real Hamiltonian forms)
of Gerdjikov, Grahovski, and Stefanov (`arXiv:2205.03844v1`):

1. **Complexified ATFT (`complexTodaHamiltonianDensity`, `complexTodaSymplecticForm`)**: the
   doubled Hamiltonian system with complexified coordinates `q^ℂ = q⁰ + i q¹` and momenta
   `p^ℂ = p⁰ + i p¹`, packaged with a canonical split-signature `TauCeti.SymplecticForm`.
2. **Orthogonal reflections and finite vs. extended dihedral Coxeter operators
   (`reflection_orthogonal_singleton_apply`, `BipartiteRootPartition`, `whiteSimpleReflectionOp`,
   `blackSimpleReflectionOp`, `dihedralCoxeterOp`)**: hyperplane reflections
   `Submodule.reflection (ℝ ∙ α)ᗮ`, involutive products `S_b, S_w` on the extended root system
   (for RHF phase-space splitting) and on simple roots (for the finite Weyl Coxeter element
   `C = S_w^{\mathrm{fin}} ∘ S_b^{\mathrm{fin}}`), together with `blackSimpleReflectionOp =
   blackReflectionOp` when `α₀ ∈ W_g`.
3. **Orthogonal phase-space splitting, anti-involution, and RHF reduction (`rhfPlusSubspace`,
   `rhfMinusSubspace`, `rhfAntiInvolution`, `rhfHamiltonianDensity`, `rhfSymplecticForm`,
   `complexTodaHamiltonianDensity_eq_rhfHamiltonianDensity`)**: fixed-point characterization
   `V_+ ⊕ i V_-` of `\tilde{𝒞} = S_b ∘ *`, skew-symmetry/non-degeneracy/`S_b`-invariance of
   `ω_g^ℝ` as a `TauCeti.SymplecticForm`, and reduction of the CATFT Hamiltonian density to
   `ℋ_g^ℝ`.
4. **Dual Real Hamiltonian Form (`BipartiteRootPartition.dual`)**: exchanging white and black
   roots yields the dual RHF, inequivalent whenever `|W_g| ≠ |B_g|`.

## Source correspondence

In `main.tex` (`\label{ssec:rHF}` and Section 6):

* `\label{eq:qp-c}`, `\label{eq:H_0}`, `\label{eq:ome_0}`: `complexTodaHamiltonianDensity`,
  `complexTodaHamiltonianDensity_eq_re`, `complexTodaSymplecticForm`,
  `complexTodaSymplecticForm_skew`, `complexTodaSymplecticForm_nondegenerate`.
* `\label{eq:Cc}`, `\label{eq:M-c}`, `\label{eq:alj}`, `\label{eq:palj}`:
  `reflection_orthogonal_singleton_apply`, `BipartiteRootPartition`, `rhfPlusSubspace`,
  `rhfMinusSubspace`, `rhfAntiInvolution`, `rhfAntiInvolution_fixed_iff`,
  `mem_rhfPlusSubspace_iff_orthogonal_black`, `rhf_orthogonal_decomp`.
* `\label{eq:*H-g}`, `\label{eq:*ome-g}`, `\label{eq:a0}`: `rhfHamiltonianDensity`,
  `rhfSymplecticForm`, `rhfSymplecticForm_skew`, `rhfSymplecticForm_nondegenerate`,
  `rhfSymplecticForm_invariant_blackReflection`,
  `complexTodaHamiltonianDensity_eq_rhfHamiltonianDensity`, `sum_extMark_white_black`.
* Section 6 (dual RHF): `BipartiteRootPartition.dual`, `BipartiteRootPartition.whiteCount_dual_ne`.

## Notes

* Eq. `\label{eq:H_0}` omits the Kac--Moody marks `n_k` and constant offset `- 1` present
  in eq. `\label{eq:H-g}` and restored in eq. `\label{eq:*H-g}` (see `Errata.lean`);
  `complexTodaHamiltonianDensity` includes `d.extMark j` and `- 1` so
  `complexTodaHamiltonianDensity_eq_re` and
  `complexTodaHamiltonianDensity_eq_rhfHamiltonianDensity` hold on the nose.
* Eq. `\label{eq:ome_0}` (L307) prints a spurious imaginary factor `i` in `d p⁰ ∧ i d q⁰`
  (see `Errata.lean`); `complexTodaSymplecticForm` drops that factor so it restricts to
  `rhfSymplecticForm` in `\label{eq:*ome-g}`.
* Eq. `\label{eq:alj}` (L328--329) writes `𝒞^# α_j = α_j` on `W_g` for the black-root
  reflection `S_b`, and combining `S_b q⁻ = -q⁻` (`\label{eq:M-c}`) with `(q⁻, α_j) = 0` for
  `α_j ∈ W_g` (`\label{eq:palj}`) forces `q⁻ = 0` on `E₆⁽¹⁾` (see `Errata.lean`); the true
  fixed subspace of `S_b` is `V_+ = B_g⊥` and the Hamiltonian reduction requires only
  `q⁺ ∈ V_+` and `q⁻ ∈ W_g⊥`.
-/

public section

namespace Papers.arxiv_2205_03844

open BigOperators

/-! ### Complexified Affine Toda Field Theory (CATFT) -/

section Complexified

variable {r : ℕ} (d : AdmissibleRootDatum r)

/-- The complexified ATFT Hamiltonian density (`\label{eq:H_0}`, with marks `n_k` and `- 1`):
`ℋ_ATFT^ℂ(q⁰, q¹, p⁰, p¹) = 1/2 (p⁰, p⁰) - 1/2 (p¹, p¹) + ∑ n_k (e^{-(q⁰, α_k)} cos(q¹, α_k) - 1)`.
-/
noncomputable def complexTodaHamiltonianDensity
    (q₀ q₁ p₀ p₁ : EuclideanSpace ℝ (Fin r)) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ p₀ p₀ - (1 / 2 : ℝ) * inner ℝ p₁ p₁ +
    ∑ j : Fin (r + 1), (d.extMark j : ℝ) *
      (Real.exp (-inner ℝ q₀ (d.extRoot j)) * Real.cos (inner ℝ q₁ (d.extRoot j)) - 1)

theorem complexTodaHamiltonianDensity_def
    (q₀ q₁ p₀ p₁ : EuclideanSpace ℝ (Fin r)) :
    complexTodaHamiltonianDensity d q₀ q₁ p₀ p₁ =
      (1 / 2 : ℝ) * inner ℝ p₀ p₀ - (1 / 2 : ℝ) * inner ℝ p₁ p₁ +
        ∑ j : Fin (r + 1), (d.extMark j : ℝ) *
          (Real.exp (-inner ℝ q₀ (d.extRoot j)) * Real.cos (inner ℝ q₁ (d.extRoot j)) - 1) := by
  rfl

/-- Connection to the holomorphic ATFT Hamiltonian density: `complexTodaHamiltonianDensity` is the
real part of the complexified expression obtained by substituting `p^ℂ = p⁰ + i p¹` and
`q^ℂ = q⁰ + i q¹`. -/
theorem complexTodaHamiltonianDensity_eq_re
    (q₀ q₁ p₀ p₁ : EuclideanSpace ℝ (Fin r)) :
    complexTodaHamiltonianDensity d q₀ q₁ p₀ p₁ =
      ((1 / 2 : ℂ) * ((inner ℝ p₀ p₀ : ℂ) - (inner ℝ p₁ p₁ : ℂ) +
          2 * Complex.I * (inner ℝ p₀ p₁ : ℂ)) +
        ∑ j : Fin (r + 1), (d.extMark j : ℂ) *
          (Complex.exp (-(inner ℝ q₀ (d.extRoot j) : ℂ) -
            Complex.I * (inner ℝ q₁ (d.extRoot j) : ℂ)) - 1)).re := by
  simp [complexTodaHamiltonianDensity_def, Complex.exp_re, Real.cos_neg, -Complex.ofReal_pow]
  ring

/-- When the imaginary fields `(q¹, p¹)` vanish, `complexTodaHamiltonianDensity` reduces to the
real ATFT Hamiltonian density `todaHamiltonianDensity d q₀ p₀`. -/
@[simp]
theorem complexTodaHamiltonianDensity_zero_imag
    (q₀ p₀ : EuclideanSpace ℝ (Fin r)) :
    complexTodaHamiltonianDensity d q₀ 0 p₀ 0 = todaHamiltonianDensity d q₀ p₀ := by
  simp [complexTodaHamiltonianDensity_def, todaHamiltonianDensity_def]

private noncomputable def splitSymplecticBilin (r : ℕ) :
    LinearMap.BilinForm ℝ
      ((EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) ×
        (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r))) :=
  (todaSymplecticForm r).toBilinForm.comp (LinearMap.fst ℝ _ _) (LinearMap.fst ℝ _ _) -
    (todaSymplecticForm r).toBilinForm.comp (LinearMap.snd ℝ _ _) (LinearMap.snd ℝ _ _)

/-- The complexified ATFT symplectic 2-form (`\label{eq:ome_0}`):
`ω^ℂ((u₀, u₁), (v₀, v₁)) = ω_g(u₀, v₀) - ω_g(u₁, v₁)`, packaged as a `TauCeti.SymplecticForm`. -/
noncomputable def complexTodaSymplecticForm (r : ℕ) :
    TauCeti.SymplecticForm
      ((EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) ×
        (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r))) where
  toBilinForm := splitSymplecticBilin r
  isAlt u := by
    simp [splitSymplecticBilin, TauCeti.SymplecticForm.self_eq_zero]
  nondegenerate :=
    (LinearMap.IsAlt.isRefl (B := splitSymplecticBilin r) fun u ↦ by
      simp [splitSymplecticBilin,
        TauCeti.SymplecticForm.self_eq_zero]).nondegenerate_iff_separatingLeft.mpr
      fun u hu ↦ by
        ext1
        · exact todaSymplecticForm_nondegenerate r u.1 fun v₀ ↦ by
            have h := hu (v₀, 0)
            simpa [splitSymplecticBilin] using h
        · exact todaSymplecticForm_nondegenerate r u.2 fun v₁ ↦ by
            have h := hu (0, v₁)
            simp only [splitSymplecticBilin, LinearMap.sub_apply, LinearMap.BilinForm.comp_apply,
              LinearMap.fst_apply, LinearMap.snd_apply, map_zero, zero_sub, neg_eq_zero] at h
            exact h

@[simp]
theorem complexTodaSymplecticForm_apply (r : ℕ)
    (u v : (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) ×
      (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r))) :
    complexTodaSymplecticForm r u v =
      todaSymplecticForm r u.1 v.1 - todaSymplecticForm r u.2 v.2 := by
  simp [complexTodaSymplecticForm, splitSymplecticBilin]

theorem complexTodaSymplecticForm_skew (r : ℕ)
    (u v : (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) ×
      (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r))) :
    complexTodaSymplecticForm r u v = -complexTodaSymplecticForm r v u :=
  ((complexTodaSymplecticForm r).neg_eq v u).symm

theorem complexTodaSymplecticForm_nondegenerate (r : ℕ)
    (u : (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) ×
      (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)))
    (hu : ∀ v, complexTodaSymplecticForm r u v = 0) : u = 0 :=
  (complexTodaSymplecticForm r).separatingLeft u hu

end Complexified

/-! ### Orthogonal Reflections and Bipartite Root Partitions -/

section Reflections

variable {r : ℕ}

/-- Explicit coordinate reflection formula for Mathlib's `Submodule.reflection (ℝ ∙ α)ᗮ` across
the hyperplane orthogonal to `α` in `EuclideanSpace ℝ (Fin r)`:
`Submodule.reflection (ℝ ∙ α)ᗮ v = v - (2 ⟪v, α⟫ / ⟪α, α⟫) • α`. -/
theorem reflection_orthogonal_singleton_apply (α v : EuclideanSpace ℝ (Fin r)) :
    Submodule.reflection (ℝ ∙ α)ᗮ v = v - ((2 * inner ℝ v α) / inner ℝ α α) • α := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [two_smul, ← add_smul, show inner ℝ α v / ‖α‖ ^ 2 + inner ℝ α v / ‖α‖ ^ 2 =
      (2 * inner ℝ v α) / inner ℝ α α by
    rw [real_inner_comm α v, ← real_inner_self_eq_norm_sq]
    ring]
  abel

private lemma reflection_of_orthogonal {α v : EuclideanSpace ℝ (Fin r)}
    (horth : inner ℝ v α = 0) :
    Submodule.reflection (ℝ ∙ α)ᗮ v = v :=
  Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr horth)

private lemma reflection_commute_of_orthogonal {α β : EuclideanSpace ℝ (Fin r)}
    (horth : inner ℝ α β = 0) (v : EuclideanSpace ℝ (Fin r)) :
    Submodule.reflection (ℝ ∙ α)ᗮ (Submodule.reflection (ℝ ∙ β)ᗮ v) =
      Submodule.reflection (ℝ ∙ β)ᗮ (Submodule.reflection (ℝ ∙ α)ᗮ v) := by
  have horth' : inner ℝ β α = 0 := by rw [real_inner_comm, horth]
  simp only [reflection_orthogonal_singleton_apply, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, horth, horth', mul_zero, sub_zero]
  abel

private lemma foldr_reflection_of_forall_orthogonal {L : List (EuclideanSpace ℝ (Fin r))}
    {v : EuclideanSpace ℝ (Fin r)} (h : ∀ α ∈ L, inner ℝ v α = 0) :
    L.foldr (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f) LinearMap.id v =
      v := by
  induction L with
  | nil => rfl
  | cons α L ih =>
    simp only [List.foldr_cons, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv]
    rw [ih fun β hβ ↦ h β (List.mem_cons_of_mem α hβ),
      reflection_of_orthogonal (h α (List.mem_cons_self))]

private lemma foldr_reflection_commute_of_forall_orthogonal
    {L : List (EuclideanSpace ℝ (Fin r))} {β : EuclideanSpace ℝ (Fin r)}
    (h : ∀ α ∈ L, inner ℝ β α = 0) (v : EuclideanSpace ℝ (Fin r)) :
    L.foldr (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f) LinearMap.id
        (Submodule.reflection (ℝ ∙ β)ᗮ v) =
      Submodule.reflection (ℝ ∙ β)ᗮ
        (L.foldr (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f)
          LinearMap.id v) := by
  induction L generalizing v with
  | nil => rfl
  | cons α L ih =>
    simp only [List.foldr_cons, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv]
    rw [ih fun γ hγ ↦ h γ (List.mem_cons_of_mem α hγ)]
    exact reflection_commute_of_orthogonal (by
      rw [real_inner_comm]
      exact h α (List.mem_cons_self)) _

private lemma foldr_reflection_involutive {L : List (EuclideanSpace ℝ (Fin r))}
    (hpw : L.Pairwise fun α β ↦ inner ℝ α β = 0) (v : EuclideanSpace ℝ (Fin r)) :
    L.foldr (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f) LinearMap.id
      (L.foldr (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f)
        LinearMap.id v) = v := by
  induction L generalizing v with
  | nil => rfl
  | cons α L ih =>
    rw [List.pairwise_cons] at hpw
    simp only [List.foldr_cons, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv]
    rw [foldr_reflection_commute_of_forall_orthogonal hpw.1,
      Submodule.reflection_involutive, ih hpw.2]

private lemma foldr_reflection_neg_of_mem {L : List (EuclideanSpace ℝ (Fin r))}
    (hpw : L.Pairwise fun α β ↦ inner ℝ α β = 0)
    {β : EuclideanSpace ℝ (Fin r)} (hmem : β ∈ L) :
    L.foldr (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f)
      LinearMap.id β = -β := by
  induction L with
  | nil => simp at hmem
  | cons α L ih =>
    rw [List.pairwise_cons] at hpw
    simp only [List.foldr_cons, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [foldr_reflection_of_forall_orthogonal hpw.1,
        Submodule.reflection_orthogonalComplement_singleton_eq_neg]
    · rw [ih hpw.2 hmem', map_neg,
        reflection_of_orthogonal (by rw [real_inner_comm]; exact hpw.1 β hmem')]

private lemma foldr_reflection_inner {L : List (EuclideanSpace ℝ (Fin r))}
    (u v : EuclideanSpace ℝ (Fin r)) :
    inner ℝ
        (L.foldr (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f) LinearMap.id u)
        (L.foldr (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f) LinearMap.id v) =
      inner ℝ u v := by
  induction L with
  | nil => rfl
  | cons α L ih =>
    simp only [List.foldr_cons, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv]
    rw [LinearIsometryEquiv.inner_map_map, ih]

end Reflections

/-! ### Bipartite White/Black Root Partitions and Real Hamiltonian Forms -/

/-- A bipartite white/black coloring `π_g = W_g ⊔ B_g` of the extended admissible roots
`α₀, α₁, …, αᵣ` such that roots of the same color are pairwise orthogonal (`\label{eq:alj}`). -/
structure BipartiteRootPartition {r : ℕ} (d : AdmissibleRootDatum r) where
  /-- `true` if `α_j ∈ W_g` (white root), `false` if `α_j ∈ B_g` (black root). -/
  isWhite : Fin (r + 1) → Bool
  /-- Every admissible root is nonzero. -/
  extRoot_ne_zero : ∀ j : Fin (r + 1), d.extRoot j ≠ 0
  /-- Distinct white roots are orthogonal. -/
  white_orthogonal : ∀ i j : Fin (r + 1),
    isWhite i = true → isWhite j = true → i ≠ j → inner ℝ (d.extRoot i) (d.extRoot j) = 0
  /-- Distinct black roots are orthogonal. -/
  black_orthogonal : ∀ i j : Fin (r + 1),
    isWhite i = false → isWhite j = false → i ≠ j → inner ℝ (d.extRoot i) (d.extRoot j) = 0

namespace BipartiteRootPartition

variable {r : ℕ} {d : AdmissibleRootDatum r} (P : BipartiteRootPartition d)

/-- The list of extended white roots `W_g`. -/
def whiteRoots : List (EuclideanSpace ℝ (Fin r)) :=
  ((List.finRange (r + 1)).filter fun j ↦ P.isWhite j).map d.extRoot

/-- The list of extended black roots `B_g`. -/
def blackRoots : List (EuclideanSpace ℝ (Fin r)) :=
  ((List.finRange (r + 1)).filter fun j ↦ !P.isWhite j).map d.extRoot

/-- The list of simple white roots `W_g^{\mathrm{fin}} = W_g \setminus \{α₀\}`. -/
def whiteSimpleRoots : List (EuclideanSpace ℝ (Fin r)) :=
  ((List.finRange r).filter fun k ↦ P.isWhite k.succ).map d.simpleRoots

/-- The list of simple black roots `B_g^{\mathrm{fin}} = B_g \setminus \{α₀\}`. -/
def blackSimpleRoots : List (EuclideanSpace ℝ (Fin r)) :=
  ((List.finRange r).filter fun k ↦ !P.isWhite k.succ).map d.simpleRoots

/-- Number of white roots `|W_g|`. -/
def whiteCount : ℕ :=
  (Finset.univ.filter fun j : Fin (r + 1) ↦ P.isWhite j = true).card

theorem whiteCount_def :
    P.whiteCount = (Finset.univ.filter fun j : Fin (r + 1) ↦ P.isWhite j = true).card := by rfl

/-- Number of black roots `|B_g|`. -/
def blackCount : ℕ :=
  (Finset.univ.filter fun j : Fin (r + 1) ↦ P.isWhite j = false).card

theorem blackCount_def :
    P.blackCount = (Finset.univ.filter fun j : Fin (r + 1) ↦ P.isWhite j = false).card := by rfl

private lemma pairwise_map_of_nodup_filter {n : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin r)}
    {p : Fin n → Bool}
    (hp : ∀ i j : Fin n, p i = true → p j = true → i ≠ j → inner ℝ (f i) (f j) = 0) :
    (((List.finRange n).filter p).map f).Pairwise fun α β ↦ inner ℝ α β = 0 := by
  have hnd : ((List.finRange n).filter p).Pairwise (· ≠ ·) := (List.nodup_finRange n).filter p
  have hmem : ∀ i ∈ (List.finRange n).filter p, p i = true :=
    fun i hi ↦ (List.mem_filter.mp hi).2
  rw [List.pairwise_map]
  generalize (List.finRange n).filter p = L at hnd hmem ⊢
  induction L with
  | nil => exact List.Pairwise.nil
  | cons i L ih =>
    rw [List.pairwise_cons] at hnd ⊢
    refine ⟨fun j hj ↦ hp i j (hmem i (List.mem_cons_self))
      (hmem j (List.mem_cons_of_mem i hj)) (hnd.1 j hj),
      ih hnd.2 fun j hj ↦ hmem j (List.mem_cons_of_mem i hj)⟩

private lemma whiteRoots_pairwise_orthogonal :
    P.whiteRoots.Pairwise fun α β ↦ inner ℝ α β = 0 :=
  pairwise_map_of_nodup_filter P.white_orthogonal

private lemma blackRoots_pairwise_orthogonal :
    P.blackRoots.Pairwise fun α β ↦ inner ℝ α β = 0 :=
  pairwise_map_of_nodup_filter fun i j hi hj hij ↦
    P.black_orthogonal i j (by simpa using hi) (by simpa using hj) hij

private lemma whiteSimpleRoots_pairwise_orthogonal :
    P.whiteSimpleRoots.Pairwise fun α β ↦ inner ℝ α β = 0 :=
  pairwise_map_of_nodup_filter fun i j hi hj hij ↦ by
    simpa [AdmissibleRootDatum.extRoot_succ] using
      P.white_orthogonal i.succ j.succ hi hj ((Fin.succ_injective _).ne hij)

private lemma blackSimpleRoots_pairwise_orthogonal :
    P.blackSimpleRoots.Pairwise fun α β ↦ inner ℝ α β = 0 :=
  pairwise_map_of_nodup_filter fun i j hi hj hij ↦ by
    simpa [AdmissibleRootDatum.extRoot_succ] using
      P.black_orthogonal i.succ j.succ (by simpa using hi) (by simpa using hj)
        ((Fin.succ_injective _).ne hij)

/-- The extended white reflection product `S_w^{\mathrm{ext}} = ∏_{α ∈ W_g} S_α`. -/
noncomputable def whiteReflectionOp :
    EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
  P.whiteRoots.foldr (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f)
    LinearMap.id

/-- The extended black reflection product `S_b = ∏_{β ∈ B_g} S_β`. -/
noncomputable def blackReflectionOp :
    EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
  P.blackRoots.foldr (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f)
    LinearMap.id

/-- The finite white simple-root reflection product
`S_w = ∏_{α ∈ W_g \setminus \{α₀\}} S_α`. -/
noncomputable def whiteSimpleReflectionOp :
    EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
  P.whiteSimpleRoots.foldr (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f)
    LinearMap.id

/-- The finite black simple-root reflection product
`S_b^{\mathrm{fin}} = ∏_{β ∈ B_g \setminus \{α₀\}} S_β`. -/
noncomputable def blackSimpleReflectionOp :
    EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
  P.blackSimpleRoots.foldr (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f)
    LinearMap.id

/-- The finite dihedral Coxeter operator `C = S_w ∘ S_b` built strictly from simple roots
(`\label{eq:Cox1}`). -/
noncomputable def dihedralCoxeterOp :
    EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
  P.whiteSimpleReflectionOp.comp P.blackSimpleReflectionOp

theorem whiteReflectionOp_def :
    P.whiteReflectionOp =
      P.whiteRoots.foldr (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f)
        LinearMap.id := by
  rfl

theorem blackReflectionOp_def :
    P.blackReflectionOp =
      P.blackRoots.foldr (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f)
        LinearMap.id := by
  rfl

theorem whiteSimpleReflectionOp_def :
    P.whiteSimpleReflectionOp =
      P.whiteSimpleRoots.foldr (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f)
        LinearMap.id := by
  rfl

theorem blackSimpleReflectionOp_def :
    P.blackSimpleReflectionOp =
      P.blackSimpleRoots.foldr (fun α f ↦ (Submodule.reflection (ℝ ∙ α)ᗮ).toLinearMap.comp f)
        LinearMap.id := by
  rfl

theorem dihedralCoxeterOp_def :
    P.dihedralCoxeterOp = P.whiteSimpleReflectionOp.comp P.blackSimpleReflectionOp := by
  rfl

/-- When the minimal root `α₀` is white (`P.isWhite 0 = true`), the black extended and finite
reflection products coincide (`blackSimpleReflectionOp = blackReflectionOp`). -/
theorem blackSimpleReflectionOp_eq_blackReflectionOp (h0 : P.isWhite 0 = true) :
    P.blackSimpleReflectionOp = P.blackReflectionOp := by
  have hroots : P.blackRoots = P.blackSimpleRoots := by
    unfold blackRoots blackSimpleRoots
    rw [List.finRange_succ, List.filter_cons]
    simp [h0, List.filter_map, Function.comp_def, AdmissibleRootDatum.extRoot_succ]
  rw [blackSimpleReflectionOp_def, blackReflectionOp_def, hroots]

/-- `S_w^{\mathrm{ext}}` is an involution. -/
theorem whiteReflectionOp_involutive (v : EuclideanSpace ℝ (Fin r)) :
    P.whiteReflectionOp (P.whiteReflectionOp v) = v :=
  foldr_reflection_involutive P.whiteRoots_pairwise_orthogonal v

/-- `S_b` is an involution: `S_b(S_b(v)) = v`. -/
theorem blackReflectionOp_involutive (v : EuclideanSpace ℝ (Fin r)) :
    P.blackReflectionOp (P.blackReflectionOp v) = v :=
  foldr_reflection_involutive P.blackRoots_pairwise_orthogonal v

/-- `whiteSimpleReflectionOp` is an involution. -/
theorem whiteSimpleReflectionOp_involutive (v : EuclideanSpace ℝ (Fin r)) :
    P.whiteSimpleReflectionOp (P.whiteSimpleReflectionOp v) = v :=
  foldr_reflection_involutive P.whiteSimpleRoots_pairwise_orthogonal v

/-- `blackSimpleReflectionOp` is an involution. -/
theorem blackSimpleReflectionOp_involutive (v : EuclideanSpace ℝ (Fin r)) :
    P.blackSimpleReflectionOp (P.blackSimpleReflectionOp v) = v :=
  foldr_reflection_involutive P.blackSimpleRoots_pairwise_orthogonal v

/-- `S_b` preserves the Euclidean inner product. -/
theorem blackReflectionOp_inner (u v : EuclideanSpace ℝ (Fin r)) :
    inner ℝ (P.blackReflectionOp u) (P.blackReflectionOp v) = inner ℝ u v :=
  foldr_reflection_inner u v

/-- `dihedralCoxeterOp` preserves the Euclidean inner product. -/
theorem dihedralCoxeterOp_inner (u v : EuclideanSpace ℝ (Fin r)) :
    inner ℝ (P.dihedralCoxeterOp u) (P.dihedralCoxeterOp v) = inner ℝ u v := by
  rw [dihedralCoxeterOp_def, LinearMap.comp_apply, LinearMap.comp_apply,
    whiteSimpleReflectionOp_def, blackSimpleReflectionOp_def]
  exact (foldr_reflection_inner _ _).trans (foldr_reflection_inner u v)

/-- `S_b` negates every black root: `S_b(β_j) = -β_j` (`\label{eq:alj}`). -/
theorem blackReflectionOp_of_black {j : Fin (r + 1)} (hj : P.isWhite j = false) :
    P.blackReflectionOp (d.extRoot j) = -d.extRoot j := by
  refine foldr_reflection_neg_of_mem P.blackRoots_pairwise_orthogonal ?_
  unfold blackRoots
  rw [List.mem_map]
  refine ⟨j, ?_, rfl⟩
  rw [List.mem_filter]
  exact ⟨List.mem_finRange j, by simp [hj]⟩

/-- `S_w^{\mathrm{ext}}` negates every white root. -/
theorem whiteReflectionOp_of_white {j : Fin (r + 1)} (hj : P.isWhite j = true) :
    P.whiteReflectionOp (d.extRoot j) = -d.extRoot j := by
  refine foldr_reflection_neg_of_mem P.whiteRoots_pairwise_orthogonal ?_
  unfold whiteRoots
  rw [List.mem_map]
  refine ⟨j, ?_, rfl⟩
  rw [List.mem_filter]
  exact ⟨List.mem_finRange j, by simp [hj]⟩

/-- `whiteSimpleReflectionOp` negates every white simple root. -/
theorem whiteSimpleReflectionOp_of_white {k : Fin r} (hk : P.isWhite k.succ = true) :
    P.whiteSimpleReflectionOp (d.simpleRoots k) = -d.simpleRoots k := by
  refine foldr_reflection_neg_of_mem P.whiteSimpleRoots_pairwise_orthogonal ?_
  unfold whiteSimpleRoots
  rw [List.mem_map]
  refine ⟨k, ?_, rfl⟩
  rw [List.mem_filter]
  exact ⟨List.mem_finRange k, hk⟩

/-- `blackSimpleReflectionOp` negates every black simple root. -/
theorem blackSimpleReflectionOp_of_black {k : Fin r} (hk : P.isWhite k.succ = false) :
    P.blackSimpleReflectionOp (d.simpleRoots k) = -d.simpleRoots k := by
  refine foldr_reflection_neg_of_mem P.blackSimpleRoots_pairwise_orthogonal ?_
  unfold blackSimpleRoots
  rw [List.mem_map]
  refine ⟨k, ?_, rfl⟩
  rw [List.mem_filter]
  exact ⟨List.mem_finRange k, by simp [hk]⟩

/-- The `+1` eigenspace `V_+ = {v | S_b(v) = v}` of the black reflection involution `S_b`. -/
noncomputable def rhfPlusSubspace : Submodule ℝ (EuclideanSpace ℝ (Fin r)) where
  carrier := {v | P.blackReflectionOp v = v}
  add_mem' {u v} hu hv := by
    change P.blackReflectionOp (u + v) = u + v
    rw [map_add, hu, hv]
  zero_mem' := by simp
  smul_mem' c {v} hv := by
    change P.blackReflectionOp (c • v) = c • v
    rw [map_smul, hv]

/-- The `-1` eigenspace `V_- = {v | S_b(v) = -v}` of the black reflection involution `S_b`. -/
noncomputable def rhfMinusSubspace : Submodule ℝ (EuclideanSpace ℝ (Fin r)) where
  carrier := {v | P.blackReflectionOp v = -v}
  add_mem' {u v} hu hv := by
    change P.blackReflectionOp (u + v) = -(u + v)
    rw [map_add, hu, hv]
    abel
  zero_mem' := by simp
  smul_mem' c {v} hv := by
    change P.blackReflectionOp (c • v) = -(c • v)
    rw [map_smul, hv, smul_neg]

/-- Characterization of `V_+` (`\label{eq:palj}`): `v ∈ V_+` iff `v` is orthogonal to every
black root `β_j ∈ B_g`. -/
theorem mem_rhfPlusSubspace_iff_orthogonal_black (v : EuclideanSpace ℝ (Fin r)) :
    v ∈ P.rhfPlusSubspace ↔
      ∀ j : Fin (r + 1), P.isWhite j = false → inner ℝ v (d.extRoot j) = 0 := by
  constructor
  · intro hv j hj
    have hneg : P.blackReflectionOp (d.extRoot j) = -d.extRoot j := P.blackReflectionOp_of_black hj
    have hinner : inner ℝ (P.blackReflectionOp v) (P.blackReflectionOp (d.extRoot j)) =
        inner ℝ v (d.extRoot j) := foldr_reflection_inner v (d.extRoot j)
    change P.blackReflectionOp v = v at hv
    rw [hv, hneg, inner_neg_right] at hinner
    linarith
  · intro horth
    change P.blackReflectionOp v = v
    refine foldr_reflection_of_forall_orthogonal fun β hβ ↦ ?_
    unfold blackRoots at hβ
    rw [List.mem_map] at hβ
    rcases hβ with ⟨j, hjmem, rfl⟩
    rw [List.mem_filter] at hjmem
    exact horth j (by simpa using hjmem.2)

/-- `V_+` and `V_-` are mutually orthogonal (`\label{eq:M-c}`). -/
theorem rhfPlusSubspace_orthogonal_rhfMinusSubspace
    {u v : EuclideanSpace ℝ (Fin r)} (hu : u ∈ P.rhfPlusSubspace) (hv : v ∈ P.rhfMinusSubspace) :
    inner ℝ u v = 0 := by
  have hinner : inner ℝ (P.blackReflectionOp u) (P.blackReflectionOp v) = inner ℝ u v :=
    foldr_reflection_inner u v
  change P.blackReflectionOp u = u at hu
  change P.blackReflectionOp v = -v at hv
  rw [hu, hv, inner_neg_right] at hinner
  linarith

/-- Direct-sum decomposition `V = V_+ ⊕ V_-` (`\label{eq:M-c}`): every vector decomposes into its
`+1` and `-1` eigencomponents under `S_b`. -/
theorem rhf_orthogonal_decomp (v : EuclideanSpace ℝ (Fin r)) :
    ∃ (vPlus vMinus : EuclideanSpace ℝ (Fin r)),
      vPlus ∈ P.rhfPlusSubspace ∧ vMinus ∈ P.rhfMinusSubspace ∧ v = vPlus + vMinus := by
  refine ⟨((1 / 2 : ℝ)) • (v + P.blackReflectionOp v),
    ((1 / 2 : ℝ)) • (v - P.blackReflectionOp v), ?_, ?_, ?_⟩
  · change P.blackReflectionOp (((1 / 2 : ℝ)) • (v + P.blackReflectionOp v)) =
      ((1 / 2 : ℝ)) • (v + P.blackReflectionOp v)
    rw [map_smul, map_add, P.blackReflectionOp_involutive, add_comm]
  · change P.blackReflectionOp (((1 / 2 : ℝ)) • (v - P.blackReflectionOp v)) =
      -(((1 / 2 : ℝ)) • (v - P.blackReflectionOp v))
    rw [map_smul, map_sub, P.blackReflectionOp_involutive, ← smul_neg]
    congr 1
    abel
  · rw [← smul_add]
    have hsum : (v + P.blackReflectionOp v) + (v - P.blackReflectionOp v) = (2 : ℝ) • v := by
      rw [two_smul]
      abel
    rw [hsum, smul_smul]
    norm_num

/-- The anti-involution `\tilde{𝒞} = 𝒞 ∘ *` (`\label{eq:M-c}`) acting on complexified fields
`(q⁰, q¹)` representing `q⁰ + i q¹`: `\tilde{𝒞}(q⁰, q¹) = (S_b q⁰, -S_b q¹)`. -/
noncomputable def rhfAntiInvolution
    (z : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) :
    EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) :=
  (P.blackReflectionOp z.1, -P.blackReflectionOp z.2)

theorem rhfAntiInvolution_apply (z : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) :
    P.rhfAntiInvolution z = (P.blackReflectionOp z.1, -P.blackReflectionOp z.2) := by rfl

theorem rhfAntiInvolution_involutive (z : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) :
    P.rhfAntiInvolution (P.rhfAntiInvolution z) = z := by
  ext1
  · simp [rhfAntiInvolution_apply, P.blackReflectionOp_involutive]
  · simp [rhfAntiInvolution_apply, map_neg, P.blackReflectionOp_involutive]

/-- Fixed-point set of `\tilde{𝒞} = 𝒞 ∘ *` (`\label{eq:M-c}`): `(q⁰, q¹)` is invariant under
`\tilde{𝒞}` iff `(q⁰, q¹) ∈ V_+ ⊕ i V_-`. -/
theorem rhfAntiInvolution_fixed_iff (z : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) :
    P.rhfAntiInvolution z = z ↔ z.1 ∈ P.rhfPlusSubspace ∧ z.2 ∈ P.rhfMinusSubspace := by
  rw [rhfAntiInvolution_apply, Prod.ext_iff]
  change (P.blackReflectionOp z.1 = z.1 ∧ -P.blackReflectionOp z.2 = z.2) ↔
    (P.blackReflectionOp z.1 = z.1 ∧ P.blackReflectionOp z.2 = -z.2)
  exact and_congr_right fun _ ↦ neg_eq_iff_eq_neg

/-- White/black splitting of the null-root sum (`\label{eq:a0}`):
`∑_{α_k ∈ W_g} n_k α_k + ∑_{β_k ∈ B_g} n_k β_k = 0`. -/
theorem sum_extMark_white_black :
    (∑ j : Fin (r + 1) with P.isWhite j = true, (d.extMark j : ℝ) • d.extRoot j) +
      (∑ j : Fin (r + 1) with P.isWhite j = false, (d.extMark j : ℝ) • d.extRoot j) = 0 := by
  have hpart := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun j : Fin (r + 1) ↦ P.isWhite j = true)
    (f := fun j : Fin (r + 1) ↦ (d.extMark j : ℝ) • d.extRoot j)
  have hnot : (Finset.univ.filter fun j : Fin (r + 1) ↦ ¬P.isWhite j = true) =
      (Finset.univ.filter fun j : Fin (r + 1) ↦ P.isWhite j = false) := by
    ext j
    simp
  rw [hnot] at hpart
  rw [hpart, d.sum_extMark_smul_extRoot]

/-- The Real Hamiltonian Form density (`\label{eq:*H-g}`):
`ℋ_g^ℝ(q^+, q^-, p^+, p^-) = 1/2 (p^+, p^+) - 1/2 (p^-, p^-) +
  ∑_{α_k ∈ W_g} n_k (e^{-(q^+, α_k)} - 1) + ∑_{β_k ∈ B_g} n_k (cos(q^-, β_k) - 1)`. -/
noncomputable def rhfHamiltonianDensity
    (qPlus qMinus pPlus pMinus : EuclideanSpace ℝ (Fin r)) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ pPlus pPlus - (1 / 2 : ℝ) * inner ℝ pMinus pMinus +
    (∑ j : Fin (r + 1) with P.isWhite j = true,
      (d.extMark j : ℝ) * (Real.exp (-inner ℝ qPlus (d.extRoot j)) - 1)) +
    (∑ j : Fin (r + 1) with P.isWhite j = false,
      (d.extMark j : ℝ) * (Real.cos (inner ℝ qMinus (d.extRoot j)) - 1))

theorem rhfHamiltonianDensity_def
    (qPlus qMinus pPlus pMinus : EuclideanSpace ℝ (Fin r)) :
    P.rhfHamiltonianDensity qPlus qMinus pPlus pMinus =
      (1 / 2 : ℝ) * inner ℝ pPlus pPlus - (1 / 2 : ℝ) * inner ℝ pMinus pMinus +
        (∑ j : Fin (r + 1) with P.isWhite j = true,
          (d.extMark j : ℝ) * (Real.exp (-inner ℝ qPlus (d.extRoot j)) - 1)) +
        (∑ j : Fin (r + 1) with P.isWhite j = false,
          (d.extMark j : ℝ) * (Real.cos (inner ℝ qMinus (d.extRoot j)) - 1)) := by rfl

/-- The Real Hamiltonian Form symplectic 2-form (`\label{eq:*ome-g}`):
`ω_g^ℝ = (δp^+ ∧ δq^+) - (δp^- ∧ δq^-)`, packaged as a `TauCeti.SymplecticForm`. -/
noncomputable def rhfSymplecticForm (r : ℕ) :
    TauCeti.SymplecticForm
      ((EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) ×
        (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r))) :=
  complexTodaSymplecticForm r

theorem rhfSymplecticForm_def (r : ℕ) :
    rhfSymplecticForm r = complexTodaSymplecticForm r := by rfl

@[simp]
theorem rhfSymplecticForm_apply (r : ℕ)
    (u v : (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) ×
      (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r))) :
    rhfSymplecticForm r u v =
      todaSymplecticForm r u.1 v.1 - todaSymplecticForm r u.2 v.2 := by
  simp [rhfSymplecticForm]

theorem rhfSymplecticForm_skew (r : ℕ)
    (u v : (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) ×
      (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r))) :
    rhfSymplecticForm r u v = -rhfSymplecticForm r v u :=
  ((rhfSymplecticForm r).neg_eq v u).symm

theorem rhfSymplecticForm_nondegenerate (r : ℕ)
    (u : (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) ×
      (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)))
    (hu : ∀ v, rhfSymplecticForm r u v = 0) : u = 0 :=
  (rhfSymplecticForm r).separatingLeft u hu

/-- Invariance of `ω_g^ℝ` under the involutive automorphism `S_b` (`\label{eq:Cc}` (2)). -/
theorem rhfSymplecticForm_invariant_blackReflection
    (u v : (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) ×
      (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r))) :
    rhfSymplecticForm r
        ((P.blackReflectionOp u.1.1, P.blackReflectionOp u.1.2),
          (P.blackReflectionOp u.2.1, P.blackReflectionOp u.2.2))
        ((P.blackReflectionOp v.1.1, P.blackReflectionOp v.1.2),
          (P.blackReflectionOp v.2.1, P.blackReflectionOp v.2.2)) =
      rhfSymplecticForm r u v := by
  simp only [rhfSymplecticForm_apply, todaSymplecticForm_apply, blackReflectionOp_inner]

/-- **RHF Reduction Theorem (`\label{eq:palj}`, `\label{eq:*H-g}`):** when `q^+ ∈ V_+`
(so `(q^+, β_j) = 0` for all `β_j ∈ B_g`) and `q^-` is orthogonal to all white roots
`α_j ∈ W_g` (so `(q^-, α_j) = 0`), the complexified ATFT Hamiltonian density restricts to the
Real Hamiltonian Form density `ℋ_g^ℝ(q^+, q^-, p^+, p^-)`. -/
theorem complexTodaHamiltonianDensity_eq_rhfHamiltonianDensity
    {qPlus qMinus pPlus pMinus : EuclideanSpace ℝ (Fin r)}
    (hqPlus : qPlus ∈ P.rhfPlusSubspace)
    (hqMinus : ∀ j : Fin (r + 1), P.isWhite j = true → inner ℝ qMinus (d.extRoot j) = 0) :
    complexTodaHamiltonianDensity d qPlus qMinus pPlus pMinus =
      P.rhfHamiltonianDensity qPlus qMinus pPlus pMinus := by
  have hblack : ∀ j : Fin (r + 1), P.isWhite j = false → inner ℝ qPlus (d.extRoot j) = 0 :=
    (P.mem_rhfPlusSubspace_iff_orthogonal_black qPlus).mp hqPlus
  simp only [complexTodaHamiltonianDensity_def, rhfHamiltonianDensity_def]
  have hpart := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun j : Fin (r + 1) ↦ P.isWhite j = true)
    (f := fun j : Fin (r + 1) ↦ (d.extMark j : ℝ) *
      (Real.exp (-inner ℝ qPlus (d.extRoot j)) * Real.cos (inner ℝ qMinus (d.extRoot j)) - 1))
  have hnot : (Finset.univ.filter fun j : Fin (r + 1) ↦ ¬P.isWhite j = true) =
      (Finset.univ.filter fun j : Fin (r + 1) ↦ P.isWhite j = false) := by
    ext j
    simp
  rw [hnot] at hpart
  rw [← hpart]
  have hw : (∑ j : Fin (r + 1) with P.isWhite j = true, (d.extMark j : ℝ) *
      (Real.exp (-inner ℝ qPlus (d.extRoot j)) * Real.cos (inner ℝ qMinus (d.extRoot j)) - 1)) =
      ∑ j : Fin (r + 1) with P.isWhite j = true,
        (d.extMark j : ℝ) * (Real.exp (-inner ℝ qPlus (d.extRoot j)) - 1) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjw : P.isWhite j = true := (Finset.mem_filter.mp hj).2
    simp [hqMinus j hjw]
  have hb : (∑ j : Fin (r + 1) with P.isWhite j = false, (d.extMark j : ℝ) *
      (Real.exp (-inner ℝ qPlus (d.extRoot j)) * Real.cos (inner ℝ qMinus (d.extRoot j)) - 1)) =
      ∑ j : Fin (r + 1) with P.isWhite j = false,
        (d.extMark j : ℝ) * (Real.cos (inner ℝ qMinus (d.extRoot j)) - 1) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjb : P.isWhite j = false := (Finset.mem_filter.mp hj).2
    simp [hblack j hjb]
  rw [hw, hb]
  ring

/-- The **dual Real Hamiltonian Form partition** (Section 6), obtained by exchanging the sets of
white and black admissible roots (`W_g ↔ B_g`). -/
def dual : BipartiteRootPartition d where
  isWhite j := !P.isWhite j
  extRoot_ne_zero := P.extRoot_ne_zero
  white_orthogonal i j hi hj hij :=
    P.black_orthogonal i j (by simpa using hi) (by simpa using hj) hij
  black_orthogonal i j hi hj hij :=
    P.white_orthogonal i j (by simpa using hi) (by simpa using hj) hij

@[simp]
theorem isWhite_dual (j : Fin (r + 1)) : P.dual.isWhite j = !P.isWhite j := by rfl

@[simp]
theorem whiteCount_dual : P.dual.whiteCount = P.blackCount := by
  simp [whiteCount_def, blackCount_def, isWhite_dual]

@[simp]
theorem blackCount_dual : P.dual.blackCount = P.whiteCount := by
  simp [whiteCount_def, blackCount_def, isWhite_dual]

/-- Whenever `|W_g| ≠ |B_g|`, the dual RHF has strictly different white-root cardinality from the
primal RHF (Section 6). -/
theorem whiteCount_dual_ne (hne : P.whiteCount ≠ P.blackCount) :
    P.dual.whiteCount ≠ P.whiteCount := by
  rw [whiteCount_dual]
  exact hne.symm

end BipartiteRootPartition

end Papers.arxiv_2205_03844
