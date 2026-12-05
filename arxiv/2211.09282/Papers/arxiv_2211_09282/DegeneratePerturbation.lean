module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gordon W. Semenoff, "Boundary
   ferromagnetism in zigzag edged graphene", arXiv:2211.09282, https://arxiv.org/abs/2211.09282,
   DOI: https://doi.org/10.1063/5.0135165. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09282.FockHamiltonian
public import Papers.arxiv_2211_09282.ShiftSinglet

/-!
# Single-Particle Bulk Projectors, Edge Field Operators, and Bulk-Vacuum Contractions

Projector definitions, projected edge-mode field operators, and Dirac-sea bulk-vacuum contractions
for first-order degenerate perturbation theory on the chiral zero-energy subspace
(`gammaStateEmbed`) in Gordon W. Semenoff, *Boundary ferromagnetism in zigzag edged graphene*,
*J. Math. Phys.* 64, 072301 (2023) (`arXiv:2211.09282v1`), proved under standard Lean axioms.

## Main declarations

* `chiralBulkPosProjector`, `chiralBulkNegProjector`: positive- and negative-frequency
  single-particle bulk projectors and sublattice completeness identities.
* `chiralEdgeFieldAnnih`, `chiralEdgeFieldCreate`, `chiralEdgeSiteDensity`,
  `projectedEdgeInteractionHam`, `bulkEnergyShiftE1`: projected edge field operators, offset
  edge charge density $\rho^{(0)}(a)$, projected edge interaction
  $h_{\mathrm{int}}$, and first-order bulk energy shift $E^{(1)}$.
* `inner_gammaStateEmbed_bulkDensity_inr`, `inner_gammaStateEmbed_bulkDensity_inl`,
  `inner_gammaStateEmbed_bulkFieldAnnih_bulkFieldCreate_inl`,
  `inner_gammaStateEmbed_bulkFieldCreate_bulkFieldAnnih_inl`,
  `inner_gammaStateEmbed_bulkDensity_mul`: exact Dirac-sea bulk-vacuum two-point and four-point
  contractions (–).

## Source correspondence

* Section III (, , , –,
  lines 377–510): `chiralBulkPosProjector`, `chiralBulkNegProjector`, `chiralEdgeFieldAnnih`,
  `chiralEdgeFieldCreate`, `chiralEdgeFieldCreate_chiralEdgeFieldAnnih_add`,
  `chiralEdgeSiteDensity`, `projectedEdgeInteractionHam`, `bulkEnergyShiftE1`,
  `inner_gammaStateEmbed_bulkDensity_inr`, `inner_gammaStateEmbed_bulkDensity_inl`,
  `inner_gammaStateEmbed_bulkFieldAnnih_bulkFieldCreate_inl`,
  `inner_gammaStateEmbed_bulkFieldCreate_bulkFieldAnnih_inl`,
  `inner_gammaStateEmbed_bulkDensity_mul`.

## Formalization Notes

* `arXiv:2211.09282v1`, `edge_zigzag.tex` `(\ref{id2})` (lines 447–448): the continuum identity
  corresponding to `inner_gammaStateEmbed_bulkDensity_inl` is printed with $+ \int dk_2\,
  |\phi^{(0)}(k_2; A)|^2$ on the right-hand side instead of $- \int dk_2\,
  |\phi^{(0)}(k_2; A)|^2$ (see `Contractions.lean` for the continuum disproof
  `contraction_bulkWaveNegA_zero_zero_ne_paper_sign` and repair `contraction_bulkWaveNegA`).
-/

public section

namespace Papers.arxiv_2211_09282

open scoped InnerProductSpace ComplexConjugate Matrix

/-! ### 1. Single-Particle Bulk Projectors and Edge-Mode Field Operators -/

section BulkProjectorsAndEdgeFields

variable {A B : Type*} [Fintype A] [Fintype B] {T : Matrix B A ℂ}
variable (hT : Function.Injective T.conjTranspose.mulVecLin)

/-- Positive-frequency single-particle bulk projector
`P_+(x, y) = ∑_k φ^{(+)}(k; x) φ^{(+)*}(k; y)`. -/
noncomputable def chiralBulkPosProjector (x y : A ⊕ B) : ℂ :=
  ∑ k : B, chiralBulkPosWave hT k x * star (chiralBulkPosWave hT k y)

/-- Negative-frequency single-particle bulk projector
`P_-(x, y) = ∑_k φ^{(-)}(k; x) φ^{(-)*}(k; y)`. -/
noncomputable def chiralBulkNegProjector (x y : A ⊕ B) : ℂ :=
  ∑ k : B, chiralBulkNegWave hT k x * star (chiralBulkNegWave hT k y)

theorem chiralBulkPosProjector_def (x y : A ⊕ B) :
    chiralBulkPosProjector hT x y =
      ∑ k : B, chiralBulkPosWave hT k x * star (chiralBulkPosWave hT k y) := (rfl)

theorem chiralBulkNegProjector_def (x y : A ⊕ B) :
    chiralBulkNegProjector hT x y =
      ∑ k : B, chiralBulkNegWave hT k x * star (chiralBulkNegWave hT k y) := (rfl)

@[simp] theorem star_chiralBulkPosProjector (x y : A ⊕ B) :
    star (chiralBulkPosProjector hT x y) = chiralBulkPosProjector hT y x := by
  rw [chiralBulkPosProjector_def, chiralBulkPosProjector_def, star_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul', star_star, mul_comm]

@[simp] theorem star_chiralBulkNegProjector (x y : A ⊕ B) :
    star (chiralBulkNegProjector hT x y) = chiralBulkNegProjector hT y x := by
  rw [chiralBulkNegProjector_def, chiralBulkNegProjector_def, star_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul', star_star, mul_comm]

@[simp] theorem chiralBulkNegProjector_inl_inl (a a' : A) :
    chiralBulkNegProjector hT (Sum.inl a) (Sum.inl a') =
      chiralBulkPosProjector hT (Sum.inl a) (Sum.inl a') := by
  rw [chiralBulkNegProjector_def, chiralBulkPosProjector_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [chiralBulkNegWave_inl, chiralBulkNegWave_inl, star_neg, neg_mul_neg]

@[simp] theorem chiralBulkNegProjector_inr_inr (b b' : B) :
    chiralBulkNegProjector hT (Sum.inr b) (Sum.inr b') =
      chiralBulkPosProjector hT (Sum.inr b) (Sum.inr b') := by
  rw [chiralBulkNegProjector_def, chiralBulkPosProjector_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [chiralBulkNegWave_inr, chiralBulkNegWave_inr]

@[simp] theorem chiralBulkNegProjector_inl_inr (a : A) (b : B) :
    chiralBulkNegProjector hT (Sum.inl a) (Sum.inr b) =
      -chiralBulkPosProjector hT (Sum.inl a) (Sum.inr b) := by
  rw [chiralBulkNegProjector_def, chiralBulkPosProjector_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [chiralBulkNegWave_inl, chiralBulkNegWave_inr, neg_mul]

@[simp] theorem chiralBulkNegProjector_inr_inl (b : B) (a : A) :
    chiralBulkNegProjector hT (Sum.inr b) (Sum.inl a) =
      -chiralBulkPosProjector hT (Sum.inr b) (Sum.inl a) := by
  rw [chiralBulkNegProjector_def, chiralBulkPosProjector_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [chiralBulkNegWave_inr, chiralBulkNegWave_inl, star_neg, mul_neg]

theorem chiralBulkPosProjector_inl_inl (a a' : A) :
    chiralBulkPosProjector hT (Sum.inl a) (Sum.inl a') =
      (2 : ℂ)⁻¹ * ((by classical exact if a = a' then 1 else 0) -
        chiralEdgeProjector hT a a') := by
  classical
  have h := sum_chiralWave_inl_mul_star hT a a'
  have hsum : (∑ k : B, (chiralBulkPosWave hT k (Sum.inl a) *
      star (chiralBulkPosWave hT k (Sum.inl a')) +
      chiralBulkNegWave hT k (Sum.inl a) * star (chiralBulkNegWave hT k (Sum.inl a')))) =
      2 * chiralBulkPosProjector hT (Sum.inl a) (Sum.inl a') := by
    rw [Finset.sum_add_distrib, ← chiralBulkPosProjector_def, ← chiralBulkNegProjector_def,
      chiralBulkNegProjector_inl_inl, two_mul]
  rw [hsum] at h
  linear_combination h / 2

theorem chiralBulkPosProjector_inr_inr (b b' : B) :
    chiralBulkPosProjector hT (Sum.inr b) (Sum.inr b') =
      (2 : ℂ)⁻¹ * (by classical exact if b = b' then 1 else 0) := by
  classical
  have h := sum_chiralBulkWave_inr_mul_star hT b b'
  have hsum : (∑ k : B, (chiralBulkPosWave hT k (Sum.inr b) *
      star (chiralBulkPosWave hT k (Sum.inr b')) +
      chiralBulkNegWave hT k (Sum.inr b) * star (chiralBulkNegWave hT k (Sum.inr b')))) =
      2 * chiralBulkPosProjector hT (Sum.inr b) (Sum.inr b') := by
    rw [Finset.sum_add_distrib, ← chiralBulkPosProjector_def, ← chiralBulkNegProjector_def,
      chiralBulkNegProjector_inr_inr, two_mul]
  rw [hsum] at h
  linear_combination h / 2

/-- Edge-mode annihilation field `ψ_σ^{(0)}(a)` acting directly on
`SpinFermionFock (ChiralEdgeIndex hT)`. -/
noncomputable def chiralEdgeFieldAnnih (σ : Fin 2) (a : A) :
    Module.End ℂ (SpinFermionFock (ChiralEdgeIndex hT)) :=
  ∑ ℓ : ChiralEdgeIndex hT, chiralEdgeZeroWave hT ℓ (Sum.inl a) • fermionAnnih σ ℓ

/-- Edge-mode creation field `ψ_σ^{(0)†}(a)` acting directly on
`SpinFermionFock (ChiralEdgeIndex hT)`. -/
noncomputable def chiralEdgeFieldCreate (σ : Fin 2) (a : A) :
    Module.End ℂ (SpinFermionFock (ChiralEdgeIndex hT)) :=
  ∑ ℓ : ChiralEdgeIndex hT, star (chiralEdgeZeroWave hT ℓ (Sum.inl a)) • fermionCreate σ ℓ

theorem chiralEdgeFieldAnnih_def (σ : Fin 2) (a : A) :
    chiralEdgeFieldAnnih hT σ a =
      ∑ ℓ : ChiralEdgeIndex hT, chiralEdgeZeroWave hT ℓ (Sum.inl a) • fermionAnnih σ ℓ := (rfl)

theorem chiralEdgeFieldCreate_def (σ : Fin 2) (a : A) :
    chiralEdgeFieldCreate hT σ a =
      ∑ ℓ : ChiralEdgeIndex hT,
        star (chiralEdgeZeroWave hT ℓ (Sum.inl a)) • fermionCreate σ ℓ := (rfl)

@[simp] theorem adjoint_chiralEdgeFieldAnnih (σ : Fin 2) (a : A) :
    LinearMap.adjoint (chiralEdgeFieldAnnih hT σ a) = chiralEdgeFieldCreate hT σ a := by
  rw [chiralEdgeFieldAnnih_def, chiralEdgeFieldCreate_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_smulₛₗ, adjoint_fermionAnnih, RCLike.star_def]

@[simp] theorem adjoint_chiralEdgeFieldCreate (σ : Fin 2) (a : A) :
    LinearMap.adjoint (chiralEdgeFieldCreate hT σ a) = chiralEdgeFieldAnnih hT σ a := by
  rw [← adjoint_chiralEdgeFieldAnnih, LinearMap.adjoint_adjoint]

@[simp] theorem edgeFieldAnnih_inl_gammaStateEmbed (σ : Fin 2) (a : A)
    (γ : SpinFermionFock (ChiralEdgeIndex hT)) :
    edgeFieldAnnih hT σ (Sum.inl a) (gammaStateEmbed hT γ) =
      gammaStateEmbed hT (chiralEdgeFieldAnnih hT σ a γ) := by
  rw [edgeFieldAnnih_def, chiralEdgeFieldAnnih_def, LinearMap.sum_apply, LinearMap.sum_apply,
    map_sum]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, edgeZeroAnnih_gammaStateEmbed]

@[simp] theorem edgeFieldCreate_inl_gammaStateEmbed (σ : Fin 2) (a : A)
    (γ : SpinFermionFock (ChiralEdgeIndex hT)) :
    edgeFieldCreate hT σ (Sum.inl a) (gammaStateEmbed hT γ) =
      gammaStateEmbed hT (chiralEdgeFieldCreate hT σ a γ) := by
  rw [edgeFieldCreate_def, chiralEdgeFieldCreate_def, LinearMap.sum_apply, LinearMap.sum_apply,
    map_sum]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, edgeZeroCreate_gammaStateEmbed]

/-- Edge-field anticommutation relation `(\ref{anticom})`:
`{ψ_σ^{(0)†}(a), ψ_ρ^{(0)}(a')} = δ_{σρ} P(a', a)`. -/
theorem chiralEdgeFieldCreate_chiralEdgeFieldAnnih_add (σ ρ : Fin 2) (a a' : A)
    (γ : SpinFermionFock (ChiralEdgeIndex hT)) :
    chiralEdgeFieldCreate hT σ a (chiralEdgeFieldAnnih hT ρ a' γ) +
        chiralEdgeFieldAnnih hT ρ a' (chiralEdgeFieldCreate hT σ a γ) =
      (if σ = ρ then chiralEdgeProjector hT a' a else 0) • γ := by
  simp only [chiralEdgeFieldCreate_def, chiralEdgeFieldAnnih_def, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  conv_lhs => lhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]; simp_rw [← Finset.sum_add_distrib]
  have hterm (ℓ ℓ' : ChiralEdgeIndex hT) :
      (chiralEdgeZeroWave hT ℓ' (Sum.inl a') * star (chiralEdgeZeroWave hT ℓ (Sum.inl a))) •
          fermionCreate σ ℓ (fermionAnnih ρ ℓ' γ) +
        (star (chiralEdgeZeroWave hT ℓ (Sum.inl a)) * chiralEdgeZeroWave hT ℓ' (Sum.inl a')) •
          fermionAnnih ρ ℓ' (fermionCreate σ ℓ γ) =
      (chiralEdgeZeroWave hT ℓ' (Sum.inl a') * star (chiralEdgeZeroWave hT ℓ (Sum.inl a))) •
        (if ρ = σ ∧ ℓ' = ℓ then γ else 0) := by
    rw [mul_comm (star (chiralEdgeZeroWave hT ℓ (Sum.inl a))), ← smul_add,
      add_comm (fermionCreate _ _ _), fermionAnnih_fermionCreate_add]
    congr 1; split_ifs <;> rfl
  simp_rw [hterm]; by_cases hσρ : σ = ρ
  · subst hσρ; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, chiralEdgeProjector_def,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun ℓ _ ↦ (Finset.sum_eq_single ℓ ?_ ?_).trans (by simp)
    · intro ℓ' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ ℓ) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσρ, zero_smul]
    exact Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun ℓ' _ ↦ by simp [Ne.symm hσρ]

/-- Offset edge charge density operator `ρ^{(0)}(a) = ∑_σ ψ_σ^{(0)†}(a) ψ_σ^{(0)}(a) - P(a, a)`
(`(\ref{density})`) acting on `SpinFermionFock (ChiralEdgeIndex hT)`. -/
noncomputable def chiralEdgeSiteDensity (a : A) :
    Module.End ℂ (SpinFermionFock (ChiralEdgeIndex hT)) :=
  (∑ σ : Fin 2, chiralEdgeFieldCreate hT σ a ∘ₗ chiralEdgeFieldAnnih hT σ a) -
    chiralEdgeProjector hT a a • 1

theorem chiralEdgeSiteDensity_def (a : A) :
    chiralEdgeSiteDensity hT a =
      (∑ σ : Fin 2, chiralEdgeFieldCreate hT σ a ∘ₗ chiralEdgeFieldAnnih hT σ a) -
        chiralEdgeProjector hT a a • 1 := (rfl)

@[simp] theorem chiralEdgeSiteDensity_apply (a : A) (γ : SpinFermionFock (ChiralEdgeIndex hT)) :
    chiralEdgeSiteDensity hT a γ =
      (∑ σ : Fin 2, chiralEdgeFieldCreate hT σ a (chiralEdgeFieldAnnih hT σ a γ)) -
        chiralEdgeProjector hT a a • γ := by
  rw [chiralEdgeSiteDensity_def, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, one_apply_eq_self]; rfl

theorem chiralEdgeSiteDensity_eq_sum_modes (a : A) :
    chiralEdgeSiteDensity hT a =
      ∑ ℓ : ChiralEdgeIndex hT, ∑ ℓ' : ChiralEdgeIndex hT,
        (star (chiralEdgeZeroWave hT ℓ (Sum.inl a)) * chiralEdgeZeroWave hT ℓ' (Sum.inl a)) •
          (if ℓ = ℓ' then siteChargeDensity ℓ else spinHopping ℓ ℓ') := by
  ext γ; rw [chiralEdgeSiteDensity_apply, LinearMap.sum_apply]
  simp_rw [LinearMap.sum_apply, LinearMap.smul_apply]
  have hquad : (∑ σ : Fin 2, chiralEdgeFieldCreate hT σ a (chiralEdgeFieldAnnih hT σ a γ)) =
      ∑ ℓ : ChiralEdgeIndex hT, ∑ ℓ' : ChiralEdgeIndex hT,
        (star (chiralEdgeZeroWave hT ℓ (Sum.inl a)) * chiralEdgeZeroWave hT ℓ' (Sum.inl a)) •
          spinHopping ℓ ℓ' γ := by
    trans ∑ σ : Fin 2, ∑ ℓ : ChiralEdgeIndex hT, ∑ ℓ' : ChiralEdgeIndex hT,
        (star (chiralEdgeZeroWave hT ℓ (Sum.inl a)) * chiralEdgeZeroWave hT ℓ' (Sum.inl a)) •
          fermionCreate σ ℓ (fermionAnnih σ ℓ' γ)
    · refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [chiralEdgeFieldCreate_def, chiralEdgeFieldAnnih_def, LinearMap.sum_apply,
        LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun ℓ' _ ↦ by rw [mul_comm]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun ℓ' _ ↦ by rw [← Finset.smul_sum, spinHopping_apply])
  have hproj : chiralEdgeProjector hT a a • γ =
      ∑ ℓ : ChiralEdgeIndex hT, ∑ ℓ' : ChiralEdgeIndex hT,
        (star (chiralEdgeZeroWave hT ℓ (Sum.inl a)) * chiralEdgeZeroWave hT ℓ' (Sum.inl a)) •
          (if ℓ = ℓ' then γ else 0) := by
    rw [chiralEdgeProjector_def, Finset.sum_smul]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.sum_eq_single ℓ]; · simp [mul_comm]
    · intro ℓ' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ ℓ) h
  rw [hquad, hproj, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
  rw [← smul_sub]; congr 1; by_cases h : ℓ = ℓ'
  · subst h; simp [siteChargeDensity_apply, siteElectronNumber_eq_spinHopping]
  · simp [h]

@[simp] theorem adjoint_chiralEdgeSiteDensity (a : A) :
    LinearMap.adjoint (chiralEdgeSiteDensity hT a) = chiralEdgeSiteDensity hT a := by
  rw [chiralEdgeSiteDensity_eq_sum_modes, map_sum]; simp_rw [map_sum, map_smulₛₗ]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun ℓ' _ ↦ ?_
  rw [show (starRingEnd ℂ) (star (chiralEdgeZeroWave hT ℓ' (Sum.inl a)) *
        chiralEdgeZeroWave hT ℓ (Sum.inl a)) =
      star (chiralEdgeZeroWave hT ℓ (Sum.inl a)) * chiralEdgeZeroWave hT ℓ' (Sum.inl a) by
    rw [RCLike.star_def, map_mul, starRingEnd_self_apply, mul_comm]]
  congr 1; by_cases h : ℓ' = ℓ
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Every half-filled `𝔰𝔲(N)`-singlet state in `SpinFermionFock (ChiralEdgeIndex hT)` is
annihilated by `chiralEdgeSiteDensity hT a` for every `a : A`. -/
theorem chiralEdgeSiteDensity_eq_zero_of_mem_suNSingletSubspace
    {γ : SpinFermionFock (ChiralEdgeIndex hT)}
    (hγ : γ ∈ suNSingletSubspace (ChiralEdgeIndex hT)) (a : A) :
    chiralEdgeSiteDensity hT a γ = 0 := by
  obtain ⟨hoff, hdiag⟩ := mem_suNSingletSubspace_iff_siteChargeDensity_eq_zero.mp hγ
  rw [chiralEdgeSiteDensity_eq_sum_modes, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun ℓ _ ↦ (LinearMap.sum_apply _ _ _).trans <|
    Finset.sum_eq_zero fun ℓ' _ ↦ ?_
  rw [LinearMap.smul_apply]; by_cases h : ℓ = ℓ'
  · subst h; simp [hdiag ℓ]
  · simp [h, hoff ℓ ℓ' h]

/-- Projected edge interaction Hamiltonian `h_int = (1/2) ∑_{a,a'} V(a,a') ρ^{(0)}(a) ρ^{(0)}(a')`
(`(\ref{int3})`) on `SpinFermionFock (ChiralEdgeIndex hT)`. -/
noncomputable def projectedEdgeInteractionHam (V : A ⊕ B → A ⊕ B → ℝ) :
    Module.End ℂ (SpinFermionFock (ChiralEdgeIndex hT)) :=
  (2 : ℂ)⁻¹ • ∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) •
    (chiralEdgeSiteDensity hT a ∘ₗ chiralEdgeSiteDensity hT a')

theorem projectedEdgeInteractionHam_def (V : A ⊕ B → A ⊕ B → ℝ) :
    projectedEdgeInteractionHam hT V =
      (2 : ℂ)⁻¹ • ∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) •
        (chiralEdgeSiteDensity hT a ∘ₗ chiralEdgeSiteDensity hT a') := (rfl)

theorem adjoint_projectedEdgeInteractionHam {V : A ⊕ B → A ⊕ B → ℝ}
    (hV : ∀ a a', V (Sum.inl a) (Sum.inl a') = V (Sum.inl a') (Sum.inl a)) :
    LinearMap.adjoint (projectedEdgeInteractionHam hT V) = projectedEdgeInteractionHam hT V := by
  have h2 : starRingEnd ℂ (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by rw [map_inv₀, map_ofNat]
  rw [projectedEdgeInteractionHam_def, map_smulₛₗ, h2]; congr 1; rw [map_sum]
  have hinner (a : A) :
      LinearMap.adjoint (∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) •
          (chiralEdgeSiteDensity hT a ∘ₗ chiralEdgeSiteDensity hT a')) =
        ∑ a' : A, (V (Sum.inl a') (Sum.inl a) : ℂ) •
          (chiralEdgeSiteDensity hT a' ∘ₗ chiralEdgeSiteDensity hT a) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [map_smulₛₗ, Complex.conj_ofReal, LinearMap.adjoint_comp,
      adjoint_chiralEdgeSiteDensity, adjoint_chiralEdgeSiteDensity, hV a a']
  simp_rw [hinner]; exact Finset.sum_comm

theorem inner_projectedEdgeInteractionHam (V : A ⊕ B → A ⊕ B → ℝ)
    (γ γ' : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪γ, projectedEdgeInteractionHam hT V γ'⟫_ℂ =
      (2 : ℂ)⁻¹ * ∑ a : A, ∑ a' : A, (V (Sum.inl a) (Sum.inl a') : ℂ) *
        ⟪chiralEdgeSiteDensity hT a γ, chiralEdgeSiteDensity hT a' γ'⟫_ℂ := by
  rw [projectedEdgeInteractionHam_def, LinearMap.smul_apply, inner_smul_right]; congr 1
  rw [LinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [LinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, inner_smul_right,
    ← LinearMap.adjoint_inner_left, adjoint_chiralEdgeSiteDensity]

/-- First-order bulk energy correction `E^{(1)}` (`(\ref{E1})`):
$$E^{(1)} = -2 \sum_{a,b} V(a,b) \|P_+(a,b)\|^2 - \frac{1}{4} \sum_{a,a'} V(a,a') \|P(a,a')\|^2
+ \frac{1}{4} \sum_x V(x,x).$$ -/
noncomputable def bulkEnergyShiftE1 (V : A ⊕ B → A ⊕ B → ℝ) : ℝ :=
  -2 * ∑ a : A, ∑ b : B,
      V (Sum.inl a) (Sum.inr b) * ‖chiralBulkPosProjector hT (Sum.inl a) (Sum.inr b)‖ ^ 2 -
    (1 / 4 : ℝ) * ∑ a : A, ∑ a' : A,
      V (Sum.inl a) (Sum.inl a') * ‖chiralEdgeProjector hT a a'‖ ^ 2 +
    (1 / 4 : ℝ) * ∑ x : A ⊕ B, V x x

theorem bulkEnergyShiftE1_def (V : A ⊕ B → A ⊕ B → ℝ) :
    bulkEnergyShiftE1 hT V =
      -2 * ∑ a : A, ∑ b : B,
          V (Sum.inl a) (Sum.inr b) * ‖chiralBulkPosProjector hT (Sum.inl a) (Sum.inr b)‖ ^ 2 -
        (1 / 4 : ℝ) * ∑ a : A, ∑ a' : A,
          V (Sum.inl a) (Sum.inl a') * ‖chiralEdgeProjector hT a a'‖ ^ 2 +
        (1 / 4 : ℝ) * ∑ x : A ⊕ B, V x x := (rfl)

end BulkProjectorsAndEdgeFields

/-! ### 2. Bulk-Vacuum Contractions on `gammaStateEmbed hT` -/

section BulkContractions

variable {A B : Type*} [Fintype A] [Fintype B] {T : Matrix B A ℂ}
variable (hT : Function.Injective T.conjTranspose.mulVecLin)

private lemma inner_gammaStateEmbed_bulkPosCreate (σ : Fin 2) (k : B)
    (u' : SpinFermionFock (ChiralEdgeIndex hT)) (w : SpinFermionFock (A ⊕ B)) :
    ⟪gammaStateEmbed hT u', bulkPosCreate hT σ k w⟫_ℂ = 0 := by
  rw [← LinearMap.adjoint_inner_left, adjoint_bulkPosCreate, bulkPosAnnih_gammaStateEmbed,
    inner_zero_left]

private lemma inner_gammaStateEmbed_bulkHoleCreate (σ : Fin 2) (k : B)
    (u' : SpinFermionFock (ChiralEdgeIndex hT)) (w : SpinFermionFock (A ⊕ B)) :
    ⟪gammaStateEmbed hT u', bulkHoleCreate hT σ k w⟫_ℂ = 0 := by
  rw [← LinearMap.adjoint_inner_left, adjoint_bulkHoleCreate, bulkHoleAnnih_gammaStateEmbed,
    inner_zero_left]

/-- Action of `bulkFieldAnnih` on `gammaStateEmbed hT` creates only negative-energy hole states. -/
theorem bulkFieldAnnih_gammaStateEmbed (σ : Fin 2) (x : A ⊕ B)
    (u : SpinFermionFock (ChiralEdgeIndex hT)) :
    bulkFieldAnnih hT σ x (gammaStateEmbed hT u) =
      ∑ k : B, chiralBulkNegWave hT k x • bulkHoleCreate hT σ k (gammaStateEmbed hT u) := by
  rw [bulkFieldAnnih_def, LinearMap.add_apply, LinearMap.sum_apply]
  have h0 : (∑ k : B, (chiralBulkPosWave hT k x • bulkPosAnnih hT σ k) (gammaStateEmbed hT u)) =
      0 := Finset.sum_eq_zero fun k _ ↦ by
    rw [LinearMap.smul_apply, bulkPosAnnih_gammaStateEmbed, smul_zero]
  rw [h0, zero_add, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Action of `bulkFieldCreate` on `gammaStateEmbed hT` creates only positive-energy particle
states. -/
theorem bulkFieldCreate_gammaStateEmbed (σ : Fin 2) (x : A ⊕ B)
    (u : SpinFermionFock (ChiralEdgeIndex hT)) :
    bulkFieldCreate hT σ x (gammaStateEmbed hT u) =
      ∑ k : B, star (chiralBulkPosWave hT k x) •
        bulkPosCreate hT σ k (gammaStateEmbed hT u) := by
  rw [bulkFieldCreate_def, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  have h0 : (∑ k : B, (star (chiralBulkNegWave hT k x) • bulkHoleAnnih hT σ k)
      (gammaStateEmbed hT u)) = 0 := Finset.sum_eq_zero fun k _ ↦ by
    rw [LinearMap.smul_apply, bulkHoleAnnih_gammaStateEmbed, smul_zero]
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Vanishing of a single `bulkFieldAnnih` operator inside `gammaStateEmbed hT` matrix elements. -/
theorem inner_gammaStateEmbed_bulkFieldAnnih (σ : Fin 2) (x : A ⊕ B)
    (u' u : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT u', bulkFieldAnnih hT σ x (gammaStateEmbed hT u)⟫_ℂ = 0 := by
  rw [bulkFieldAnnih_gammaStateEmbed, inner_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [inner_smul_right, inner_gammaStateEmbed_bulkHoleCreate, mul_zero]

/-- Vanishing of a single `bulkFieldCreate` operator inside `gammaStateEmbed hT` matrix elements. -/
theorem inner_gammaStateEmbed_bulkFieldCreate (σ : Fin 2) (x : A ⊕ B)
    (u' u : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT u', bulkFieldCreate hT σ x (gammaStateEmbed hT u)⟫_ℂ = 0 := by
  rw [bulkFieldCreate_gammaStateEmbed, inner_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [inner_smul_right, inner_gammaStateEmbed_bulkPosCreate, mul_zero]

private lemma bulkPosAnnih_bulkPosCreate_gammaStateEmbed (σ ρ : Fin 2) (k k' : B)
    (u : SpinFermionFock (ChiralEdgeIndex hT)) :
    bulkPosAnnih hT σ k (bulkPosCreate hT ρ k' (gammaStateEmbed hT u)) =
      (by classical exact if σ = ρ ∧ k = k' then (1 : ℂ) else 0) • gammaStateEmbed hT u := by
  classical
  have hcar := LinearMap.congr_fun (bulkPosAnnih_comp_bulkPosCreate_add hT σ ρ k k')
    (gammaStateEmbed hT u)
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    bulkPosAnnih_gammaStateEmbed, map_zero, add_zero] at hcar
  rw [hcar]; split_ifs <;> simp [one_apply_eq_self]

private lemma bulkHoleAnnih_bulkHoleCreate_gammaStateEmbed (σ ρ : Fin 2) (k k' : B)
    (u : SpinFermionFock (ChiralEdgeIndex hT)) :
    bulkHoleAnnih hT σ k (bulkHoleCreate hT ρ k' (gammaStateEmbed hT u)) =
      (by classical exact if σ = ρ ∧ k = k' then (1 : ℂ) else 0) • gammaStateEmbed hT u := by
  classical
  have hcar := LinearMap.congr_fun (bulkHoleAnnih_comp_bulkHoleCreate_add hT σ ρ k k')
    (gammaStateEmbed hT u)
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    bulkHoleAnnih_gammaStateEmbed, map_zero, add_zero] at hcar
  rw [hcar]; split_ifs <;> simp [one_apply_eq_self]

private lemma bulkHoleCreate_comp_bulkPosCreate (σ ρ : Fin 2) (k k' : B)
    (w : SpinFermionFock (A ⊕ B)) :
    bulkHoleCreate hT σ k (bulkPosCreate hT ρ k' w) =
      -bulkPosCreate hT ρ k' (bulkHoleCreate hT σ k w) := by
  have hcar := LinearMap.congr_fun (bulkPosCreate_comp_bulkHoleCreate_add hT ρ σ k' k) w
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply]
    at hcar
  exact eq_neg_of_add_eq_zero_right hcar

private lemma bulkPosAnnih_bulkHoleCreate_gammaStateEmbed (σ ρ : Fin 2) (k k' : B)
    (u : SpinFermionFock (ChiralEdgeIndex hT)) :
    bulkPosAnnih hT σ k (bulkHoleCreate hT ρ k' (gammaStateEmbed hT u)) = 0 := by
  have hcar := LinearMap.congr_fun (bulkPosAnnih_comp_bulkHoleCreate_add hT σ ρ k k')
    (gammaStateEmbed hT u)
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    bulkPosAnnih_gammaStateEmbed, map_zero, add_zero] at hcar
  exact hcar

private lemma bulkHoleAnnih_bulkPosCreate_gammaStateEmbed (σ ρ : Fin 2) (k k' : B)
    (u : SpinFermionFock (ChiralEdgeIndex hT)) :
    bulkHoleAnnih hT σ k (bulkPosCreate hT ρ k' (gammaStateEmbed hT u)) = 0 := by
  have hcar := LinearMap.congr_fun (bulkPosCreate_comp_bulkHoleAnnih_add hT ρ σ k' k)
    (gammaStateEmbed hT u)
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    bulkHoleAnnih_gammaStateEmbed, map_zero, zero_add] at hcar
  exact hcar

private lemma inner_bulkFieldAnnih_bulkPosCreate (σ ρ : Fin 2) (x : A ⊕ B) (k₂ : B)
    (u' : SpinFermionFock (ChiralEdgeIndex hT)) (w : SpinFermionFock (A ⊕ B)) :
    ⟪bulkFieldAnnih hT σ x (gammaStateEmbed hT u'), bulkPosCreate hT ρ k₂ w⟫_ℂ = 0 := by
  rw [← LinearMap.adjoint_inner_left, adjoint_bulkPosCreate, bulkFieldAnnih_gammaStateEmbed,
    map_sum, sum_inner]
  exact Finset.sum_eq_zero fun k₄ _ ↦ by
    rw [map_smul, bulkPosAnnih_bulkHoleCreate_gammaStateEmbed, smul_zero, inner_zero_left]

/-- Vanishing of `bulkFieldAnnih` on a single hole excitation over `gammaStateEmbed hT`. -/
theorem inner_gammaStateEmbed_bulkFieldAnnih_bulkHoleCreate (σ ρ : Fin 2) (x : A ⊕ B)
    (k : B) (u' u : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT u',
        bulkFieldAnnih hT σ x (bulkHoleCreate hT ρ k (gammaStateEmbed hT u))⟫_ℂ = 0 := by
  rw [bulkFieldAnnih_def, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply,
    inner_add_right]
  have h1 : ⟪gammaStateEmbed hT u', ∑ k' : B, (chiralBulkPosWave hT k' x • bulkPosAnnih hT σ k')
      (bulkHoleCreate hT ρ k (gammaStateEmbed hT u))⟫_ℂ = 0 := by
    rw [inner_sum]; exact Finset.sum_eq_zero fun k' _ ↦ by
      rw [LinearMap.smul_apply, bulkPosAnnih_bulkHoleCreate_gammaStateEmbed, smul_zero,
        inner_zero_right]
  have h2 : ⟪gammaStateEmbed hT u', ∑ k' : B, (chiralBulkNegWave hT k' x • bulkHoleCreate hT σ k')
      (bulkHoleCreate hT ρ k (gammaStateEmbed hT u))⟫_ℂ = 0 := by
    rw [inner_sum]; exact Finset.sum_eq_zero fun k' _ ↦ by
      rw [LinearMap.smul_apply, inner_smul_right, inner_gammaStateEmbed_bulkHoleCreate, mul_zero]
  rw [h1, h2, add_zero]

/-- Vanishing of `bulkFieldCreate` on a single particle excitation over `gammaStateEmbed hT`. -/
theorem inner_gammaStateEmbed_bulkFieldCreate_bulkPosCreate (σ ρ : Fin 2) (x : A ⊕ B)
    (k : B) (u' u : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT u',
        bulkFieldCreate hT σ x (bulkPosCreate hT ρ k (gammaStateEmbed hT u))⟫_ℂ = 0 := by
  rw [bulkFieldCreate_def, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply,
    inner_add_right]
  have h1 : ⟪gammaStateEmbed hT u', ∑ k' : B,
      (star (chiralBulkPosWave hT k' x) • bulkPosCreate hT σ k')
        (bulkPosCreate hT ρ k (gammaStateEmbed hT u))⟫_ℂ = 0 := by
    rw [inner_sum]; exact Finset.sum_eq_zero fun k' _ ↦ by
      rw [LinearMap.smul_apply, inner_smul_right, inner_gammaStateEmbed_bulkPosCreate, mul_zero]
  have h2 : ⟪gammaStateEmbed hT u', ∑ k' : B,
      (star (chiralBulkNegWave hT k' x) • bulkHoleAnnih hT σ k')
        (bulkPosCreate hT ρ k (gammaStateEmbed hT u))⟫_ℂ = 0 := by
    rw [inner_sum]; exact Finset.sum_eq_zero fun k' _ ↦ by
      rw [LinearMap.smul_apply, bulkHoleAnnih_bulkPosCreate_gammaStateEmbed, smul_zero,
        inner_zero_right]
  rw [h1, h2, add_zero]

private lemma inner_gammaStateEmbed_bulkFieldAnnih_bulkFieldCreate (σ ρ : Fin 2) (x y : A ⊕ B)
    (u' u : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT u',
        bulkFieldAnnih hT σ x (bulkFieldCreate hT ρ y (gammaStateEmbed hT u))⟫_ℂ =
      (if σ = ρ then chiralBulkPosProjector hT x y else 0) * ⟪u', u⟫_ℂ := by
  classical
  rw [bulkFieldCreate_gammaStateEmbed, map_sum, inner_sum]
  have hterm (k' : B) :
      ⟪gammaStateEmbed hT u', bulkFieldAnnih hT σ x
        (star (chiralBulkPosWave hT k' y) • bulkPosCreate hT ρ k' (gammaStateEmbed hT u))⟫_ℂ =
      (if σ = ρ then chiralBulkPosWave hT k' x * star (chiralBulkPosWave hT k' y) else 0) *
        ⟪u', u⟫_ℂ := by
    rw [map_smul, inner_smul_right, bulkFieldAnnih_def, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.sum_apply, inner_add_right]
    have h1 : ⟪gammaStateEmbed hT u', ∑ k : B, (chiralBulkPosWave hT k x • bulkPosAnnih hT σ k)
        (bulkPosCreate hT ρ k' (gammaStateEmbed hT u))⟫_ℂ =
        (if σ = ρ then chiralBulkPosWave hT k' x else 0) * ⟪u', u⟫_ℂ := by
      rw [inner_sum, Finset.sum_eq_single k']
      · rw [LinearMap.smul_apply, bulkPosAnnih_bulkPosCreate_gammaStateEmbed, smul_smul,
          inner_smul_right, (gammaStateEmbed hT).inner_map_map]
        by_cases hσ : σ = ρ <;> simp [hσ]
      · intro k _ hne; rw [LinearMap.smul_apply, bulkPosAnnih_bulkPosCreate_gammaStateEmbed,
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne, zero_smul, smul_zero, inner_zero_right]
      · intro hk; exact (hk (Finset.mem_univ k')).elim
    have h2 : ⟪gammaStateEmbed hT u', ∑ k : B, (chiralBulkNegWave hT k x • bulkHoleCreate hT σ k)
        (bulkPosCreate hT ρ k' (gammaStateEmbed hT u))⟫_ℂ = 0 := by
      rw [inner_sum]; exact Finset.sum_eq_zero fun k _ ↦ by
        rw [LinearMap.smul_apply, inner_smul_right, inner_gammaStateEmbed_bulkHoleCreate, mul_zero]
    rw [h1, h2, add_zero, ← mul_assoc]; congr 1
    by_cases hσ : σ = ρ <;> simp [hσ, mul_comm]
  simp_rw [hterm, ← Finset.sum_mul]; congr 1
  by_cases hσ : σ = ρ <;> simp [hσ, chiralBulkPosProjector_def]

private lemma inner_gammaStateEmbed_bulkFieldCreate_bulkFieldAnnih (σ ρ : Fin 2) (x y : A ⊕ B)
    (u' u : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT u',
        bulkFieldCreate hT σ x (bulkFieldAnnih hT ρ y (gammaStateEmbed hT u))⟫_ℂ =
      (if σ = ρ then chiralBulkNegProjector hT y x else 0) * ⟪u', u⟫_ℂ := by
  classical
  rw [← LinearMap.adjoint_inner_left, adjoint_bulkFieldCreate,
    bulkFieldAnnih_gammaStateEmbed, bulkFieldAnnih_gammaStateEmbed, sum_inner]
  have hterm (k : B) :
      ⟪chiralBulkNegWave hT k x • bulkHoleCreate hT σ k (gammaStateEmbed hT u'),
        ∑ k' : B, chiralBulkNegWave hT k' y • bulkHoleCreate hT ρ k' (gammaStateEmbed hT u)⟫_ℂ =
      (if σ = ρ then chiralBulkNegWave hT k y * star (chiralBulkNegWave hT k x) else 0) *
        ⟪u', u⟫_ℂ := by
    rw [inner_sum, Finset.sum_eq_single k]
    · rw [inner_smul_left, inner_smul_right, ← LinearMap.adjoint_inner_left,
        adjoint_bulkHoleCreate, bulkHoleAnnih_bulkHoleCreate_gammaStateEmbed]
      by_cases hσ : σ = ρ
      · subst hσ; simp only [and_self, ↓reduceIte, one_smul, (gammaStateEmbed hT).inner_map_map,
          RCLike.star_def]
        ring
      · simp [hσ, Ne.symm hσ]
    · intro k' _ hne; rw [inner_smul_left, inner_smul_right, ← LinearMap.adjoint_inner_left,
        adjoint_bulkHoleCreate, bulkHoleAnnih_bulkHoleCreate_gammaStateEmbed,
        ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne, zero_smul, inner_zero_left,
        mul_zero, mul_zero]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  simp_rw [hterm, ← Finset.sum_mul]; congr 1
  by_cases hσ : σ = ρ
  · subst hσ; simp [chiralBulkNegProjector_def]
  · simp [hσ]

/-- Bulk contraction `(\ref{id1})` on the $B$ sublattice inside `gammaStateEmbed hT`
matrix elements. -/
theorem inner_gammaStateEmbed_bulkDensity_inr (b : B)
    (u' u : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT u',
        ((∑ σ : Fin 2, bulkFieldCreate hT σ (Sum.inr b) ∘ₗ bulkFieldAnnih hT σ (Sum.inr b)) - 1)
          (gammaStateEmbed hT u)⟫_ℂ = 0 := by
  rw [LinearMap.sub_apply, LinearMap.sum_apply, one_apply_eq_self, inner_sub_right, inner_sum]
  simp_rw [LinearMap.comp_apply, inner_gammaStateEmbed_bulkFieldCreate_bulkFieldAnnih]
  rw [Fin.sum_univ_two, chiralBulkNegProjector_inr_inr, chiralBulkPosProjector_inr_inr,
    (gammaStateEmbed hT).inner_map_map]
  simp only [ite_true]
  ring

/-- Repaired bulk contraction `(\ref{id2})` on the $A$ sublattice inside `gammaStateEmbed hT`
matrix elements. -/
theorem inner_gammaStateEmbed_bulkDensity_inl (a : A)
    (u' u : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT u',
        ((∑ σ : Fin 2, bulkFieldCreate hT σ (Sum.inl a) ∘ₗ bulkFieldAnnih hT σ (Sum.inl a)) - 1)
          (gammaStateEmbed hT u)⟫_ℂ =
      -chiralEdgeProjector hT a a * ⟪u', u⟫_ℂ := by
  rw [LinearMap.sub_apply, LinearMap.sum_apply, one_apply_eq_self, inner_sub_right, inner_sum]
  simp_rw [LinearMap.comp_apply, inner_gammaStateEmbed_bulkFieldCreate_bulkFieldAnnih]
  rw [Fin.sum_univ_two, chiralBulkNegProjector_inl_inl, chiralBulkPosProjector_inl_inl,
    (gammaStateEmbed hT).inner_map_map]
  simp only [ite_true]
  ring

/-- Bulk contraction `(\ref{id3})` on the $A$ sublattice inside `gammaStateEmbed hT`
matrix elements. -/
theorem inner_gammaStateEmbed_bulkFieldAnnih_bulkFieldCreate_inl (σ ρ : Fin 2) (a a' : A)
    (u' u : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT u',
        bulkFieldAnnih hT σ (Sum.inl a)
          (bulkFieldCreate hT ρ (Sum.inl a') (gammaStateEmbed hT u))⟫_ℂ =
      (if σ = ρ then
        (2 : ℂ)⁻¹ * ((by classical exact if a = a' then 1 else 0) -
          chiralEdgeProjector hT a a') else 0) * ⟪u', u⟫_ℂ := by
  rw [inner_gammaStateEmbed_bulkFieldAnnih_bulkFieldCreate, chiralBulkPosProjector_inl_inl]

/-- Bulk contraction `(\ref{id4})` on the $A$ sublattice inside `gammaStateEmbed hT`
matrix elements. -/
theorem inner_gammaStateEmbed_bulkFieldCreate_bulkFieldAnnih_inl (σ ρ : Fin 2) (a a' : A)
    (u' u : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT u',
        bulkFieldCreate hT σ (Sum.inl a)
          (bulkFieldAnnih hT ρ (Sum.inl a') (gammaStateEmbed hT u))⟫_ℂ =
      (if σ = ρ then
        (2 : ℂ)⁻¹ * ((by classical exact if a = a' then 1 else 0) -
          chiralEdgeProjector hT a' a) else 0) * ⟪u', u⟫_ℂ := by
  rw [inner_gammaStateEmbed_bulkFieldCreate_bulkFieldAnnih, chiralBulkNegProjector_inl_inl,
    chiralBulkPosProjector_inl_inl]
  by_cases ha : a = a' <;> simp [ha, eq_comm]

private lemma inner_gammaStateEmbed_bulkFieldAnnih_bulkHoleCreate_bulkPosCreate
    (σ ρ τ : Fin 2) (x : A ⊕ B) (k₁ k₂ : B)
    (u' u : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT u', bulkFieldAnnih hT σ x
        (bulkPosCreate hT ρ k₂ (bulkHoleCreate hT τ k₁ (gammaStateEmbed hT u)))⟫_ℂ =
      (if σ = ρ then chiralBulkPosWave hT k₂ x else 0) *
        ⟪gammaStateEmbed hT u', bulkHoleCreate hT τ k₁ (gammaStateEmbed hT u)⟫_ℂ := by
  classical
  rw [bulkFieldAnnih_def, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply,
    inner_add_right]
  have h1 : ⟪gammaStateEmbed hT u', ∑ k : B, (chiralBulkPosWave hT k x • bulkPosAnnih hT σ k)
      (bulkPosCreate hT ρ k₂ (bulkHoleCreate hT τ k₁ (gammaStateEmbed hT u)))⟫_ℂ =
      (if σ = ρ then chiralBulkPosWave hT k₂ x else 0) *
        ⟪gammaStateEmbed hT u', bulkHoleCreate hT τ k₁ (gammaStateEmbed hT u)⟫_ℂ := by
    rw [inner_sum, Finset.sum_eq_single k₂]
    · rw [LinearMap.smul_apply]
      have hcar := LinearMap.congr_fun (bulkPosAnnih_comp_bulkPosCreate_add hT σ ρ k₂ k₂)
        (bulkHoleCreate hT τ k₁ (gammaStateEmbed hT u))
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        bulkPosAnnih_bulkHoleCreate_gammaStateEmbed, map_zero, add_zero] at hcar
      rw [hcar]; by_cases hσ : σ = ρ <;> simp [hσ, inner_smul_right]
    · intro k _ hne; rw [LinearMap.smul_apply]
      have hcar := LinearMap.congr_fun (bulkPosAnnih_comp_bulkPosCreate_add hT σ ρ k k₂)
        (bulkHoleCreate hT τ k₁ (gammaStateEmbed hT u))
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        bulkPosAnnih_bulkHoleCreate_gammaStateEmbed, map_zero, add_zero] at hcar
      rw [hcar, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne, LinearMap.zero_apply, smul_zero,
        inner_zero_right]
    · intro hk; exact (hk (Finset.mem_univ k₂)).elim
  have h2 : ⟪gammaStateEmbed hT u', ∑ k : B, (chiralBulkNegWave hT k x • bulkHoleCreate hT σ k)
      (bulkPosCreate hT ρ k₂ (bulkHoleCreate hT τ k₁ (gammaStateEmbed hT u)))⟫_ℂ = 0 := by
    rw [inner_sum]; exact Finset.sum_eq_zero fun k _ ↦ by
      rw [LinearMap.smul_apply, inner_smul_right, inner_gammaStateEmbed_bulkHoleCreate, mul_zero]
  rw [h1, h2, add_zero]

private lemma inner_gammaStateEmbed_bulkFieldCreate_bulkHoleCreate_bulkPosCreate
    (σ ρ τ : Fin 2) (x : A ⊕ B) (k₁ k₂ : B)
    (u' u : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT u', bulkFieldCreate hT σ x
        (bulkPosCreate hT ρ k₂ (bulkHoleCreate hT τ k₁ (gammaStateEmbed hT u)))⟫_ℂ =
      (if σ = τ then star (chiralBulkNegWave hT k₁ x) else 0) *
        ⟪gammaStateEmbed hT u', bulkPosCreate hT ρ k₂ (gammaStateEmbed hT u)⟫_ℂ := by
  classical
  rw [bulkFieldCreate_def, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply,
    inner_add_right]
  have h1 : ⟪gammaStateEmbed hT u', ∑ k : B,
      (star (chiralBulkPosWave hT k x) • bulkPosCreate hT σ k)
        (bulkPosCreate hT ρ k₂ (bulkHoleCreate hT τ k₁ (gammaStateEmbed hT u)))⟫_ℂ = 0 := by
    rw [inner_sum]; exact Finset.sum_eq_zero fun k _ ↦ by
      rw [LinearMap.smul_apply, inner_smul_right, inner_gammaStateEmbed_bulkPosCreate, mul_zero]
  have h2 : ⟪gammaStateEmbed hT u', ∑ k : B,
      (star (chiralBulkNegWave hT k x) • bulkHoleAnnih hT σ k)
        (bulkPosCreate hT ρ k₂ (bulkHoleCreate hT τ k₁ (gammaStateEmbed hT u)))⟫_ℂ =
      (if σ = τ then star (chiralBulkNegWave hT k₁ x) else 0) *
        ⟪gammaStateEmbed hT u', bulkPosCreate hT ρ k₂ (gammaStateEmbed hT u)⟫_ℂ := by
    rw [inner_sum, Finset.sum_eq_single k₁]
    · rw [LinearMap.smul_apply]
      have h1c := LinearMap.congr_fun (bulkPosCreate_comp_bulkHoleAnnih_add hT ρ σ k₂ k₁)
        (bulkHoleCreate hT τ k₁ (gammaStateEmbed hT u))
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.zero_apply] at h1c
      rw [eq_neg_of_add_eq_zero_right h1c, smul_neg, inner_neg_right,
        bulkHoleAnnih_bulkHoleCreate_gammaStateEmbed]
      by_cases hσ : σ = τ
      · simp only [hσ, and_self, ↓reduceIte, one_smul, inner_smul_right]
        rw [inner_gammaStateEmbed_bulkPosCreate]; ring
      · simp [hσ]
    · intro k _ hne; rw [LinearMap.smul_apply]
      have h1c := LinearMap.congr_fun (bulkPosCreate_comp_bulkHoleAnnih_add hT ρ σ k₂ k)
        (bulkHoleCreate hT τ k₁ (gammaStateEmbed hT u))
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.zero_apply] at h1c
      rw [eq_neg_of_add_eq_zero_right h1c, smul_neg, inner_neg_right,
        bulkHoleAnnih_bulkHoleCreate_gammaStateEmbed]
      simp [hne]
    · intro hk; exact (hk (Finset.mem_univ k₁)).elim
  rw [h1, h2, zero_add]

private lemma bulkFieldCreate_bulkFieldAnnih_gammaStateEmbed_expand (ρ : Fin 2) (y : A ⊕ B)
    (u : SpinFermionFock (ChiralEdgeIndex hT)) :
    bulkFieldCreate hT ρ y (bulkFieldAnnih hT ρ y (gammaStateEmbed hT u)) =
      chiralBulkNegProjector hT y y • gammaStateEmbed hT u +
        ∑ k₂ : B, ∑ k₁ : B, (star (chiralBulkPosWave hT k₂ y) * chiralBulkNegWave hT k₁ y) •
          bulkPosCreate hT ρ k₂ (bulkHoleCreate hT ρ k₁ (gammaStateEmbed hT u)) := by
  classical
  rw [bulkFieldAnnih_gammaStateEmbed, map_sum, bulkFieldCreate_def]
  have hterm (k₁ : B) :
      ((∑ k₂ : B, star (chiralBulkPosWave hT k₂ y) • bulkPosCreate hT ρ k₂) +
        ∑ k₂ : B, star (chiralBulkNegWave hT k₂ y) • bulkHoleAnnih hT ρ k₂)
        (chiralBulkNegWave hT k₁ y • bulkHoleCreate hT ρ k₁ (gammaStateEmbed hT u)) =
      (chiralBulkNegWave hT k₁ y * star (chiralBulkNegWave hT k₁ y)) • gammaStateEmbed hT u +
        ∑ k₂ : B, (star (chiralBulkPosWave hT k₂ y) * chiralBulkNegWave hT k₁ y) •
          bulkPosCreate hT ρ k₂ (bulkHoleCreate hT ρ k₁ (gammaStateEmbed hT u)) := by
    rw [LinearMap.add_apply, map_smul, map_smul, LinearMap.sum_apply, LinearMap.sum_apply,
      Finset.smul_sum, Finset.smul_sum, add_comm]
    congr 1
    · rw [Finset.sum_eq_single k₁]
      · rw [LinearMap.smul_apply, bulkHoleAnnih_bulkHoleCreate_gammaStateEmbed,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h, one_smul, smul_smul, mul_comm]
      · intro k₂ _ hne; rw [LinearMap.smul_apply, bulkHoleAnnih_bulkHoleCreate_gammaStateEmbed]
        simp [hne]
      · intro hk; exact (hk (Finset.mem_univ k₁)).elim
    · refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [LinearMap.smul_apply, smul_smul, mul_comm]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul, ← chiralBulkNegProjector_def]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), add_comm]

/-- Vanishing of `bulkFieldAnnih` followed by shifted bulk site density on `gammaStateEmbed hT`. -/
theorem inner_gammaStateEmbed_bulkFieldAnnih_bulkDensity (σ : Fin 2) (x y : A ⊕ B)
    (u' u : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT u', bulkFieldAnnih hT σ x
        (((∑ ρ : Fin 2, bulkFieldCreate hT ρ y ∘ₗ bulkFieldAnnih hT ρ y) - 1)
          (gammaStateEmbed hT u))⟫_ℂ = 0 := by
  rw [LinearMap.sub_apply, LinearMap.sum_apply, one_apply_eq_self, map_sub, inner_sub_right,
    inner_gammaStateEmbed_bulkFieldAnnih, sub_zero, map_sum, inner_sum]
  refine Finset.sum_eq_zero fun ρ _ ↦ ?_
  rw [LinearMap.comp_apply, bulkFieldCreate_bulkFieldAnnih_gammaStateEmbed_expand, map_add,
    map_smul, map_sum, inner_add_right, inner_smul_right, inner_gammaStateEmbed_bulkFieldAnnih,
    mul_zero, zero_add, inner_sum]
  exact Finset.sum_eq_zero fun k₂ _ ↦ by
    rw [map_sum, inner_sum]; exact Finset.sum_eq_zero fun k₁ _ ↦ by
      rw [map_smul, inner_smul_right,
        inner_gammaStateEmbed_bulkFieldAnnih_bulkHoleCreate_bulkPosCreate,
        inner_gammaStateEmbed_bulkHoleCreate, mul_zero, mul_zero]

/-- Vanishing of `bulkFieldCreate` followed by shifted bulk site density on `gammaStateEmbed hT`. -/
theorem inner_gammaStateEmbed_bulkFieldCreate_bulkDensity (σ : Fin 2) (x y : A ⊕ B)
    (u' u : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT u', bulkFieldCreate hT σ x
        (((∑ ρ : Fin 2, bulkFieldCreate hT ρ y ∘ₗ bulkFieldAnnih hT ρ y) - 1)
          (gammaStateEmbed hT u))⟫_ℂ = 0 := by
  rw [LinearMap.sub_apply, LinearMap.sum_apply, one_apply_eq_self, map_sub, inner_sub_right,
    inner_gammaStateEmbed_bulkFieldCreate, sub_zero, map_sum, inner_sum]
  refine Finset.sum_eq_zero fun ρ _ ↦ ?_
  rw [LinearMap.comp_apply, bulkFieldCreate_bulkFieldAnnih_gammaStateEmbed_expand, map_add,
    map_smul, map_sum, inner_add_right, inner_smul_right, inner_gammaStateEmbed_bulkFieldCreate,
    mul_zero, zero_add, inner_sum]
  exact Finset.sum_eq_zero fun k₂ _ ↦ by
    rw [map_sum, inner_sum]; exact Finset.sum_eq_zero fun k₁ _ ↦ by
      rw [map_smul, inner_smul_right,
        inner_gammaStateEmbed_bulkFieldCreate_bulkHoleCreate_bulkPosCreate,
        inner_gammaStateEmbed_bulkPosCreate, mul_zero, mul_zero]

/-- Four-point Wick contraction of two shifted bulk site densities on `gammaStateEmbed hT`
(`(\ref{bb1})`). -/
theorem inner_gammaStateEmbed_bulkDensity_mul (x y : A ⊕ B)
    (u' u : SpinFermionFock (ChiralEdgeIndex hT)) :
    ⟪gammaStateEmbed hT u',
        (((∑ σ : Fin 2, bulkFieldCreate hT σ x ∘ₗ bulkFieldAnnih hT σ x) - 1) ∘ₗ
          ((∑ ρ : Fin 2, bulkFieldCreate hT ρ y ∘ₗ bulkFieldAnnih hT ρ y) - 1))
          (gammaStateEmbed hT u)⟫_ℂ =
      ((2 * chiralBulkNegProjector hT x x - 1) * (2 * chiralBulkNegProjector hT y y - 1) +
        2 * chiralBulkPosProjector hT x y * chiralBulkNegProjector hT y x) * ⟪u', u⟫_ℂ := by
  classical
  have hsingle (σ ρ : Fin 2) :
      ⟪gammaStateEmbed hT u', bulkFieldCreate hT σ x (bulkFieldAnnih hT σ x
        (bulkFieldCreate hT ρ y (bulkFieldAnnih hT ρ y (gammaStateEmbed hT u))))⟫_ℂ =
      (chiralBulkNegProjector hT x x * chiralBulkNegProjector hT y y +
        (if σ = ρ then chiralBulkPosProjector hT x y * chiralBulkNegProjector hT y x else 0)) *
        ⟪u', u⟫_ℂ := by
    rw [bulkFieldCreate_bulkFieldAnnih_gammaStateEmbed_expand, map_add, map_smul, map_sum,
      map_add, map_smul, inner_add_right, inner_smul_right,
      inner_gammaStateEmbed_bulkFieldCreate_bulkFieldAnnih,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [← LinearMap.adjoint_inner_left, adjoint_bulkFieldCreate]
    have hL : bulkFieldAnnih hT σ x (gammaStateEmbed hT u') =
        ∑ k₄ : B, chiralBulkNegWave hT k₄ x • bulkHoleCreate hT σ k₄ (gammaStateEmbed hT u') :=
      bulkFieldAnnih_gammaStateEmbed hT σ x u'
    have hterm (k₂ k₁ : B) :
        ⟪bulkFieldAnnih hT σ x (gammaStateEmbed hT u'),
          bulkFieldAnnih hT σ x
            (bulkPosCreate hT ρ k₂ (bulkHoleCreate hT ρ k₁ (gammaStateEmbed hT u)))⟫_ℂ =
        (if σ = ρ then chiralBulkPosWave hT k₂ x * star (chiralBulkNegWave hT k₁ x) else 0) *
          ⟪u', u⟫_ℂ := by
      conv_lhs => rhs; rw [bulkFieldAnnih_def]
      rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply, inner_add_right]
      have hp : ⟪bulkFieldAnnih hT σ x (gammaStateEmbed hT u'),
          ∑ k : B, (chiralBulkPosWave hT k x • bulkPosAnnih hT σ k)
            (bulkPosCreate hT ρ k₂ (bulkHoleCreate hT ρ k₁ (gammaStateEmbed hT u)))⟫_ℂ =
          (if σ = ρ then chiralBulkPosWave hT k₂ x * star (chiralBulkNegWave hT k₁ x) else 0) *
            ⟪u', u⟫_ℂ := by
        rw [inner_sum, Finset.sum_eq_single k₂]
        · rw [LinearMap.smul_apply]
          have hcar := LinearMap.congr_fun (bulkPosAnnih_comp_bulkPosCreate_add hT σ ρ k₂ k₂)
            (bulkHoleCreate hT ρ k₁ (gammaStateEmbed hT u))
          rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
            bulkPosAnnih_bulkHoleCreate_gammaStateEmbed, map_zero, add_zero] at hcar
          rw [hcar]; by_cases hσ : σ = ρ
          · subst hσ; simp only [and_self, ↓reduceIte, one_apply_eq_self, inner_smul_right, hL]
            rw [sum_inner, Finset.sum_eq_single k₁]
            · rw [inner_smul_left, ← LinearMap.adjoint_inner_left, adjoint_bulkHoleCreate,
                bulkHoleAnnih_bulkHoleCreate_gammaStateEmbed,
                ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h, one_smul,
                (gammaStateEmbed hT).inner_map_map, RCLike.star_def]
              ring
            · intro k₄ _ hne; rw [inner_smul_left, ← LinearMap.adjoint_inner_left,
                adjoint_bulkHoleCreate, bulkHoleAnnih_bulkHoleCreate_gammaStateEmbed,
                ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm hne, zero_smul,
                inner_zero_left, mul_zero]
            · intro hk; exact (hk (Finset.mem_univ k₁)).elim
          · simp [hσ]
        · intro k _ hne; rw [LinearMap.smul_apply]
          have hcar := LinearMap.congr_fun (bulkPosAnnih_comp_bulkPosCreate_add hT σ ρ k k₂)
            (bulkHoleCreate hT ρ k₁ (gammaStateEmbed hT u))
          rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
            bulkPosAnnih_bulkHoleCreate_gammaStateEmbed, map_zero, add_zero] at hcar
          rw [hcar, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne, LinearMap.zero_apply,
            smul_zero, inner_zero_right]
        · intro hk; exact (hk (Finset.mem_univ k₂)).elim
      have hh : ⟪bulkFieldAnnih hT σ x (gammaStateEmbed hT u'),
          ∑ k : B, (chiralBulkNegWave hT k x • bulkHoleCreate hT σ k)
            (bulkPosCreate hT ρ k₂ (bulkHoleCreate hT ρ k₁ (gammaStateEmbed hT u)))⟫_ℂ = 0 := by
        rw [inner_sum]; exact Finset.sum_eq_zero fun k _ ↦ by
          rw [LinearMap.smul_apply, bulkHoleCreate_comp_bulkPosCreate, smul_neg, inner_neg_right,
            inner_smul_right, inner_bulkFieldAnnih_bulkPosCreate, mul_zero, neg_zero]
      rw [hp, hh, add_zero]
    have hcorr : ⟪bulkFieldAnnih hT σ x (gammaStateEmbed hT u'),
        ∑ k₂ : B, bulkFieldAnnih hT σ x (∑ k₁ : B,
          (star (chiralBulkPosWave hT k₂ y) * chiralBulkNegWave hT k₁ y) •
            bulkPosCreate hT ρ k₂ (bulkHoleCreate hT ρ k₁ (gammaStateEmbed hT u)))⟫_ℂ =
        (if σ = ρ then chiralBulkPosProjector hT x y * chiralBulkNegProjector hT y x else 0) *
          ⟪u', u⟫_ℂ := by
      rw [inner_sum]; simp_rw [map_sum, inner_sum, map_smul, inner_smul_right, hterm]
      by_cases hσ : σ = ρ
      · subst hσ; simp only [ite_true]
        rw [chiralBulkPosProjector_def, chiralBulkNegProjector_def, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        ring
      · simp [hσ]
    rw [hcorr]; ring
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.sum_apply, one_apply_eq_self, one_apply_eq_self, inner_sub_right, inner_sum]
  simp_rw [map_sub, map_sum, inner_sub_right, inner_sum, LinearMap.comp_apply, hsingle,
    inner_gammaStateEmbed_bulkFieldCreate_bulkFieldAnnih]
  rw [(gammaStateEmbed hT).inner_map_map, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, Fin.isValue, ite_true, zero_ne_one, one_ne_zero, ite_false]
  ring

end BulkContractions

end Papers.arxiv_2211_09282
