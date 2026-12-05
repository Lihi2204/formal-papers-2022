module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofeng Zhang, Zhiyuan Dong, "Linear
   quantum systems: a tutorial", arXiv:2205.04080 (v1), https://arxiv.org/abs/2205.04080.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04080.PhotonResponse
public import Papers.arxiv_2205_04080.MultiPhotonResponse

/-!
# Multi-Photon Fock Realization, Bosonic Wick Theorem, and Full Time-Domain Transfer

Formalizes the Fock-space realization of the photon-Gaussian class $\mathcal{F}$ via the bosonic
Wick theorem and Plancherel identity (Subsection 7.2, `def:F`, `class_F`, `thm:main`, `eq:SS`),
multi-channel multi-photon Fock creation states with normalization $N_{\ell_j}$ (Subsection 7.3,
`eq:general_state_-1`–`eq:F_1`), and the full time-domain distributional
$S\delta + g_{G^-}^{\mathrm{reg}}$ mode-product transfer theorem (`thm:passive_multi_channel`,
`eq:psi_out`) of Guofeng Zhang and Zhiyuan Dong, *"Linear quantum systems: a tutorial"*,
`arXiv:2205.04080v1`, under standard Lean axioms.

## Source correspondence
- `ZD22_ARC_may25.tex`, lines 2711–2808 (Subsections 7.2–7.3).
-/

public section

namespace Papers.arxiv_2205_04080

open Complex Filter MeasureTheory Matrix SymmetricFock Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix

variable {ι κ μ : Type*}

local notation "bosTF" => fun P ↦ transferMatrix (sysA P) (sysB P) (sysC P) (sysD P)
local notation "pasTF" =>
  fun P ↦ passiveTransferMatrix (BosonicSLH.Ωminus P) (BosonicSLH.Cminus P) (BosonicSLH.S P)

private lemma inner_self_ofReal_norm_sq' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : E) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
private lemma wickLtBool_inl_inl {m : ℕ} (a b : Fin m) :
    wickLtBool (Sum.inl a) (Sum.inl b) = decide (b < a) := rfl
private lemma wickLtBool_inl_inr {m : ℕ} (a b : Fin m) :
    wickLtBool (Sum.inl a) (Sum.inr b) = true := rfl
private lemma wickLtBool_inr_inl {m : ℕ} (a b : Fin m) :
    wickLtBool (Sum.inr a) (Sum.inl b) = false := rfl
private lemma wickLtBool_inr_inr {m : ℕ} (a b : Fin m) :
    wickLtBool (Sum.inr a) (Sum.inr b) = decide (a < b) := rfl
private lemma wickContraction_inl_inr {m : ℕ} (C : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)
    (j k : Fin m) : wickContraction C (Sum.inl j) (Sum.inr k) = C (Sum.inl j) (Sum.inl k) := rfl
private lemma wickContraction_inl_inl {m : ℕ} (C : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)
    (j k : Fin m) : wickContraction C (Sum.inl j) (Sum.inl k) = -C (Sum.inl j) (Sum.inr k) := rfl
private lemma wickContraction_inr_inr {m : ℕ} (C : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)
    (j k : Fin m) : wickContraction C (Sum.inr j) (Sum.inr k) = -C (Sum.inr j) (Sum.inl k) := rfl
private lemma wickContraction_inr_inl {m : ℕ} (C : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)
    (j k : Fin m) : wickContraction C (Sum.inr j) (Sum.inl k) = C (Sum.inr j) (Sum.inr k) := rfl
private lemma fockCreateList_unfold {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (L : List H) : fockCreateList L = sectorIncl L.length (symSectorCreateList L) := rfl
private lemma symSectorCreateList_nil {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    symSectorCreateList ([] : List H) = symPow 0 (0 : H) := rfl
private lemma symSectorCreateList_cons {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : H) (L : List H) :
    symSectorCreateList (f :: L) = createSector L.length f (symSectorCreateList L) := rfl
private lemma angFourierTensor_unfold {d m : ℕ} (V : (Fin d → ℝ) → (Fin d → Fin m) → ℂ)
    (ω : Fin d → ℝ) (r : Fin d → Fin m) : angFourierTensor V ω r =
      ∫ t : Fin d → ℝ, cexp (-Complex.I * ∑ a : Fin d, (ω a : ℂ) * (t a : ℂ)) * V t r := rfl

/-! ### Part A: Finite-Particle Fock Operators, Bosonic Wick Theorem, and Class $\mathcal{F}$ -/

section FiniteParticleDomain
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every finite-particle Fock state lies in `numberOp.domain`. -/
theorem finiteParticleSubmodule_le_numberOp_domain :
    FiniteParticleSubmodule H ≤ (numberOp (H := H)).domain := fun Ψ hΨ ↦ by
  rw [mem_numberOp_domain_iff]; rw [mem_finiteParticleSubmodule_iff] at hΨ
  refine summable_of_ne_finset_zero (s := hΨ.toFinset) fun n hn ↦ ?_
  simp [show Ψ n = 0 from by_contra fun h0 ↦ hn (hΨ.mem_toFinset.mpr h0)]
/-- Every finite-particle Fock state lies in `numberOpSqrt.domain`. -/
theorem finiteParticleSubmodule_le_numberOpSqrt_domain :
    FiniteParticleSubmodule H ≤ (numberOpSqrt (H := H)).domain :=
  finiteParticleSubmodule_le_numberOp_domain.trans numberOp_domain_le_numberOpSqrt_domain
private def toSqrtDom (Ψ : FiniteParticleSubmodule H) : (numberOpSqrt (H := H)).domain :=
  ⟨Ψ.1, finiteParticleSubmodule_le_numberOpSqrt_domain Ψ.2⟩
private lemma finite_supp_of_mem {Ψ : SymFock H} (hΨ : Ψ ∈ FiniteParticleSubmodule H) :
    ∃ N : ℕ, ∀ n ≥ N, Ψ n = 0 := by
  rw [mem_finiteParticleSubmodule_iff] at hΨ
  exact ⟨hΨ.toFinset.sup (fun k ↦ k) + 1, fun n hn ↦ by_contra fun h0 ↦
    absurd (Finset.le_sup (f := fun k : ℕ ↦ k) (hΨ.mem_toFinset.mpr h0)) (by omega)⟩
private lemma toSqrtDom_add (Ψ Φ : FiniteParticleSubmodule H) :
    toSqrtDom (Ψ + Φ) = toSqrtDom Ψ + toSqrtDom Φ := Subtype.ext rfl
private lemma toSqrtDom_smul (c : ℂ) (Ψ : FiniteParticleSubmodule H) :
    toSqrtDom (c • Ψ) = c • toSqrtDom Ψ := Subtype.ext rfl
private lemma mem_finiteParticle_of_bound {Ψ : SymFock H} (N : ℕ) (hN : ∀ n ≥ N, Ψ n = 0) :
    Ψ ∈ FiniteParticleSubmodule H := by
  rw [mem_finiteParticleSubmodule_iff]
  exact (Finset.finite_toSet (Finset.range N)).subset fun n hn ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hge; exact hn (hN n (Nat.not_lt.mp hge))
/-- Creation operators leave `FiniteParticleSubmodule H` invariant. -/
theorem createOp_mem_finiteParticleSubmodule (f : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ FiniteParticleSubmodule H) :
    createOp f ⟨Ψ, finiteParticleSubmodule_le_numberOpSqrt_domain hΨ⟩ ∈
      FiniteParticleSubmodule H := by
  obtain ⟨N, hN⟩ := finite_supp_of_mem hΨ; refine mem_finiteParticle_of_bound (N + 1) fun n hn ↦ ?_
  cases n with
  | zero => exact createOp_apply_zero f _
  | succ m =>
    have h1 := createOp_apply_succ f ⟨Ψ, finiteParticleSubmodule_le_numberOpSqrt_domain hΨ⟩ m
    change (createOp f ⟨Ψ, finiteParticleSubmodule_le_numberOpSqrt_domain hΨ⟩) (m + 1) = _ at h1
    rw [h1, hN m (by omega), map_zero]
/-- Annihilation operators leave `FiniteParticleSubmodule H` invariant. -/
theorem annihilOp_mem_finiteParticleSubmodule (f : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ FiniteParticleSubmodule H) :
    annihilOp f ⟨Ψ, finiteParticleSubmodule_le_numberOpSqrt_domain hΨ⟩ ∈
      FiniteParticleSubmodule H := by
  obtain ⟨N, hN⟩ := finite_supp_of_mem hΨ; refine mem_finiteParticle_of_bound N fun n hn ↦ ?_
  have h1 := annihilOp_apply f ⟨Ψ, finiteParticleSubmodule_le_numberOpSqrt_domain hΨ⟩ n
  change (annihilOp f ⟨Ψ, finiteParticleSubmodule_le_numberOpSqrt_domain hΨ⟩) n = _ at h1
  rw [h1, hN (n + 1) (by omega), map_zero]
/-- Vacuum state viewed in `FiniteParticleSubmodule H`. -/
noncomputable def fpVac : FiniteParticleSubmodule H :=
  ⟨vacuum, sectorIncl_mem_finiteParticleSubmodule 0 (symPow 0 (0 : H))⟩
/-- Bosonic creation operator restricted to `FiniteParticleSubmodule H`. -/
noncomputable def fpCreateOp (f : H) :
    FiniteParticleSubmodule H →ₗ[ℂ] FiniteParticleSubmodule H where
  toFun Ψ := ⟨createOp f (toSqrtDom Ψ), createOp_mem_finiteParticleSubmodule f Ψ.2⟩
  map_add' Ψ Φ := Subtype.ext <| (createOp f).map_add (toSqrtDom Ψ) (toSqrtDom Φ)
  map_smul' c Ψ := Subtype.ext <| (createOp f).map_smul c (toSqrtDom Ψ)
/-- Bosonic annihilation operator restricted to `FiniteParticleSubmodule H`. -/
noncomputable def fpAnnihilOp (f : H) :
    FiniteParticleSubmodule H →ₗ[ℂ] FiniteParticleSubmodule H where
  toFun Ψ := ⟨annihilOp f (toSqrtDom Ψ), annihilOp_mem_finiteParticleSubmodule f Ψ.2⟩
  map_add' Ψ Φ := Subtype.ext <| (annihilOp f).map_add (toSqrtDom Ψ) (toSqrtDom Φ)
  map_smul' c Ψ := Subtype.ext <| (annihilOp f).map_smul c (toSqrtDom Ψ)
/-- Coercion of `fpVac` to `SymFock H` equals `vacuum`. -/
@[simp] theorem coe_fpVac : ((fpVac : FiniteParticleSubmodule H) : SymFock H) = vacuum := by rfl
/-- Coercion of `fpCreateOp f Ψ` to `SymFock H`. -/
@[simp] theorem coe_fpCreateOp (f : H) (Ψ : FiniteParticleSubmodule H) :
    ((fpCreateOp f Ψ : FiniteParticleSubmodule H) : SymFock H) =
      createOp f ⟨(Ψ : SymFock H), finiteParticleSubmodule_le_numberOpSqrt_domain Ψ.2⟩ := by rfl
/-- Coercion of `fpAnnihilOp f Ψ` to `SymFock H`. -/
@[simp] theorem coe_fpAnnihilOp (f : H) (Ψ : FiniteParticleSubmodule H) :
    ((fpAnnihilOp f Ψ : FiniteParticleSubmodule H) : SymFock H) =
      annihilOp f ⟨(Ψ : SymFock H), finiteParticleSubmodule_le_numberOpSqrt_domain Ψ.2⟩ := by rfl
/-- Annihilation destroys the vacuum on `FiniteParticleSubmodule H`. -/
@[simp] theorem fpAnnihilOp_fpVac (f : H) : fpAnnihilOp f fpVac = 0 :=
  Subtype.ext <| (congrArg (annihilOp f) (Subtype.ext rfl)).trans (annihilOp_vacuum f)
/-- Formal adjointness between `fpAnnihilOp f` and `fpCreateOp f`. -/
theorem inner_fpAnnihilOp_eq_inner_fpCreateOp (f : H) (Ψ Φ : FiniteParticleSubmodule H) :
    ⟪(fpAnnihilOp f Ψ : SymFock H), (Φ : SymFock H)⟫_ℂ =
      ⟪(Ψ : SymFock H), (fpCreateOp f Φ : SymFock H)⟫_ℂ :=
  inner_annihilOp_eq_inner_createOp f (toSqrtDom Ψ) (toSqrtDom Φ)
/-- Canonical commutation relation $[a(f), a^\ast(g)] = \langle f, g\rangle I$. -/
theorem fpAnnihilOp_fpCreateOp_sub (f g : H) (Ψ : FiniteParticleSubmodule H) :
    fpAnnihilOp f (fpCreateOp g Ψ) - fpCreateOp g (fpAnnihilOp f Ψ) = ⟪f, g⟫_ℂ • Ψ :=
  Subtype.ext <| annihilOp_createOp_sub_createOp_annihilOp f g
    (finiteParticleSubmodule_le_numberOp_domain Ψ.2)
/-- Annihilation operators commute on `FiniteParticleSubmodule H`. -/
theorem fpAnnihilOp_comm (f g : H) (Ψ : FiniteParticleSubmodule H) :
    fpAnnihilOp f (fpAnnihilOp g Ψ) = fpAnnihilOp g (fpAnnihilOp f Ψ) :=
  Subtype.ext <| annihilOp_comm_on_numberOp_domain f g
    (finiteParticleSubmodule_le_numberOp_domain Ψ.2)
/-- Creation operators commute on `FiniteParticleSubmodule H`. -/
theorem fpCreateOp_comm (f g : H) (Ψ : FiniteParticleSubmodule H) :
    fpCreateOp f (fpCreateOp g Ψ) = fpCreateOp g (fpCreateOp f Ψ) :=
  Subtype.ext <| createOp_comm_on_numberOp_domain f g
    (finiteParticleSubmodule_le_numberOp_domain Ψ.2)
/-- Unitary second quantization preserves `FiniteParticleSubmodule H`. -/
theorem secondQuantUnitary_mem_finiteParticleSubmodule (U : H ≃ₗᵢ[ℂ] H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ FiniteParticleSubmodule H) :
    secondQuantUnitary U Ψ ∈ FiniteParticleSubmodule H := by
  obtain ⟨N, hN⟩ := finite_supp_of_mem hΨ; refine mem_finiteParticle_of_bound N fun n hn ↦ ?_
  rw [secondQuantUnitary_apply, hN n hn, map_zero]
/-- Unitary second quantization restricted to `FiniteParticleSubmodule H`. -/
noncomputable def fpSecondQuant (U : H ≃ₗᵢ[ℂ] H) :
    FiniteParticleSubmodule H →ₗ[ℂ] FiniteParticleSubmodule H where
  toFun Ψ := ⟨secondQuantUnitary U Ψ.1, secondQuantUnitary_mem_finiteParticleSubmodule U Ψ.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
/-- Coercion of `fpSecondQuant U Ψ` to `SymFock H`. -/
@[simp] theorem coe_fpSecondQuant (U : H ≃ₗᵢ[ℂ] H) (Ψ : FiniteParticleSubmodule H) :
    ((fpSecondQuant U Ψ : FiniteParticleSubmodule H) : SymFock H) =
      secondQuantUnitary U (Ψ : SymFock H) := by rfl
/-- Unitary second quantization fixes `fpVac`. -/
@[simp] theorem fpSecondQuant_fpVac (U : H ≃ₗᵢ[ℂ] H) : fpSecondQuant U fpVac = fpVac :=
  Subtype.ext (secondQuantUnitary_vacuum U)
/-- Unitary second quantization intertwines `fpCreateOp` when `CompleteSpace H`. -/
theorem fpSecondQuant_fpCreateOp [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) (f : H)
    (Ψ : FiniteParticleSubmodule H) :
    fpSecondQuant U (fpCreateOp f Ψ) = fpCreateOp (U f) (fpSecondQuant U Ψ) :=
  Subtype.ext <| secondQuantUnitary_createOp U f (toSqrtDom Ψ)
/-- Unitary second quantization intertwines `fpAnnihilOp` when `CompleteSpace H`. -/
theorem fpSecondQuant_fpAnnihilOp [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) (f : H)
    (Ψ : FiniteParticleSubmodule H) :
    fpSecondQuant U (fpAnnihilOp f Ψ) = fpAnnihilOp (U f) (fpSecondQuant U Ψ) := by
  refine Subtype.ext <| lp.ext (funext fun n ↦ ?_)
  have hL : ((fpSecondQuant U (fpAnnihilOp f Ψ) : FiniteParticleSubmodule H) : SymFock H) n =
      (symEquiv n U) (annihilSector n f (Ψ.1 (n + 1))) := by
    rw [coe_fpSecondQuant, secondQuantUnitary_apply]; rfl
  have hR : ((fpAnnihilOp (U f) (fpSecondQuant U Ψ) : FiniteParticleSubmodule H) : SymFock H) n =
      annihilSector n (U f) (symEquiv (n + 1) U (Ψ.1 (n + 1))) :=
    annihilOp_apply (U f) (toSqrtDom (fpSecondQuant U Ψ)) n
  rw [hL, hR]; refine eq_of_inner_symPow_right (n := n) fun g ↦ ?_
  have h1 : ⟪(symEquiv n U) (annihilSector n f (Ψ.1 (n + 1))), symPow n g⟫_ℂ =
      ⟪Ψ.1 (n + 1), createSector n f (symPow n (U.symm g))⟫_ℂ := by
    conv_lhs => rw [show symPow n g = symEquiv n U (symPow n (U.symm g)) from by
      rw [symEquiv_symPow, LinearIsometryEquiv.apply_symm_apply], LinearIsometryEquiv.inner_map_map]
    exact (inner_createSector_right n f _ _).symm
  have h3 := symMap_createSector n U.toContinuousLinearEquiv.toContinuousLinearMap f
    (symPow n (U.symm g))
  change symEquiv (n + 1) U (createSector n f (symPow n (U.symm g))) =
    createSector n (U f) (symEquiv n U (symPow n (U.symm g))) at h3
  rw [symEquiv_symPow, LinearIsometryEquiv.apply_symm_apply] at h3
  rw [h1, (inner_createSector_right n (U f) _ _).symm, ← h3, LinearIsometryEquiv.inner_map_map]

end FiniteParticleDomain

/-! ### Bosonic Wick Theorem on `SymFock H` -/

section BosonicWick
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Linear combination $a^\ast(c) + a(d)$ on `FiniteParticleSubmodule H`. -/
noncomputable def fpFieldCombo (c d : H) :
    FiniteParticleSubmodule H →ₗ[ℂ] FiniteParticleSubmodule H := fpCreateOp c + fpAnnihilOp d
/-- Evaluation formula for `fpFieldCombo c d Ψ`. -/
@[simp] theorem fpFieldCombo_apply (c d : H) (Ψ : FiniteParticleSubmodule H) :
    fpFieldCombo c d Ψ = fpCreateOp c Ψ + fpAnnihilOp d Ψ := by rfl
/-- Second quantization intertwines `fpFieldCombo`. -/
theorem fpSecondQuant_fpFieldCombo [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) (c d : H)
    (Ψ : FiniteParticleSubmodule H) :
    fpSecondQuant U (fpFieldCombo c d Ψ) = fpFieldCombo (U c) (U d) (fpSecondQuant U Ψ) := by
  simp only [fpFieldCombo_apply, map_add, fpSecondQuant_fpCreateOp, fpSecondQuant_fpAnnihilOp]
/-- Ordered product $\prod_{i=0}^{k-1} (a^\ast(c_i) + a(d_i))$ on `FiniteParticleSubmodule H`. -/
noncomputable def fpFieldWord :
    List (H × H) → FiniteParticleSubmodule H →ₗ[ℂ] FiniteParticleSubmodule H
  | [] => LinearMap.id | p :: L => fpFieldCombo p.1 p.2 ∘ₗ fpFieldWord L
/-- Empty-word identity for `fpFieldWord`. -/
@[simp] theorem fpFieldWord_nil : fpFieldWord ([] : List (H × H)) = LinearMap.id := by rfl
/-- Cons step identity for `fpFieldWord`. -/
@[simp] theorem fpFieldWord_cons (p : H × H) (L : List (H × H)) (Ψ : FiniteParticleSubmodule H) :
    fpFieldWord (p :: L) Ψ = fpFieldCombo p.1 p.2 (fpFieldWord L Ψ) := by rfl
/-- Second quantization intertwines `fpFieldWord`. -/
theorem fpSecondQuant_fpFieldWord [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) :
    ∀ (L : List (H × H)) (Ψ : FiniteParticleSubmodule H), fpSecondQuant U (fpFieldWord L Ψ) =
      fpFieldWord (L.map fun p ↦ (U p.1, U p.2)) (fpSecondQuant U Ψ)
  | [], _ => rfl
  | p :: L, Ψ => by
    simp only [fpFieldWord_cons, List.map_cons, fpSecondQuant_fpFieldCombo,
      fpSecondQuant_fpFieldWord U L Ψ]
private lemma inner_fpCreateOp_left (f : H) (Ψ Φ : FiniteParticleSubmodule H) :
    ⟪(fpCreateOp f Ψ : SymFock H), (Φ : SymFock H)⟫_ℂ =
      ⟪(Ψ : SymFock H), (fpAnnihilOp f Φ : SymFock H)⟫_ℂ := by
  simpa only [inner_conj_symm] using
    congrArg (starRingEnd ℂ) (inner_fpAnnihilOp_eq_inner_fpCreateOp f Φ Ψ).symm
private lemma fpFieldWord_adjoint_inner_eq :
    ∀ (L₁ L₂ : List (H × H)) (Ψ Φ : FiniteParticleSubmodule H),
      ⟪(fpFieldWord L₁ Ψ : SymFock H), (fpFieldWord L₂ Φ : SymFock H)⟫_ℂ = ⟪(Ψ : SymFock H),
        (fpFieldWord (L₁.reverse.map (fun p ↦ (p.2, p.1)) ++ L₂) Φ : SymFock H)⟫_ℂ
  | [], _, _, _ => by simp
  | p :: L, L₂, Ψ, Φ => by
    have hadj : ⟪(fpFieldWord (p :: L) Ψ : SymFock H), (fpFieldWord L₂ Φ : SymFock H)⟫_ℂ =
        ⟪(fpFieldWord L Ψ : SymFock H), (fpFieldWord ((p.2, p.1) :: L₂) Φ : SymFock H)⟫_ℂ := by
      rw [fpFieldWord_cons, fpFieldCombo_apply, Submodule.coe_add, inner_add_left,
        inner_fpCreateOp_left, inner_fpAnnihilOp_eq_inner_fpCreateOp, fpFieldWord_cons,
        fpFieldCombo_apply, Submodule.coe_add, add_comm (fpCreateOp p.2 _ : SymFock H),
        inner_add_right]
    rw [hadj, fpFieldWord_adjoint_inner_eq L ((p.2, p.1) :: L₂) Ψ Φ, show
      L.reverse.map (fun q ↦ (q.2, q.1)) ++ (p.2, p.1) :: L₂ =
        (p :: L).reverse.map (fun q ↦ (q.2, q.1)) ++ L₂ by simp]
private lemma fpAnnihilOp_fpFieldCombo (d c e : H) (Ψ : FiniteParticleSubmodule H) :
    fpAnnihilOp d (fpFieldCombo c e Ψ) = fpFieldCombo c e (fpAnnihilOp d Ψ) + ⟪d, c⟫_ℂ • Ψ := by
  simp only [fpFieldCombo_apply, map_add, fpAnnihilOp_comm d e Ψ]
  rw [← sub_add_cancel (fpAnnihilOp d (fpCreateOp c Ψ)) (fpCreateOp c (fpAnnihilOp d Ψ)),
    fpAnnihilOp_fpCreateOp_sub]; abel
/-- Wick pullback identity on `fpFieldWord L fpVac`. -/
theorem fpAnnihilOp_fpFieldWord (d : H) : ∀ (L : List (H × H)),
    fpAnnihilOp d (fpFieldWord L fpVac) =
      ∑ j : Fin L.length, ⟪d, (L.get j).1⟫_ℂ • fpFieldWord (L.eraseIdx j) fpVac
  | [] => by simp
  | p :: L => by
    rw [fpFieldWord_cons, fpAnnihilOp_fpFieldCombo, fpAnnihilOp_fpFieldWord d L, map_sum,
      add_comm]; refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
    exact congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun j _ ↦ by simp)
/-- Recursive Wick expansion of the vacuum expectation of `fpFieldWord ((c, d) :: L)`. -/
theorem inner_fpVac_fpFieldWord_cons (c d : H) (L : List (H × H)) :
    ⟪((fpVac : FiniteParticleSubmodule H) : SymFock H),
        (fpFieldWord ((c, d) :: L) fpVac : SymFock H)⟫_ℂ =
      ∑ j : Fin L.length, ⟪d, (L.get j).1⟫_ℂ *
        ⟪((fpVac : FiniteParticleSubmodule H) : SymFock H),
          (fpFieldWord (L.eraseIdx j) fpVac : SymFock H)⟫_ℂ := by
  rw [fpFieldWord_cons, fpFieldCombo_apply, Submodule.coe_add, inner_add_right,
    ← inner_fpAnnihilOp_eq_inner_fpCreateOp, fpAnnihilOp_fpVac, Submodule.coe_zero,
    inner_zero_left, zero_add, fpAnnihilOp_fpFieldWord d L, Submodule.coe_sum, inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Submodule.coe_smul, inner_smul_right]
private lemma inner_fpVac_fpFieldWord_eq_zero_of_odd_aux :
    ∀ (k : ℕ) (L : List (H × H)), L.length = k → k % 2 = 1 →
      ⟪((fpVac : FiniteParticleSubmodule H) : SymFock H),
        (fpFieldWord L fpVac : SymFock H)⟫_ℂ = 0
  | 0, _, _, hk => by omega
  | _ + 1, [], h, _ => by simp at h
  | 1, [(c, d)], _, _ => by rw [inner_fpVac_fpFieldWord_cons]; simp
  | 1, _ :: _ :: _, h, _ | _ + 2, [_], h, _ => by simp at h
  | k + 2, _ :: q :: L, h, _ => by
    rw [inner_fpVac_fpFieldWord_cons]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hs : ((q :: L).eraseIdx j).length = k := by
      rw [List.length_eraseIdx_of_lt j.2]; simp only [List.length_cons] at h ⊢; omega
    rw [inner_fpVac_fpFieldWord_eq_zero_of_odd_aux k ((q :: L).eraseIdx j) hs (by omega),
      mul_zero]
/-- Odd-length field words have zero vacuum expectation. -/
theorem inner_fpVac_fpFieldWord_odd (L : List (H × H)) (hodd : L.length % 2 = 1) :
    ⟪((fpVac : FiniteParticleSubmodule H) : SymFock H),
      (fpFieldWord L fpVac : SymFock H)⟫_ℂ = 0 :=
  inner_fpVac_fpFieldWord_eq_zero_of_odd_aux L.length L rfl hodd
/-- Fixed-point-free involution predicate (Wick pairing) on `Fin n`. -/
def IsListWickPairing {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, σ (σ i) = i ∧ σ i ≠ i
/-- Decidability of `IsListWickPairing` on `Fin n`. -/
instance instDecidablePredIsListWickPairing {n : ℕ} :
    DecidablePred (IsListWickPairing (n := n)) := fun σ ↦
  decidable_of_iff (∀ i : Fin n, σ (σ i) = i ∧ σ i ≠ i) (by simp [IsListWickPairing])
private noncomputable def wickSubEquiv {n : ℕ} (j : Fin (n + 1)) :
    Fin n ≃ {x : Fin (n + 2) // x ≠ 0 ∧ x ≠ j.succ} :=
  Equiv.ofBijective (fun i ↦ ⟨(j.succAbove i).succ, Fin.succ_ne_zero _,
      fun h ↦ Fin.succAbove_ne j i (Fin.succ_inj.mp h)⟩)
    ⟨fun _ _ h ↦ Fin.succAbove_right_injective (Fin.succ_inj.mp (congrArg Subtype.val h)),
     fun ⟨x, hx0, hxj⟩ ↦ by
       obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq
         (fun h ↦ hxj ((Fin.succ_pred x hx0).symm.trans (congrArg Fin.succ h)))
       exact ⟨i, Subtype.ext ((congrArg Fin.succ hi).trans (Fin.succ_pred x hx0))⟩⟩
private noncomputable def wickExtend {n : ℕ} (j : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 j.succ * τ.extendDomain (wickSubEquiv j)
private lemma wickExtend_succAbove {n : ℕ} (j : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    wickExtend j τ (j.succAbove i).succ = (j.succAbove (τ i)).succ := by
  rw [wickExtend, Equiv.Perm.mul_apply]
  have himg : (τ.extendDomain (wickSubEquiv j)) (j.succAbove i).succ = (j.succAbove (τ i)).succ :=
    Equiv.Perm.extendDomain_apply_image τ (wickSubEquiv j) i
  rw [himg]; exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
    (fun h ↦ Fin.succAbove_ne j (τ i) (Fin.succ_inj.mp h))
private lemma isListWickPairing_wickExtend {n : ℕ} (j : Fin (n + 1)) {τ : Equiv.Perm (Fin n)}
    (hτ : IsListWickPairing τ) : IsListWickPairing (wickExtend j τ) := fun x ↦ by
  have h0 : wickExtend j τ 0 = j.succ := by
    rw [wickExtend, Equiv.Perm.mul_apply,
      Equiv.Perm.extendDomain_apply_not_subtype _ _ (·.1 rfl), Equiv.swap_apply_left]
  have hj : wickExtend j τ j.succ = 0 := by
    rw [wickExtend, Equiv.Perm.mul_apply,
      Equiv.Perm.extendDomain_apply_not_subtype _ _ (·.2 rfl), Equiv.swap_apply_right]
  cases x using Fin.cases with
  | zero => rw [h0, hj]; exact ⟨rfl, Fin.succ_ne_zero j⟩
  | succ y =>
    by_cases hy : y = j
    · subst hy; rw [hj, h0]; exact ⟨rfl, (Fin.succ_ne_zero y).symm⟩
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hy
      rw [wickExtend_succAbove, wickExtend_succAbove, (hτ i).1]
      exact ⟨rfl, fun h ↦ (hτ i).2 (Fin.succAbove_right_injective (Fin.succ_inj.mp h))⟩
private noncomputable def wickPartner {n : ℕ} (σ : Equiv.Perm (Fin (n + 2)))
    (hσ : IsListWickPairing σ) : Fin (n + 1) := (σ 0).pred (hσ 0).2
private lemma wickContract_aux {n : ℕ} (σ : Equiv.Perm (Fin (n + 2)))
    (hσ : IsListWickPairing σ) (i : Fin n) :
    ∃ hy0 : σ ((wickPartner σ hσ).succAbove i).succ ≠ 0,
      (σ ((wickPartner σ hσ).succAbove i).succ).pred hy0 ≠ wickPartner σ hσ := by
  have hj : (wickPartner σ hσ).succ = σ 0 := Fin.succ_pred (σ 0) (hσ 0).2
  have hy0 : σ ((wickPartner σ hσ).succAbove i).succ ≠ 0 := fun h0 ↦ Fin.succAbove_ne _ i <|
    Fin.succ_inj.mp (((hσ _).1.symm.trans (congrArg σ h0)).trans hj.symm)
  exact ⟨hy0, fun heq ↦ Fin.succ_ne_zero ((wickPartner σ hσ).succAbove i)
    (σ.injective (by rw [← Fin.succ_pred _ hy0, heq, hj]))⟩
private lemma wickContract_exists {n : ℕ} (σ : Equiv.Perm (Fin (n + 2)))
    (hσ : IsListWickPairing σ) (i : Fin n) :
    ∃ k : Fin n, ((wickPartner σ hσ).succAbove k).succ =
      σ ((wickPartner σ hσ).succAbove i).succ := by
  obtain ⟨hy0, hne⟩ := wickContract_aux σ hσ i
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
  exact ⟨k, (congrArg Fin.succ hk).trans (Fin.succ_pred _ hy0)⟩
private noncomputable def wickContract {n : ℕ} (σ : Equiv.Perm (Fin (n + 2)))
    (hσ : IsListWickPairing σ) : Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun i ↦ Classical.choose (wickContract_exists σ hσ i)
  have hf : ∀ i, ((wickPartner σ hσ).succAbove (f i)).succ =
      σ ((wickPartner σ hσ).succAbove i).succ :=
    fun i ↦ Classical.choose_spec (wickContract_exists σ hσ i)
  have hi : Function.Involutive f := fun i ↦
    Fin.succAbove_right_injective <| Fin.succ_inj.mp <| by rw [hf (f i), hf i, (hσ _).1]
  ⟨f, f, hi, hi⟩
private lemma wickContract_spec {n : ℕ} (σ : Equiv.Perm (Fin (n + 2))) (hσ : IsListWickPairing σ)
    (i : Fin n) : ((wickPartner σ hσ).succAbove (wickContract σ hσ i)).succ =
      σ ((wickPartner σ hσ).succAbove i).succ :=
  Classical.choose_spec (wickContract_exists σ hσ i)
private lemma isListWickPairing_wickContract {n : ℕ} (σ : Equiv.Perm (Fin (n + 2)))
    (hσ : IsListWickPairing σ) : IsListWickPairing (wickContract σ hσ) := fun i ↦
  ⟨(wickContract σ hσ).left_inv i, fun hfi ↦ (hσ _).2 ((wickContract_spec σ hσ i).symm.trans
    (congrArg (fun a ↦ ((wickPartner σ hσ).succAbove a).succ) hfi))⟩
private lemma wickExtend_wickContract {n : ℕ} (σ : Equiv.Perm (Fin (n + 2)))
    (hσ : IsListWickPairing σ) : wickExtend (wickPartner σ hσ) (wickContract σ hσ) = σ := by
  ext x; cases x using Fin.cases with
  | zero =>
    rw [wickExtend, Equiv.Perm.mul_apply, Equiv.Perm.extendDomain_apply_not_subtype _ _ (·.1 rfl),
      Equiv.swap_apply_left]; exact congrArg Fin.val (Fin.succ_pred (σ 0) (hσ 0).2)
  | succ y =>
    by_cases hy : y = wickPartner σ hσ
    · rw [hy, wickExtend, Equiv.Perm.mul_apply,
        Equiv.Perm.extendDomain_apply_not_subtype _ _ (·.2 rfl), Equiv.swap_apply_right,
        show (wickPartner σ hσ).succ = σ 0 from Fin.succ_pred _ (hσ 0).2, (hσ 0).1]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hy
      rw [wickExtend_succAbove, wickContract_spec σ hσ i]
private lemma wickContract_pair_wickExtend {n : ℕ} (j : Fin (n + 1)) (τ : Equiv.Perm (Fin n))
    (hτ : IsListWickPairing τ) :
    (wickPartner (wickExtend j τ) (isListWickPairing_wickExtend j hτ),
      wickContract (wickExtend j τ) (isListWickPairing_wickExtend j hτ)) = (j, τ) := by
  have h0 : wickExtend j τ 0 = j.succ := by
    rw [wickExtend, Equiv.Perm.mul_apply,
      Equiv.Perm.extendDomain_apply_not_subtype _ _ (·.1 rfl), Equiv.swap_apply_left]
  have hj : wickPartner (wickExtend j τ) (isListWickPairing_wickExtend j hτ) = j :=
    Fin.ext (by simp [wickPartner, h0])
  refine Prod.ext hj (Equiv.ext fun i ↦ ?_)
  have h1 := congrArg (fun ρ : Equiv.Perm (Fin (n + 2)) ↦ ρ (j.succAbove i).succ)
    (wickExtend_wickContract (wickExtend j τ) (isListWickPairing_wickExtend j hτ))
  rw [wickExtend_succAbove, hj, wickExtend_succAbove] at h1
  exact Fin.succAbove_right_injective (Fin.succ_inj.mp h1)
private lemma prod_lt_wickExtend {n : ℕ} (j : Fin (n + 1)) (τ : Equiv.Perm (Fin n))
    (F : Fin (n + 2) → Fin (n + 2) → ℂ) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 2) ↦ decide (i < wickExtend j τ i) = true),
        F i (wickExtend j τ i)) =
      F 0 j.succ * ∏ a ∈ Finset.univ.filter (fun a : Fin n ↦ decide (a < τ a) = true),
        F (j.succAbove a).succ (j.succAbove (τ a)).succ := by
  have h0 : wickExtend j τ 0 = j.succ := by
    rw [wickExtend, Equiv.Perm.mul_apply,
      Equiv.Perm.extendDomain_apply_not_subtype _ _ (·.1 rfl), Equiv.swap_apply_left]
  have hj : wickExtend j τ j.succ = 0 := by
    rw [wickExtend, Equiv.Perm.mul_apply,
      Equiv.Perm.extendDomain_apply_not_subtype _ _ (·.2 rfl), Equiv.swap_apply_right]
  simp only [Finset.prod_filter]; rw [Fin.prod_univ_succ, h0,
    ite_eq_left_iff.mpr fun h ↦ (h (decide_eq_true (Fin.succ_pos j))).elim]
  congr 1; rw [Fin.prod_univ_succAbove (fun i : Fin (n + 1) ↦
    if decide (i.succ < wickExtend j τ i.succ) = true then
      F i.succ (wickExtend j τ i.succ) else 1) j,
    hj, ite_eq_right_iff.mpr fun h ↦ by simp at h, one_mul]
  refine Finset.prod_congr rfl fun a _ ↦ ?_; rw [wickExtend_succAbove]
  simp only [decide_eq_true_eq, Fin.succ_lt_succ_iff, Fin.succAbove_lt_succAbove_iff]
private noncomputable def wickSumVec {n : ℕ} (v : Fin n → H × H) : ℂ :=
  ∑ σ ∈ Finset.univ.filter (IsListWickPairing (n := n)),
    ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ decide (i < σ i) = true), ⟪(v i).2, (v (σ i)).1⟫_ℂ
private lemma wickSumVec_succ_succ {n : ℕ} (v : Fin (n + 2) → H × H) :
    wickSumVec v = ∑ j : Fin (n + 1),
      ⟪(v 0).2, (v j.succ).1⟫_ℂ * wickSumVec (fun a ↦ v (j.succAbove a).succ) := by
  symm; simp_rw [wickSumVec, Finset.mul_sum]; rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun x _ ↦ wickExtend x.1 x.2)
    (fun σ hσ ↦ (wickPartner σ (Finset.mem_filter.mp hσ).2,
      wickContract σ (Finset.mem_filter.mp hσ).2))
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isListWickPairing_wickExtend x.1 (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).2⟩)
    (fun σ hσ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, isListWickPairing_wickContract σ (Finset.mem_filter.mp hσ).2⟩⟩)
    (fun ⟨j, τ⟩ hx ↦ wickContract_pair_wickExtend j τ
      (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).2)
    (fun σ hσ ↦ wickExtend_wickContract σ (Finset.mem_filter.mp hσ).2)
    (fun ⟨j, τ⟩ _ ↦ (prod_lt_wickExtend j τ (fun a b ↦ ⟪(v a).2, (v b).1⟫_ℂ)).symm)
private lemma wickSumVec_cast {m n : ℕ} (h : m = n) (v : Fin m → H × H) :
    wickSumVec v = wickSumVec (v ∘ Fin.cast h.symm) := by subst h; rfl
private lemma inner_fpVac_fpFieldWord_eq_sum_pairing_aux :
    ∀ (k : ℕ) (L : List (H × H)), L.length = k →
      ⟪((fpVac : FiniteParticleSubmodule H) : SymFock H),
        (fpFieldWord L fpVac : SymFock H)⟫_ℂ = wickSumVec L.get
  | 0, [], _ => by
    have h0 : Finset.univ.filter (IsListWickPairing (n := ([] : List (H × H)).length)) = {1} := by
      ext σ; simp [IsListWickPairing, Equiv.ext_iff]
    simp [wickSumVec, h0]
  | 1, [_], _ => by
    have h1 : Finset.univ.filter (IsListWickPairing (n := 1)) = ∅ := by
      ext σ; simp [IsListWickPairing, Fin.ext_iff]
    rw [inner_fpVac_fpFieldWord_cons]; simp [wickSumVec, h1]
  | _ + 1, [], h | 0, _ :: _, h | 1, _ :: _ :: _, h | _ + 2, [_], h => by simp at h
  | n + 2, p :: q :: M, hlen => by
    have hMn : M.length = n := by simpa using hlen
    subst hMn; rw [inner_fpVac_fpFieldWord_cons, wickSumVec_succ_succ (p :: q :: M).get]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlen_er : ((q :: M).eraseIdx j).length = M.length := List.length_eraseIdx_of_lt j.2
    rw [inner_fpVac_fpFieldWord_eq_sum_pairing_aux M.length ((q :: M).eraseIdx j) hlen_er,
      wickSumVec_cast hlen_er ((q :: M).eraseIdx j).get]
    have hfn : ((q :: M).eraseIdx j).get ∘ Fin.cast hlen_er.symm =
        fun a ↦ (p :: q :: M).get (j.succAbove a).succ := funext fun a ↦ by
      simp only [Function.comp_def, List.get_eq_getElem, List.getElem_eraseIdx]
      rcases lt_or_ge a.castSucc j with hlt | hle
      · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simp [show a.1 < j.1 from hlt]
      · rw [Fin.succAbove_of_le_castSucc _ _ hle]; simp [show ¬ a.1 < j.1 from Nat.not_lt.mpr hle]
    rw [hfn]
    simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ]
/-- Bosonic Wick theorem on `SymFock H`: vacuum expectation of any `fpFieldWord` equals the
sum over fixed-point-free involutions on `Fin L.length` of ordered contraction products. -/
theorem inner_fpVac_fpFieldWord_eq_sum_pairing (L : List (H × H)) :
    ⟪((fpVac : FiniteParticleSubmodule H) : SymFock H),
      (fpFieldWord L fpVac : SymFock H)⟫_ℂ =
      ∑ σ ∈ Finset.univ.filter (IsListWickPairing (n := L.length)),
        ∏ i ∈ Finset.univ.filter (fun i : Fin L.length ↦ decide (i < σ i) = true),
          ⟪(L.get i).2, (L.get (σ i)).1⟫_ℂ :=
  inner_fpVac_fpFieldWord_eq_sum_pairing_aux L.length L rfl

end BosonicWick

/-! ### Fock-Space Realization of Photon-Gaussian Class $\mathcal{F}$ -/

section PhotonGaussianFockBridge
variable {m : ℕ}

/-- Fock-space photon-Gaussian generator
$\prod_{k=0}^{m-1} (\mathbf{B}_{\mathrm{in}}^\ast(\eta^-_k) - \mathbf{B}_{\mathrm{in}}(\eta^+_k))$
on `FiniteParticleSubmodule (MultiWavePacket (Fin m))`. -/
noncomputable def fockPhotonGaussianOp (ηMinus ηPlus : Fin m → MultiWavePacket (Fin m)) :
    FiniteParticleSubmodule (MultiWavePacket (Fin m)) →ₗ[ℂ]
      FiniteParticleSubmodule (MultiWavePacket (Fin m)) :=
  fpFieldWord ((List.finRange m).map fun k ↦ (ηMinus k, -ηPlus k))
/-- Frequency-domain doubled-up pulse matrix $\Delta(\hat{\eta}^-, \hat{\eta}^+)$. -/
noncomputable def photonFieldFreqMat (ηMinus ηPlus : Fin m → MultiWavePacket (Fin m)) (s : ℂ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
  let φM := fun k : Fin m ↦ multiFourierUnitary (Fin m) (ηMinus k)
  let φP := fun k : Fin m ↦ multiFourierUnitary (Fin m) (ηPlus k)
  fromBlocks (Matrix.of fun j k ↦ (φM k).ofLp j (s.im / (2 * Real.pi)))
    (Matrix.of fun j k ↦ (φP k).ofLp j (s.im / (2 * Real.pi)))
    (conjMat (Matrix.of fun j k ↦ (φP k).ofLp j ((star s).im / (2 * Real.pi))))
    (conjMat (Matrix.of fun j k ↦ (φM k).ofLp j ((star s).im / (2 * Real.pi))))
/-- `photonFieldFreqMat ηMinus ηPlus` satisfies frequency-domain doubled-up symmetry. -/
theorem isFreqDoubledUp_photonFieldFreqMat (ηMinus ηPlus : Fin m → MultiWavePacket (Fin m)) :
    IsFreqDoubledUp (photonFieldFreqMat ηMinus ηPlus) := fun s ↦ by
  simp only [photonFieldFreqMat, swapDiag_def, star_star s, conjMat_fromBlocks, conjMat_conjMat,
    fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
    zero_add, add_zero]
private lemma integrable_conj_mul_wavePacket (f g : WavePacket) :
    Integrable (fun ν : ℝ ↦ star (f ν) * g ν) volume :=
  (L2.integrable_inner (𝕜 := ℂ) f g).congr <| Eventually.of_forall fun ν ↦ by
    change ⟪f ν, g ν⟫_ℂ = star (f ν) * g ν; rw [RCLike.inner_apply, Complex.star_def, mul_comm]
private lemma inner_multiFourier_ofLp_sum (u v : MultiWavePacket (Fin m)) :
    ∑ j : Fin m, ∫ ν : ℝ, star ((multiFourierUnitary (Fin m) u).ofLp j ν) *
      (multiFourierUnitary (Fin m) v).ofLp j ν = ⟪u, v⟫_ℂ := by
  rw [← LinearIsometryEquiv.inner_map_map (multiFourierUnitary (Fin m)) u v, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [L2.inner_def]; refine integral_congr_ae <| Eventually.of_forall fun ν ↦ ?_
  change star _ * _ = ⟪_, _⟫_ℂ; rw [RCLike.inner_apply, Complex.star_def, mul_comm]
/-- Entrywise integrability and Gram-block formula for `photonGaussianCorrMat` on vacuum. -/
theorem photonGaussianCorrMat_photonFieldFreqMat_vacuum
    (ηMinus ηPlus : Fin m → MultiWavePacket (Fin m)) :
    (∀ p q, Integrable (fun ν : ℝ ↦
      photonGaussianIntegrand (photonFieldFreqMat ηMinus ηPlus) (vacuumFieldCov (Fin m)) ν p q)
        volume) ∧
    photonGaussianCorrMat (photonFieldFreqMat ηMinus ηPlus) (vacuumFieldCov (Fin m)) =
      fromBlocks (Matrix.of fun p q ↦ ⟪ηMinus p, ηMinus q⟫_ℂ)
        (Matrix.of fun p q ↦ ⟪ηMinus p, ηPlus q⟫_ℂ)
        (Matrix.of fun p q ↦ ⟪ηPlus p, ηMinus q⟫_ℂ)
        (Matrix.of fun p q ↦ ⟪ηPlus p, ηPlus q⟫_ℂ) := by
  let φM := fun k : Fin m ↦ multiFourierUnitary (Fin m) (ηMinus k)
  let φP := fun k : Fin m ↦ multiFourierUnitary (Fin m) (ηPlus k)
  have hint_pt : ∀ ν : ℝ,
      photonGaussianIntegrand (photonFieldFreqMat ηMinus ηPlus) (vacuumFieldCov (Fin m)) ν =
        fromBlocks (Matrix.of fun p q ↦ ∑ j : Fin m, star ((φM p).ofLp j ν) * (φM q).ofLp j ν)
          (Matrix.of fun p q ↦ ∑ j : Fin m, star ((φM p).ofLp j ν) * (φP q).ofLp j ν)
          (Matrix.of fun p q ↦ ∑ j : Fin m, star ((φP p).ofLp j ν) * (φM q).ofLp j ν)
          (Matrix.of fun p q ↦ ∑ j : Fin m, star ((φP p).ofLp j ν) * (φP q).ofLp j ν) :=
    fun ν ↦ by
      change (photonFieldFreqMat ηMinus ηPlus (Complex.I * ((2 * Real.pi * ν : ℝ) : ℂ)))ᴴ *
        jDiag (Fin m) * (fromBlocks 1 0 0 0) * jDiag (Fin m) *
        photonFieldFreqMat ηMinus ηPlus (Complex.I * ((2 * Real.pi * ν : ℝ) : ℂ)) = _
      simp only [photonFieldFreqMat, jDiag_def,
        show (Complex.I * ((2 * Real.pi * ν : ℝ) : ℂ)).im / (2 * Real.pi) = ν by
          simp [mul_div_cancel_left₀ ν Real.two_pi_pos.ne'],
        fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.mul_one, add_zero, zero_add]
      ext (p | p) (q | q) <;> simp [Matrix.mul_apply, conjTranspose_apply, φM, φP]
  refine ⟨fun p q ↦ ?_, ?_⟩
  · simp_rw [hint_pt]; rcases p with p | p <;> rcases q with q | q <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        of_apply] <;> exact integrable_finsetSum _ fun j _ ↦ integrable_conj_mul_wavePacket _ _
  · ext (p | p) (q | q) <;> change (∫ ν : ℝ, photonGaussianIntegrand _ _ ν _ _) = _ <;>
      simp_rw [hint_pt] <;> simp only [of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂] <;>
      rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ integrable_conj_mul_wavePacket _ _] <;>
      exact inner_multiFourier_ofLp_sum _ _
private def wickSlotEquiv (m : ℕ) : Fin (m + m) ≃ Fin m ⊕ Fin m where
  toFun i := if h : i.1 < m then Sum.inl ⟨m - 1 - i.1, by omega⟩ else Sum.inr ⟨i.1 - m, by omega⟩
  invFun | Sum.inl j => ⟨m - 1 - j.1, by omega⟩ | Sum.inr k => ⟨m + k.1, by omega⟩
  left_inv i := by dsimp only; split_ifs <;> (ext; dsimp only; omega)
  right_inv p := by
    rcases p with j | k <;> dsimp only <;> split_ifs with h <;>
      first | exfalso; omega | (congr 1; ext; dsimp only; omega)
private lemma wickSlotEquiv_lt_iff {m : ℕ} (i₁ i₂ : Fin (m + m)) :
    i₁ < i₂ ↔ wickLtBool (wickSlotEquiv m i₁) (wickSlotEquiv m i₂) = true := by
  dsimp only [wickSlotEquiv, Equiv.coe_fn_mk]
  by_cases h₁ : i₁.1 < m <;> by_cases h₂ : i₂.1 < m <;>
    simp only [h₁, h₂, ↓reduceDIte, wickLtBool_inl_inl, wickLtBool_inl_inr, wickLtBool_inr_inl,
      wickLtBool_inr_inr, decide_eq_true_eq, Fin.lt_def] <;>
    first
      | omega
      | exact iff_of_true (by omega) trivial
      | exact iff_of_false (by omega) Bool.false_ne_true
/-- Exact Fock-to-Gaussian-trace identity for `fockPhotonGaussianOp`:
$\| \prod_{k} (\mathbf{B}_{\mathrm{in}}^\ast(\eta^-_k) - \mathbf{B}_{\mathrm{in}}(\eta^+_k))
|\Phi_0\rangle \|^2 = \mathrm{Tr}[\rho_{\Delta(\hat\eta^-, \hat\eta^+), R_{\mathrm{vac}}}]$. -/
theorem norm_sq_fockPhotonGaussianOp_fpVac_eq_photonGaussianTrace
    (ηMinus ηPlus : Fin m → MultiWavePacket (Fin m)) :
    ((‖(fockPhotonGaussianOp ηMinus ηPlus fpVac : FieldFock (Fin m))‖ ^ 2 : ℝ) : ℂ) =
      photonGaussianTrace (photonFieldFreqMat ηMinus ηPlus) (vacuumFieldCov (Fin m)) := by
  rw [← inner_self_ofReal_norm_sq']
  let L₀ := (List.finRange m).map fun k ↦ (ηMinus k, -ηPlus k)
  let L := L₀.reverse.map (fun p ↦ (p.2, p.1)) ++ L₀
  have hlen : L.length = m + m := by simp [L, L₀]
  rw [show ⟪(fockPhotonGaussianOp ηMinus ηPlus fpVac : FieldFock (Fin m)),
      (fockPhotonGaussianOp ηMinus ηPlus fpVac : FieldFock (Fin m))⟫_ℂ =
      ⟪((fpVac : FiniteParticleSubmodule (MultiWavePacket (Fin m))) : FieldFock (Fin m)),
        (fpFieldWord L fpVac : FieldFock (Fin m))⟫_ℂ from
      fpFieldWord_adjoint_inner_eq L₀ L₀ fpVac fpVac, inner_fpVac_fpFieldWord_eq_sum_pairing L]
  have hC := (photonGaussianCorrMat_photonFieldFreqMat_vacuum ηMinus ηPlus).2
  let e : Fin L.length ≃ Fin m ⊕ Fin m := (Fin.castOrderIso hlen).toEquiv.trans (wickSlotEquiv m)
  have hget : ∀ a : Fin L.length, L.get a =
      match e a with | Sum.inl j => (-ηPlus j, ηMinus j) | Sum.inr k => (ηMinus k, -ηPlus k) :=
    fun a ↦ by
      simp only [e, Equiv.trans_apply, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply,
        Fin.val_cast, wickSlotEquiv, Equiv.coe_fn_mk, List.get_eq_getElem]
      change (L₀.reverse.map (fun p ↦ (p.2, p.1)) ++ L₀)[a.1] = _
      by_cases hi : a.1 < m
      · rw [List.getElem_append_left (by simp [L₀, hi])]
        simp [hi, L₀, List.getElem_map, List.getElem_reverse]
      · rw [List.getElem_append_right (by simp [L₀]; omega)]; simp [hi, L₀, List.getElem_map]
  change _ = ∑ σ ∈ Finset.univ.filter IsWickPairing, ∏ p ∈ Finset.univ.filter
    (fun p ↦ wickLtBool p (σ p) = true), wickContraction _ p (σ p)
  refine Finset.sum_equiv (Equiv.permCongr e) (fun σ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsListWickPairing]
    exact ⟨fun h p ↦ ⟨by simpa using congrArg e (h (e.symm p)).1,
      fun heq ↦ (h (e.symm p)).2 (e.injective (by simpa using heq))⟩,
      fun h i ↦ ⟨by simpa using congrArg e.symm (h (e i)).1,
      fun heq ↦ (h (e i)).2 (by simpa using congrArg e heq)⟩⟩) fun σ _ ↦ ?_
  refine Finset.prod_equiv e (fun i ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact ((Fin.castOrderIso hlen).lt_iff_lt).symm.trans (wickSlotEquiv_lt_iff _ _)) fun i _ ↦ ?_
  rw [hget i, hget (σ i)]; simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rcases e i with j | j <;> rcases e (σ i) with k | k <;>
    simp [wickContraction_inl_inl, wickContraction_inl_inr, wickContraction_inr_inl,
      wickContraction_inr_inr, hC, inner_neg_right, inner_neg_left]
/-- Passive steady-state scattering transforms `fockPhotonGaussianOp` by unitary pulse action. -/
theorem passiveFockScatter_fockPhotonGaussianOp [Fintype ι] [DecidableEq ι] [Fintype μ]
    [DecidableEq μ] (P : BosonicSLH ι (Fin m) μ) (hP : P.IsPassive)
    (hH : P.toQuadratureSLH.IsHurwitzStable) (ηMinus ηPlus : Fin m → MultiWavePacket (Fin m)) :
    passiveFockScatter P hP hH (fockPhotonGaussianOp ηMinus ηPlus fpVac : FieldFock (Fin m)) =
      (fockPhotonGaussianOp (fun k ↦ passiveScatterUnitary P hP hH (ηMinus k))
        (fun k ↦ passiveScatterUnitary P hP hH (ηPlus k)) fpVac : FieldFock (Fin m)) ∧
    ‖passiveFockScatter P hP hH (fockPhotonGaussianOp ηMinus ηPlus fpVac : FieldFock (Fin m))‖ =
      ‖(fockPhotonGaussianOp ηMinus ηPlus fpVac : FieldFock (Fin m))‖ := by
  let U := passiveScatterUnitary P hP hH; refine ⟨?_, LinearIsometryEquiv.norm_map _ _⟩
  change (fpSecondQuant U (fockPhotonGaussianOp ηMinus ηPlus fpVac) : FieldFock (Fin m)) = _
  rw [fockPhotonGaussianOp, fpSecondQuant_fpFieldWord U, fpSecondQuant_fpVac, List.map_map]
  exact congrArg (fun M ↦ ((fpFieldWord M fpVac :
    FiniteParticleSubmodule (MultiWavePacket (Fin m))) : FieldFock (Fin m)))
    (by ext p; simp [Function.comp_def, map_neg, U])
/-- Under `passiveScatterUnitary P hP hH`, `photonFieldFreqMat` transforms by left multiplication by
`bosTF P`. -/
theorem photonFieldFreqMat_passiveScatterUnitary [Fintype ι] [DecidableEq ι] [Fintype μ]
    [DecidableEq μ] (P : BosonicSLH ι (Fin m) μ) (hP : P.IsPassive)
    (hH : P.toQuadratureSLH.IsHurwitzStable) (ηMinus ηPlus : Fin m → MultiWavePacket (Fin m)) :
    ∀ᵐ ν : ℝ ∂volume,
      photonFieldFreqMat (fun k ↦ passiveScatterUnitary P hP hH (ηMinus k))
        (fun k ↦ passiveScatterUnitary P hP hH (ηPlus k))
        (Complex.I * ((2 * Real.pi * ν : ℝ) : ℂ)) =
      bosTF P (Complex.I * ((2 * Real.pi * ν : ℝ) : ℂ)) *
        photonFieldFreqMat ηMinus ηPlus (Complex.I * ((2 * Real.pi * ν : ℝ) : ℂ)) := by
  have hae : ∀ (η : MultiWavePacket (Fin m)) (j : Fin m), ∀ᵐ ν : ℝ ∂volume,
      (multiFourierUnitary (Fin m) (passiveScatterUnitary P hP hH η)).ofLp j ν =
      (pasTF P (Complex.I * ((2 * Real.pi * ν : ℝ) : ℂ)) *ᵥ
        fun l ↦ (multiFourierUnitary (Fin m) η).ofLp l ν) j := fun η j ↦ by
    rw [multiFourierUnitary_passiveScatterUnitary]
    exact coeFn_passiveFreqScatter P hP hH (multiFourierUnitary (Fin m) η) j
  have hneg : ∀ (η : MultiWavePacket (Fin m)) (j : Fin m), ∀ᵐ ν : ℝ ∂volume,
      (multiFourierUnitary (Fin m) (passiveScatterUnitary P hP hH η)).ofLp j (-ν) =
      (pasTF P (Complex.I * ((2 * Real.pi * (-ν) : ℝ) : ℂ)) *ᵥ
        fun l ↦ (multiFourierUnitary (Fin m) η).ofLp l (-ν)) j := fun η j ↦
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae (hae η j)
  filter_upwards [eventually_all.mpr fun p : Fin m × Fin m ↦ hae (ηMinus p.1) p.2,
    eventually_all.mpr fun p : Fin m × Fin m ↦ hae (ηPlus p.1) p.2,
    eventually_all.mpr fun p : Fin m × Fin m ↦ hneg (ηMinus p.1) p.2,
    eventually_all.mpr fun p : Fin m × Fin m ↦ hneg (ηPlus p.1) p.2] with ν hm hp hnm hnp
  let s : ℂ := Complex.I * ((2 * Real.pi * ν : ℝ) : ℂ)
  have hs_im : s.im / (2 * Real.pi) = ν := by simp [s, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  have hss_im : (star s).im / (2 * Real.pi) = -ν := by
    rw [Complex.star_def, Complex.conj_im, neg_div, hs_im]
  have hstar_s : star s = Complex.I * ((2 * Real.pi * (-ν) : ℝ) : ℂ) := by
    simp only [s, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
  have htf := transferMatrix_passive_eq_fromBlocks P hP s
    (isUnit_sub_passiveA_of_re_nonneg P hP hH (by simp [s]))
    (isUnit_sub_passiveA_of_re_nonneg P hP hH (by simp [s]))
  change photonFieldFreqMat _ _ s =
    transferMatrix (sysA P) (sysB P) (sysC P) (sysD P) s * photonFieldFreqMat _ _ s
  rw [htf]; simp only [photonFieldFreqMat, hs_im, hss_im, fromBlocks_multiply, Matrix.zero_mul,
    add_zero, zero_add]
  ext (j | j) (k | k)
  · simp only [fromBlocks_apply₁₁, Matrix.mul_apply, of_apply]; exact hm (k, j)
  · simp only [fromBlocks_apply₁₂, Matrix.mul_apply, of_apply]; exact hp (k, j)
  · simp only [fromBlocks_apply₂₁, conjMat_def, Matrix.mul_apply, Matrix.map_apply, of_apply]
    have h0 := congrArg star (hnp (k, j)); rw [← hstar_s] at h0; simpa [mulVec, dotProduct] using h0
  · simp only [fromBlocks_apply₂₂, conjMat_def, Matrix.mul_apply, Matrix.map_apply, of_apply]
    have h0 := congrArg star (hnm (k, j)); rw [← hstar_s] at h0; simpa [mulVec, dotProduct] using h0
/-- Any unit-norm `fockPhotonGaussianOp ηMinus ηPlus fpVac` yields a valid photon-Gaussian state. -/
theorem isPhotonGaussianState_fockPhotonGaussianOp
    (ηMinus ηPlus : Fin m → MultiWavePacket (Fin m))
    (hnorm : ‖(fockPhotonGaussianOp ηMinus ηPlus fpVac : FieldFock (Fin m))‖ = 1) :
    IsPhotonGaussianState (photonFieldFreqMat ηMinus ηPlus) (vacuumFieldCov (Fin m)) := by
  have hint := photonGaussianCorrMat_photonFieldFreqMat_vacuum ηMinus ηPlus
  refine ⟨isFreqDoubledUp_photonFieldFreqMat ηMinus ηPlus, isGaussianFieldCov_vacuumFieldCov,
    hint.1, ?_⟩
  rw [← norm_sq_fockPhotonGaussianOp_fpVac_eq_photonGaussianTrace, hnorm]; norm_num
/-- Coherent-state eigenvalue action `annihilOp α (weylOp α vacuum) = ‖α‖^2 • weylOp α vacuum`. -/
theorem coherentState_annihilOp_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (α : H) : ∃ hdom : weylOp α (vacuum : SymFock H) ∈ (numberOpSqrt (H := H)).domain,
      annihilOp α ⟨weylOp α vacuum, hdom⟩ = ((‖α‖ ^ 2 : ℝ) : ℂ) • weylOp α vacuum := by
  rw [weylOp_vacuum_eq_coherentState]; refine ⟨coherentState_mem_numberOpSqrt_domain α, ?_⟩
  let c : ℂ := Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2)
  have hsm := (annihilOp α).map_smul c ⟨expVec α, expVec_mem_numberOpSqrt_domain α⟩
  have hsub : (⟨coherentState α, coherentState_mem_numberOpSqrt_domain α⟩ :
      (annihilOp α).domain) = c • ⟨expVec α, expVec_mem_numberOpSqrt_domain α⟩ :=
    Subtype.ext (coherentState_def α)
  change ((annihilOp α ⟨coherentState α, _⟩ : SymFock H)) = _; rw [hsub, hsm]
  change c • (annihilOp α ⟨expVec α, expVec_mem_numberOpSqrt_domain α⟩ : SymFock H) = _
  rw [annihilOp_expVec α α, ← inner_self_ofReal_norm_sq', smul_comm, ← coherentState_def]

end PhotonGaussianFockBridge

/-! ### Part B: Multi-Channel Multi-Photon Fock States and Full Time-Domain Transfer -/

section MultiChannelFockStates
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma annihilOp_castDom (f : H) {Ψ Φ : SymFock H}
    (hΨ : Ψ ∈ (numberOpSqrt (H := H)).domain) (hΦ : Φ ∈ (numberOpSqrt (H := H)).domain)
    (heq : Ψ = Φ) : annihilOp f ⟨Ψ, hΨ⟩ = annihilOp f ⟨Φ, hΦ⟩ :=
  congrArg (fun x : (numberOpSqrt (H := H)).domain ↦ annihilOp f x) (Subtype.ext heq)
private lemma createOp_castDom (f : H) {Ψ Φ : SymFock H}
    (hΨ : Ψ ∈ (numberOpSqrt (H := H)).domain) (hΦ : Φ ∈ (numberOpSqrt (H := H)).domain)
    (heq : Ψ = Φ) : createOp f ⟨Ψ, hΨ⟩ = createOp f ⟨Φ, hΦ⟩ :=
  congrArg (fun x : (numberOpSqrt (H := H)).domain ↦ createOp f x) (Subtype.ext heq)
private lemma inner_createOp_left (f : H) {Ψ Φ : SymFock H}
    (hΨ : Ψ ∈ (numberOpSqrt (H := H)).domain) (hΦ : Φ ∈ (numberOpSqrt (H := H)).domain) :
    ⟪(createOp f ⟨Ψ, hΨ⟩ : SymFock H), Φ⟫_ℂ = ⟪Ψ, (annihilOp f ⟨Φ, hΦ⟩ : SymFock H)⟫_ℂ := by
  have h2 := congrArg (starRingEnd ℂ) (inner_annihilOp_eq_inner_createOp f ⟨Φ, hΦ⟩ ⟨Ψ, hΨ⟩).symm
  rwa [inner_conj_symm, inner_conj_symm] at h2
private lemma inner_createOp_right (f : H) {Ψ Φ : SymFock H}
    (hΨ : Ψ ∈ (numberOpSqrt (H := H)).domain) (hΦ : Φ ∈ (numberOpSqrt (H := H)).domain) :
    ⟪Ψ, (createOp f ⟨Φ, hΦ⟩ : SymFock H)⟫_ℂ = ⟪(annihilOp f ⟨Ψ, hΨ⟩ : SymFock H), Φ⟫_ℂ :=
  (inner_annihilOp_eq_inner_createOp f ⟨Ψ, hΨ⟩ ⟨Φ, hΦ⟩).symm
private lemma fockCreateList_nil_eq_vacuum : fockCreateList ([] : List H) = vacuum := by
  rw [fockCreateList_unfold, symSectorCreateList_nil, vacuum_def]; rfl
/-- Fock-space pullback formula for `annihilOp f` on `fockCreateList L`. -/
theorem annihilOp_fockCreateList (f : H) : ∀ (L : List H),
    annihilOp f ⟨fockCreateList L, fockCreateList_mem_numberOpSqrt_domain L⟩ =
      ∑ i : Fin L.length, ⟪f, L.get i⟫_ℂ • fockCreateList (L.eraseIdx i)
  | [] => by
    rw [annihilOp_castDom f _ vacuum_mem_numberOpSqrt_domain fockCreateList_nil_eq_vacuum,
      annihilOp_vacuum]; simp
  | g :: L => by
    have hdom : fockCreateList L ∈ (numberOp (H := H)).domain := by
      rw [fockCreateList_unfold, numberOp_def, fockWeightOp_domain]
      exact sectorIncl_mem_fockWeightDomain _ L.length (symSectorCreateList L)
    have hccr := annihilOp_createOp_sub_createOp_annihilOp f g hdom
    have h1 := annihilOp_castDom f (fockCreateList_mem_numberOpSqrt_domain (g :: L))
      (createOp_mem_numberOpSqrt_domain g hdom) (fockCreateList_cons g L)
    let T : Fin L.length → (createOp g).domain := fun i ↦
      ⟨fockCreateList (L.eraseIdx i), fockCreateList_mem_numberOpSqrt_domain _⟩
    have hsum_dom : ∑ i : Fin L.length, ⟪f, L.get i⟫_ℂ • fockCreateList (L.eraseIdx i) ∈
        (numberOpSqrt (H := H)).domain :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (T i).2
    have hsub : (⟨∑ i : Fin L.length, ⟪f, L.get i⟫_ℂ • fockCreateList (L.eraseIdx i),
        hsum_dom⟩ : (createOp g).domain) = ∑ i : Fin L.length, ⟪f, L.get i⟫_ℂ • T i :=
      Subtype.ext (by rw [Submodule.coe_sum ((createOp g).domain)]; rfl)
    have hcr_sum : createOp g ⟨∑ i : Fin L.length, ⟪f, L.get i⟫_ℂ • fockCreateList (L.eraseIdx i),
        hsum_dom⟩ = ∑ i : Fin L.length, ⟪f, L.get i⟫_ℂ • fockCreateList (g :: L.eraseIdx i) := by
      change (createOp g).toFun ⟨_, hsum_dom⟩ = _; rw [hsub, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [(createOp g).toFun.map_smul]
      exact congrArg (⟪f, L.get i⟫_ℂ • ·) (fockCreateList_cons g _).symm
    have h2 := createOp_castDom g (annihilOp_mem_numberOpSqrt_domain f hdom)
      hsum_dom (annihilOp_fockCreateList f L)
    rw [h1, sub_eq_iff_eq_add.mp hccr, h2, hcr_sum]
    refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ ↦ by simp)
/-- Inner product of two appended creation lists factorizes over orthogonal blocks. -/
theorem inner_fockCreateList_append_of_orthogonal :
    ∀ (L₁ L₂ M₁ M₂ : List H),
      (∀ a ∈ L₁ ++ M₁, ∀ b ∈ L₂ ++ M₂, ⟪a, b⟫_ℂ = 0) →
      ⟪fockCreateList (L₁ ++ L₂), fockCreateList (M₁ ++ M₂)⟫_ℂ =
        ⟪fockCreateList L₁, fockCreateList M₁⟫_ℂ * ⟪fockCreateList L₂, fockCreateList M₂⟫_ℂ
  | [], L₂, [], M₂, _ => by
    rw [List.nil_append, List.nil_append, fockCreateList_nil_eq_vacuum, inner_vacuum_self, one_mul]
  | [], L₂, g :: M₁, M₂, horth => by
    have hann0 :
        annihilOp g ⟨fockCreateList L₂, fockCreateList_mem_numberOpSqrt_domain L₂⟩ = 0 := by
      rw [annihilOp_fockCreateList]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [horth g List.mem_cons_self (L₂.get i) (List.mem_append_left _ (List.get_mem _ i)),
        zero_smul]
    have hadj : ⟪fockCreateList L₂, fockCreateList (g :: (M₁ ++ M₂))⟫_ℂ = 0 := by
      rw [fockCreateList_cons]
      change ⟪_, (createOp g ⟨fockCreateList (M₁ ++ M₂), _⟩ : SymFock H)⟫_ℂ = 0
      rw [inner_createOp_right g (fockCreateList_mem_numberOpSqrt_domain L₂)
        (fockCreateList_mem_numberOpSqrt_domain (M₁ ++ M₂)), hann0, inner_zero_left]
    have hleft0 : ⟪fockCreateList [], fockCreateList (g :: M₁)⟫_ℂ = 0 := by
      rw [fockCreateList_nil_eq_vacuum, fockCreateList_cons]
      change ⟪_, (createOp g ⟨fockCreateList M₁, _⟩ : SymFock H)⟫_ℂ = 0
      rw [inner_createOp_right g vacuum_mem_numberOpSqrt_domain
        (fockCreateList_mem_numberOpSqrt_domain M₁), annihilOp_vacuum, inner_zero_left]
    rw [List.nil_append, List.cons_append, hadj, hleft0, zero_mul]
  | f :: L₁, L₂, M₁, M₂, horth => by
    have hadj1 : ⟪fockCreateList ((f :: L₁) ++ L₂), fockCreateList (M₁ ++ M₂)⟫_ℂ =
        ⟪fockCreateList (L₁ ++ L₂), (annihilOp f ⟨fockCreateList (M₁ ++ M₂),
          fockCreateList_mem_numberOpSqrt_domain _⟩ : SymFock H)⟫_ℂ := by
      rw [List.cons_append, fockCreateList_cons]
      exact inner_createOp_left f (fockCreateList_mem_numberOpSqrt_domain _)
        (fockCreateList_mem_numberOpSqrt_domain _)
    have hadj2 : ⟪fockCreateList (f :: L₁), fockCreateList M₁⟫_ℂ =
        ⟪fockCreateList L₁, (annihilOp f ⟨fockCreateList M₁,
          fockCreateList_mem_numberOpSqrt_domain _⟩ : SymFock H)⟫_ℂ := by
      rw [fockCreateList_cons]
      exact inner_createOp_left f (fockCreateList_mem_numberOpSqrt_domain _)
        (fockCreateList_mem_numberOpSqrt_domain _)
    rw [hadj1, hadj2, annihilOp_fockCreateList, annihilOp_fockCreateList,
      inner_sum, inner_sum, Finset.sum_mul]
    have hlen : (M₁ ++ M₂).length = M₁.length + M₂.length := List.length_append
    have heq_sum : (∑ i : Fin (M₁ ++ M₂).length, ⟪fockCreateList (L₁ ++ L₂),
        ⟪f, (M₁ ++ M₂).get i⟫_ℂ • fockCreateList ((M₁ ++ M₂).eraseIdx i)⟫_ℂ) =
        ∑ i : Fin (M₁.length + M₂.length), ⟪fockCreateList (L₁ ++ L₂),
          ⟪f, (M₁ ++ M₂).get ((Fin.castOrderIso hlen).symm i)⟫_ℂ •
            fockCreateList ((M₁ ++ M₂).eraseIdx ((Fin.castOrderIso hlen).symm i))⟫_ℂ :=
      Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv _ _ fun i ↦ by simp
    rw [heq_sum, Fin.sum_univ_add, show (∑ j : Fin M₂.length, ⟪fockCreateList (L₁ ++ L₂),
        ⟪f, (M₁ ++ M₂).get ((Fin.castOrderIso hlen).symm (Fin.natAdd M₁.length j))⟫_ℂ •
          fockCreateList ((M₁ ++ M₂).eraseIdx
            ((Fin.castOrderIso hlen).symm (Fin.natAdd M₁.length j)))⟫_ℂ) = 0 from
      Finset.sum_eq_zero fun j _ ↦ by
        have hm : (M₁ ++ M₂).get ((Fin.castOrderIso hlen).symm (Fin.natAdd M₁.length j)) ∈ M₂ := by
          simp [List.get_eq_getElem, List.getElem_append_right]
        rw [horth f (List.mem_append_left _ List.mem_cons_self) _ (List.mem_append_right _ hm),
          zero_smul, inner_zero_right], add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hg : (M₁ ++ M₂).get ((Fin.castOrderIso hlen).symm (Fin.castAdd M₂.length i)) =
        M₁.get i := by simp [List.get_eq_getElem, List.getElem_append_left i.2]
    have he : (M₁ ++ M₂).eraseIdx ((Fin.castOrderIso hlen).symm (Fin.castAdd M₂.length i)) =
        M₁.eraseIdx i ++ M₂ := by simpa using List.eraseIdx_append_of_lt_length i.2 (l' := M₂)
    rw [hg, he, inner_smul_right, inner_smul_right, mul_assoc]; congr 1
    exact inner_fockCreateList_append_of_orthogonal L₁ L₂ (M₁.eraseIdx i) M₂ fun a ha b hb ↦
      horth a (by rcases List.mem_append.mp ha with h1 | h2
                  · exact List.mem_append_left _ (List.mem_cons_of_mem f h1)
                  · exact List.mem_append_right _ (List.mem_of_mem_eraseIdx h2)) b hb
/-- Isometric linear maps preserve inner products of `fockCreateList` states. -/
theorem inner_fockCreateList_map_isometry {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] (U : H →ₗᵢ[ℂ] H') :
    ∀ L M : List H,
      ⟪fockCreateList (L.map U), fockCreateList (M.map U)⟫_ℂ =
        ⟪fockCreateList L, fockCreateList M⟫_ℂ
  | [], [] => by
    rw [List.map_nil, fockCreateList_nil_eq_vacuum, fockCreateList_nil_eq_vacuum,
      inner_vacuum_self, inner_vacuum_self]
  | [], g :: M => by
    rw [List.map_nil, List.map_cons, fockCreateList_cons, fockCreateList_cons,
      fockCreateList_nil_eq_vacuum, fockCreateList_nil_eq_vacuum]
    change ⟪_, (createOp (U g) ⟨fockCreateList (M.map U), _⟩ : SymFock H')⟫_ℂ =
      ⟪_, (createOp g ⟨fockCreateList M, _⟩ : SymFock H)⟫_ℂ
    rw [inner_createOp_right (U g) vacuum_mem_numberOpSqrt_domain
        (fockCreateList_mem_numberOpSqrt_domain (M.map U)),
      inner_createOp_right g vacuum_mem_numberOpSqrt_domain
        (fockCreateList_mem_numberOpSqrt_domain M),
      annihilOp_vacuum, annihilOp_vacuum, inner_zero_left, inner_zero_left]
  | f :: L, M => by
    rw [List.map_cons, fockCreateList_cons, fockCreateList_cons]
    change ⟪(createOp (U f) ⟨fockCreateList (L.map U), _⟩ : SymFock H'), _⟫_ℂ =
      ⟪(createOp f ⟨fockCreateList L, _⟩ : SymFock H), _⟫_ℂ
    rw [inner_createOp_left (U f) (fockCreateList_mem_numberOpSqrt_domain (L.map U))
        (fockCreateList_mem_numberOpSqrt_domain (M.map U)),
      inner_createOp_left f (fockCreateList_mem_numberOpSqrt_domain L)
        (fockCreateList_mem_numberOpSqrt_domain M),
      annihilOp_fockCreateList, annihilOp_fockCreateList, inner_sum, inner_sum]
    refine Fintype.sum_equiv (Fin.castOrderIso (List.length_map _)).toEquiv _ _ fun i ↦ ?_
    simp only [List.get_eq_getElem, List.getElem_map, LinearIsometry.inner_map_map,
      List.eraseIdx_map, inner_smul_right, Fin.castOrderIso]
    congr 1; exact inner_fockCreateList_map_isometry U L (M.eraseIdx i)
/-- General $m$-channel multi-photon Fock state (`eq:general_state_-1`–`eq:general_state_0`). -/
noncomputable def fockMultiChannelState {m : ℕ} (L : Fin m → List WavePacket) : FieldFock (Fin m) :=
  fockCreateList ((List.finRange m).flatMap fun j ↦ (L j).map (channelWavePacket j))
/-- Channel-norm factorization identity `eq:general_state_0`. -/
theorem norm_sq_fockMultiChannelState {m : ℕ} (L : Fin m → List WavePacket) :
    ‖fockMultiChannelState L‖ ^ 2 = ∏ j : Fin m, ‖fockCreateList (L j)‖ ^ 2 := by
  have himg : ∀ (K : List (Fin m)), K.Nodup →
      ‖fockCreateList (K.flatMap fun j ↦ (L j).map (channelWavePacket j))‖ ^ 2 =
        (K.map fun j ↦ ‖fockCreateList (L j)‖ ^ 2).prod := by
    intro K hK; induction K with
    | nil =>
      rw [List.flatMap_nil, fockCreateList_nil_eq_vacuum, norm_vacuum, one_pow, List.map_nil,
        List.prod_nil]
    | cons j K ih =>
      rcases List.nodup_cons.mp hK with ⟨hj, hK'⟩
      rw [List.flatMap_cons, List.map_cons, List.prod_cons]
      have horth : ∀ a ∈ (L j).map (channelWavePacket j) ++ (L j).map (channelWavePacket j),
          ∀ b ∈ K.flatMap (fun k ↦ (L k).map (channelWavePacket k)) ++
            K.flatMap (fun k ↦ (L k).map (channelWavePacket k)), ⟪a, b⟫_ℂ = 0 := fun a ha b hb ↦ by
        rcases List.mem_map.mp ((List.mem_append.mp ha).elim id id) with ⟨f, _, rfl⟩
        rcases List.mem_flatMap.mp ((List.mem_append.mp hb).elim id id) with ⟨k, hk, hbk⟩
        rcases List.mem_map.mp hbk with ⟨g, _, rfl⟩
        simp [inner_channelWavePacket, show j ≠ k from fun h ↦ hj (h ▸ hk)]
      let Uj : WavePacket →ₗᵢ[ℂ] MultiWavePacket (Fin m) :=
        { toFun := channelWavePacket j
          map_add' := fun x y ↦ by
            rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
            apply Complex.ofReal_injective
            simp only [← inner_self_ofReal_norm_sq', inner_sub_left, inner_sub_right,
              inner_add_left, inner_add_right, inner_channelWavePacket, ↓reduceIte,
              Complex.ofReal_zero]
            ring
          map_smul' := fun c x ↦ by
            rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
            apply Complex.ofReal_injective
            simp only [← inner_self_ofReal_norm_sq', inner_sub_left, inner_sub_right,
              inner_smul_left, inner_smul_right, inner_channelWavePacket, ↓reduceIte,
              Complex.ofReal_zero, RingHom.id_apply]
            ring
          norm_map' := norm_channelWavePacket j }
      have hre := congrArg Complex.re
        ((inner_fockCreateList_append_of_orthogonal _ _ _ _ horth).trans
          (congrArg (· * _) (inner_fockCreateList_map_isometry Uj (L j) (L j))))
      simp only [inner_self_ofReal_norm_sq', ← Complex.ofReal_mul, Complex.ofReal_re] at hre
      rw [hre, ih hK']
  rw [fockMultiChannelState, himg (List.finRange m) (List.nodup_finRange m), Fin.prod_univ_def]
/-- Explicit bosonic normalization $\|(a^\ast(f))^d |\Phi_0\rangle\|^2 = d! \|f\|^{2d}$. -/
theorem norm_sq_fockCreateList_replicate (d : ℕ) (f : H) :
    ‖fockCreateList (List.replicate d f)‖ ^ 2 = (d.factorial : ℝ) * ‖f‖ ^ (2 * d) := by
  have hrec : ∀ k : ℕ, HEq (symSectorCreateList (List.replicate k f))
      (((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) • symPow k f) := fun k ↦ by
    induction k with
    | zero =>
      rw [List.replicate_zero, symSectorCreateList_nil, Nat.factorial_zero, Nat.cast_one,
        Real.sqrt_one, Complex.ofReal_one, one_smul, symPow_zero_eq_const (0 : H) f]
    | succ k ih =>
      have hfn : ∀ {a b : ℕ} (h : a = b) (x : SymSector H a) (y : SymSector H b),
          HEq x y → HEq (createSector a f x) (createSector b f y) := by
        rintro a _ rfl x y hxy; rw [eq_of_heq hxy]
      have hstep : createSector k f (((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) • symPow k f) =
          ((Real.sqrt ((k + 1).factorial : ℝ) : ℝ) : ℂ) • symPow (k + 1) f := by
        rw [(createSector k f).map_smul, createSector_symPow_self, smul_smul,
          ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _), Nat.factorial_succ,
          mul_comm (k + 1) k.factorial]; push_cast; rfl
      rw [List.replicate_succ, symSectorCreateList_cons]
      exact (hfn List.length_replicate _ _ ih).trans (heq_of_eq hstep)
  have hnorm_heq : ∀ {a b : ℕ} {x : SymSector H a} {y : SymSector H b},
      a = b → HEq x y → ‖x‖ = ‖y‖ := by rintro a _ x y rfl hxy; rw [eq_of_heq hxy]
  have h1 : ‖fockCreateList (List.replicate d f)‖ = Real.sqrt (d.factorial : ℝ) * ‖f‖ ^ d := by
    rw [fockCreateList_unfold, norm_sectorIncl, hnorm_heq List.length_replicate (hrec d),
      norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_symPow]
  rw [h1, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm d 2]
/-- Explicit normalized multi-channel Fock state has unit norm when each channel is nonzero. -/
theorem norm_normalizedMultiChannelState_eq_one {m : ℕ} (L : Fin m → List WavePacket)
    (hL : ∀ j : Fin m, fockCreateList (L j) ≠ 0) :
    ‖(∏ j : Fin m, ((Real.sqrt (‖fockCreateList (L j)‖ ^ 2))⁻¹ : ℂ)) •
        fockMultiChannelState L‖ = 1 := by
  have hpos : ∀ j : Fin m, 0 < ‖fockCreateList (L j)‖ := fun j ↦ norm_pos_iff.mpr (hL j)
  rw [norm_smul, norm_prod]; simp_rw [norm_inv, Complex.norm_real, Real.sqrt_sq (norm_nonneg _),
    Real.norm_of_nonneg (norm_nonneg _)]
  refine (sq_eq_one_iff.mp ?_).resolve_right (ne_of_gt (lt_of_lt_of_le (by norm_num)
    (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))))
  rw [mul_pow, ← Finset.prod_pow, norm_sq_fockMultiChannelState, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ ↦ by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (hpos j).ne')]
/-- Passive steady-state Fock scattering preserves norm and scatters `fockMultiChannelState L`. -/
theorem passiveFockScatter_fockMultiChannelState [Fintype ι] [DecidableEq ι] [Fintype μ]
    [DecidableEq μ] {m : ℕ} (P : BosonicSLH ι (Fin m) μ) (hP : P.IsPassive)
    (hH : P.toQuadratureSLH.IsHurwitzStable) (L : Fin m → List WavePacket) :
    passiveFockScatter P hP hH (fockMultiChannelState L) =
      fockCreateList ((List.finRange m).flatMap fun j ↦
        (L j).map (fun f ↦ passiveScatterUnitary P hP hH (channelWavePacket j f))) ∧
    ‖passiveFockScatter P hP hH (fockMultiChannelState L)‖ = ‖fockMultiChannelState L‖ := by
  refine ⟨?_, LinearIsometryEquiv.norm_map _ _⟩
  change secondQuantUnitary (passiveScatterUnitary P hP hH) (fockMultiChannelState L) = _
  rw [fockMultiChannelState, secondQuantUnitary_fockCreateList, List.map_flatMap]
  refine congrArg fockCreateList (List.flatMap_congr fun j _ ↦ ?_); rw [List.map_map]; rfl

end MultiChannelFockStates

section TimeDomainFullImpulseTransfer

/-- Single-coordinate full transfer $(S\delta + g)\star_a \mathscr{V}$ at mode `a`. -/
noncomputable def singleModeImpulseConv {d m : ℕ} (S : Matrix (Fin m) (Fin m) ℂ)
    (g : ℝ → Matrix (Fin m) (Fin m) ℂ) (a : Fin d)
    (V : (Fin d → ℝ) → (Fin d → Fin m) → ℂ) (t : Fin d → ℝ) (r : Fin d → Fin m) : ℂ :=
  ∑ s : Fin m, S (r a) s * V t (Function.update r a s) +
    ∑ s : Fin m, ∫ τ : ℝ, g (t a - τ) (r a) s * V (Function.update t a τ) (Function.update r a s)
private def shearMap (d' : ℕ) (a : Fin (d' + 1)) :
    ((Fin (d' + 1) → ℝ) × ℝ) ≃ᵐ (ℝ × (ℝ × (Fin d' → ℝ))) :=
  let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) ↦ ℝ) a
  { toFun := fun p ↦ ((split p.1).1 - p.2, (p.2, (split p.1).2))
    invFun := fun q ↦ (split.symm (q.1 + q.2.1, q.2.2), q.2.1)
    left_inv := fun p ↦ by simp [split]
    right_inv := fun q ↦ by simp [split]
    measurable_toFun :=
      let hf0 := (split.measurable.comp measurable_fst).prodMk measurable_snd
      ((measurable_fst.comp (measurable_fst.comp hf0)).sub (measurable_snd.comp hf0)).prodMk
        ((measurable_snd.comp hf0).prodMk (measurable_snd.comp (measurable_fst.comp hf0)))
    measurable_invFun :=
      (split.symm.measurable.comp ((measurable_fst.add (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))).prodMk (measurable_fst.comp measurable_snd) }
private lemma measurePreserving_shearMap (d' : ℕ) (a : Fin (d' + 1)) :
    MeasurePreserving (shearMap d' a) (volume.prod volume) (volume.prod (volume.prod volume)) := by
  let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) ↦ ℝ) a
  have hmp1 := (volume_preserving_piFinSuccAbove (fun _ : Fin (d' + 1) ↦ ℝ) a).prod
    (MeasurePreserving.id (volume : Measure ℝ))
  have hmp2 : MeasurePreserving (fun q : (ℝ × (Fin d' → ℝ)) × ℝ ↦ (q.1.1, (q.2, q.1.2)))
      ((volume.prod volume).prod volume) (volume.prod (volume.prod volume)) := by
    have h1 : MeasurePreserving
        (⇑(MeasurableEquiv.prodAssoc (α := ℝ) (β := Fin d' → ℝ) (γ := ℝ)))
        ((volume.prod volume).prod volume) (volume.prod (volume.prod volume)) := by
      simpa [← Measure.volume_eq_prod] using
        (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := Fin d' → ℝ) (γ₁ := ℝ))
    exact ((MeasurePreserving.id (volume : Measure ℝ)).prod Measure.measurePreserving_swap).comp h1
  have hmp3 : MeasurePreserving (fun p : ℝ × (ℝ × (Fin d' → ℝ)) ↦ (p.1 - p.2.1, (p.2.1, p.2.2)))
      (volume.prod (volume.prod volume)) (volume.prod (volume.prod volume)) := by
    let hs := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    have hskew : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, p.2 - p.1))
        (volume.prod volume) (volume.prod volume) := by
      simpa [sub_eq_add_neg] using MeasurePreserving.skew_product
        (MeasurePreserving.id (volume : Measure ℝ))
        (continuous_snd.add continuous_fst.neg).measurable
        (Eventually.of_forall fun w ↦ map_add_right_eq_self volume (-w))
    have hpa : MeasurePreserving
        (⇑(MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := Fin d' → ℝ)))
        ((volume.prod volume).prod volume) (volume.prod (volume.prod volume)) := by
      simpa [← Measure.volume_eq_prod] using
        (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := Fin d' → ℝ))
    exact ((hpa.comp ((hs.comp (hskew.comp hs)).prod (MeasurePreserving.id _))).comp
      (MeasurePreserving.symm _ hpa)).congr ((((continuous_fst.sub
      (continuous_fst.comp continuous_snd)).prodMk continuous_snd)).measurable)
      (Eventually.of_forall fun p ↦ by simp [MeasurableEquiv.prodAssoc])
  simpa [shearMap, Function.comp_def, split] using hmp3.comp (hmp2.comp hmp1)
private lemma update_eq_split_symm {d' : ℕ} (a : Fin (d' + 1)) (t : Fin (d' + 1) → ℝ) (τ : ℝ) :
    Function.update t a τ =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) ↦ ℝ) a).symm
        (τ, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) ↦ ℝ) a t).2) := by
  ext b; rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
  by_cases hb : b = a
  · subst hb; simp
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hb
    rw [Function.update_of_ne (Fin.succAbove_ne a j), Fin.insertNth_apply_succAbove]
    simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth_apply]
/-- 1D Fourier-mode identity for `singleModeImpulseConv S g a V`. -/
theorem angFourierTensor_singleModeImpulseConv {d m : ℕ} (S : Matrix (Fin m) (Fin m) ℂ)
    (g : ℝ → Matrix (Fin m) (Fin m) ℂ) (a : Fin d)
    (V : (Fin d → ℝ) → (Fin d → Fin m) → ℂ)
    (hg : ∀ r k : Fin m, Integrable (fun u : ℝ ↦ g u r k) volume)
    (hV : ∀ k : Fin d → Fin m, Integrable (fun τ : Fin d → ℝ ↦ V τ k) volume) (ω : Fin d → ℝ) :
    angFourierTensor (singleModeImpulseConv S g a V) ω =
      Matrix.modeEndo a (S + angFourierMat g (ω a)) (angFourierTensor V ω) := by
  cases d with
  | zero => exact Fin.elim0 a
  | succ d' =>
    ext r; rw [Matrix.modeEndo_apply]; simp_rw [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) ↦ ℝ) a
    have hsplit_mp := volume_preserving_piFinSuccAbove (fun _ : Fin (d' + 1) ↦ ℝ) a
    have hshear_mp := measurePreserving_shearMap d' a
    let G_u (s : Fin m) (u : ℝ) : ℂ := cexp (-Complex.I * (ω a : ℂ) * (u : ℂ)) * g u (r a) s
    let G_t (s : Fin m) (t : Fin (d' + 1) → ℝ) : ℂ :=
      cexp (-Complex.I * ∑ b : Fin (d' + 1), (ω b : ℂ) * (t b : ℂ)) * V t (Function.update r a s)
    let F_conv (s : Fin m) (p : (Fin (d' + 1) → ℝ) × ℝ) : ℂ :=
      cexp (-Complex.I * ∑ b : Fin (d' + 1), (ω b : ℂ) * (p.1 b : ℂ)) *
        (g (p.1 a - p.2) (r a) s * V (Function.update p.1 a p.2) (Function.update r a s))
    have hV_exp : ∀ s : Fin m, Integrable (G_t s) volume := fun s ↦
      (hV _).mono ((Complex.continuous_exp.comp (continuous_const.mul
        (continuous_multiset_sum Finset.univ.val fun b _ ↦ continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_apply b))))).aestronglyMeasurable.mul
        (hV _).aestronglyMeasurable) (Eventually.of_forall fun t ↦ by
          rw [norm_mul, Complex.norm_exp,
            show (-Complex.I * ∑ b : Fin (d' + 1), (ω b : ℂ) * (t b : ℂ)).re = 0 by simp,
            Real.exp_zero, one_mul])
    have hGu_int : ∀ s, Integrable (G_u s) volume := fun s ↦
      (hg (r a) s).mono ((Complex.continuous_exp.comp (continuous_const.mul
        Complex.continuous_ofReal)).aestronglyMeasurable.mul (hg (r a) s).aestronglyMeasurable)
        (Eventually.of_forall fun u ↦ by
          rw [norm_mul, Complex.norm_exp,
            show (-Complex.I * (ω a : ℂ) * (u : ℂ)).re = 0 by simp, Real.exp_zero, one_mul])
    have hF_eq : ∀ s p, F_conv s p =
        (fun z : ℝ × (ℝ × (Fin d' → ℝ)) ↦ G_u s z.1 * G_t s (split.symm z.2))
          (shearMap d' a p) := fun s p ↦ by
      dsimp only [F_conv, G_u, G_t, shearMap, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, split]
      rw [update_eq_split_symm a p.1 p.2]
      have hexp : cexp (-Complex.I * ∑ b, (ω b : ℂ) * (p.1 b : ℂ)) =
          cexp (-Complex.I * (ω a : ℂ) * ((p.1 a - p.2 : ℝ) : ℂ)) *
            cexp (-Complex.I * ∑ b, (ω b : ℂ) * ((split.symm (p.2, (split p.1).2)) b : ℂ)) := by
        rw [← Complex.exp_add]; congr 1
        have hs : ∀ x : Fin (d' + 1) → ℝ, (∑ b : Fin (d' + 1), (ω b : ℂ) * (x b : ℂ)) =
            (ω a : ℂ) * (x a : ℂ) + ∑ j : Fin d', (ω (a.succAbove j) : ℂ) *
              (x (a.succAbove j) : ℂ) := fun x ↦ Fin.sum_univ_succAbove _ a
        rw [hs p.1, hs (split.symm (p.2, (split p.1).2))]
        simp only [split, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
          MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply, Fin.removeNth_apply]
        push_cast; ring
      have hpa : (split p.1).1 = p.1 a := by simp [split, MeasurableEquiv.piFinSuccAbove_apply]
      rw [hexp, hpa]; ring
    have hF_int : ∀ s, Integrable (F_conv s) (volume.prod volume) := fun s ↦
      (hshear_mp.integrable_comp_of_integrable ((hGu_int s).mul_prod
        (hsplit_mp.symm.integrable_comp_of_integrable (hV_exp s)))).congr
        (Eventually.of_forall fun p ↦ (hF_eq s p).symm)
    have hfun1 : (fun t : Fin (d' + 1) → ℝ ↦ cexp (-Complex.I * ∑ b, (ω b : ℂ) * (t b : ℂ)) *
        ∑ s : Fin m, S (r a) s * V t (Function.update r a s)) =
        fun t ↦ ∑ s : Fin m, S (r a) s * G_t s t := by
      ext t; simp only [G_t, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
    have hfun2 : (fun t : Fin (d' + 1) → ℝ ↦ cexp (-Complex.I * ∑ b, (ω b : ℂ) * (t b : ℂ)) *
        ∑ s : Fin m, ∫ τ : ℝ, g (t a - τ) (r a) s *
          V (Function.update t a τ) (Function.update r a s)) =
        fun t ↦ ∑ s : Fin m, ∫ τ : ℝ, F_conv s (t, τ) := by
      ext t; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ (integral_const_mul _ _).symm
    rw [angFourierTensor_unfold]; simp_rw [singleModeImpulseConv, mul_add]
    rw [integral_add
        (by rw [hfun1]; exact integrable_finsetSum _ fun s _ ↦ (hV_exp s).const_mul _)
        (by rw [hfun2]; exact integrable_finsetSum _ fun s _ ↦ (hF_int s).integral_prod_left),
      hfun1, hfun2, MeasureTheory.integral_finsetSum _ fun s _ ↦ (hV_exp s).const_mul _,
      MeasureTheory.integral_finsetSum _ fun s _ ↦ (hF_int s).integral_prod_left]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun s _ ↦ by
      rw [integral_const_mul, angFourierTensor_unfold]) (Finset.sum_congr rfl fun s _ ↦ ?_)
    have hgt : ∫ w : ℝ × (Fin d' → ℝ), G_t s (split.symm w) ∂(volume.prod volume) =
        ∫ t : Fin (d' + 1) → ℝ, G_t s t ∂volume := by
      rw [show (volume.prod volume : Measure (ℝ × (Fin d' → ℝ))) = volume from
        (Measure.volume_eq_prod ℝ (Fin d' → ℝ)).symm]; exact hsplit_mp.symm.integral_comp' (G_t s)
    rw [← integral_prod _ (hF_int s), show F_conv s = fun p ↦
        (fun z : ℝ × (ℝ × (Fin d' → ℝ)) ↦ G_u s z.1 * G_t s (split.symm z.2))
          (shearMap d' a p) from funext (hF_eq s),
      hshear_mp.integral_comp (shearMap d' a).measurableEmbedding _,
      integral_prod_mul (μ := (volume : Measure ℝ))
        (ν := (volume.prod volume : Measure (ℝ × (Fin d' → ℝ)))) (G_u s)
        (fun w ↦ G_t s (split.symm w)), hgt]
    rfl
/-- Prefix sequential full distributional convolution over the first `r ≤ d` coordinates. -/
noncomputable def seqFullImpulseConv {d m : ℕ} (S : Matrix (Fin m) (Fin m) ℂ)
    (g : ℝ → Matrix (Fin m) (Fin m) ℂ) (V : (Fin d → ℝ) → (Fin d → Fin m) → ℂ) :
    (r : ℕ) → r ≤ d → (Fin d → ℝ) → (Fin d → Fin m) → ℂ
  | 0, _ => V
  | r + 1, hr =>
    singleModeImpulseConv S g ⟨r, hr⟩ (seqFullImpulseConv S g V r (Nat.le_of_succ_le hr))
/-- Full multi-way distributional transfer $(S\delta + g)\star_1 \cdots \star_d V$ across modes. -/
noncomputable def multiWayFullImpulseConv {d m : ℕ} (S : Matrix (Fin m) (Fin m) ℂ)
    (g : ℝ → Matrix (Fin m) (Fin m) ℂ) (V : (Fin d → ℝ) → (Fin d → Fin m) → ℂ) :
    (Fin d → ℝ) → (Fin d → Fin m) → ℂ :=
  seqFullImpulseConv S g V d le_rfl
private lemma integrable_singleModeImpulseConv {d m : ℕ} (S : Matrix (Fin m) (Fin m) ℂ)
    (g : ℝ → Matrix (Fin m) (Fin m) ℂ) (a : Fin d)
    (V : (Fin d → ℝ) → (Fin d → Fin m) → ℂ)
    (hg : ∀ r k : Fin m, Integrable (fun u : ℝ ↦ g u r k) volume)
    (hV : ∀ k : Fin d → Fin m, Integrable (fun τ : Fin d → ℝ ↦ V τ k) volume) (r : Fin d → Fin m) :
    Integrable (fun t : Fin d → ℝ ↦ singleModeImpulseConv S g a V t r) volume := by
  cases d with
  | zero => exact Fin.elim0 a
  | succ d' =>
    let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) ↦ ℝ) a
    have hsplit_mp := volume_preserving_piFinSuccAbove (fun _ : Fin (d' + 1) ↦ ℝ) a
    refine (integrable_finsetSum _ fun s _ ↦ (hV _).const_mul _).add
      (integrable_finsetSum _ fun s _ ↦ ?_)
    have hV_sp := hsplit_mp.symm.integrable_comp_of_integrable (hV (Function.update r a s))
    have hint : Integrable (fun p : (Fin (d' + 1) → ℝ) × ℝ ↦ g (p.1 a - p.2) (r a) s *
        V (Function.update p.1 a p.2) (Function.update r a s)) (volume.prod volume) := by
      refine ((measurePreserving_shearMap d' a).integrable_comp_of_integrable
        ((hg (r a) s).mul_prod hV_sp)).congr (Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.comp_def, shearMap, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, split]
      rw [update_eq_split_symm a p.1 p.2,
        show (split p.1).1 = p.1 a by simp [split, MeasurableEquiv.piFinSuccAbove_apply]]
    exact hint.integral_prod_left
private lemma integrable_seqFullImpulseConv {d m : ℕ} (S : Matrix (Fin m) (Fin m) ℂ)
    (g : ℝ → Matrix (Fin m) (Fin m) ℂ) (V : (Fin d → ℝ) → (Fin d → Fin m) → ℂ)
    (hg : ∀ r k : Fin m, Integrable (fun u : ℝ ↦ g u r k) volume)
    (hV : ∀ k : Fin d → Fin m, Integrable (fun τ : Fin d → ℝ ↦ V τ k) volume) :
    ∀ (r : ℕ) (hr : r ≤ d) (k : Fin d → Fin m),
      Integrable (fun t : Fin d → ℝ ↦ seqFullImpulseConv S g V r hr t k) volume
  | 0, _, k => hV k
  | r + 1, hr, k => integrable_singleModeImpulseConv S g ⟨r, hr⟩ _ hg
      (integrable_seqFullImpulseConv S g V hg hV r (Nat.le_of_succ_le hr)) k
private def partialEndoMatrix {d m : ℕ} (U : Fin d → Matrix (Fin m) (Fin m) ℂ)
    (r : ℕ) (a : Fin d) : Matrix (Fin m) (Fin m) ℂ := if a.1 < r then U a else 1
/-- Full time-domain Fourier–Laplace theorem (`thm:passive_multi_channel`, `eq:psi_out`). -/
theorem angFourierTensor_multiWayFullImpulseConv_eq_seqModeProd
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    {d m : ℕ} (P : BosonicSLH ι (Fin m) μ) (hP : P.IsPassive)
    (hH : P.toQuadratureSLH.IsHurwitzStable) (V : (Fin d → ℝ) → (Fin d → Fin m) → ℂ)
    (hV : ∀ k : Fin d → Fin m, Integrable (fun τ : Fin d → ℝ ↦ V τ k) volume) (ω : Fin d → ℝ) :
    angFourierTensor (multiWayFullImpulseConv P.S (causalImpulseMinus P) V) ω =
      Matrix.castDimTensor (Matrix.seqModeProdDim_self (fun _ ↦ m) (fun _ ↦ m))
        (Matrix.seqModeProd (fun a : Fin d ↦ pasTF P (Complex.I * (ω a : ℂ)))
          (angFourierTensor V ω) d le_rfl) := by
  have hg := fun r k ↦ integrable_causalImpulseMinus_entry P hP hH r k
  have hprefix : ∀ (r : ℕ) (hr : r ≤ d),
      angFourierTensor (seqFullImpulseConv P.S (causalImpulseMinus P) V r hr) ω =
        Matrix.multilinearContract
          (partialEndoMatrix (fun a : Fin d ↦ pasTF P (Complex.I * (ω a : ℂ))) r)
          (angFourierTensor V ω) := by
    intro r hr; induction r with
    | zero =>
      rw [seqFullImpulseConv, show partialEndoMatrix
        (fun a : Fin d ↦ pasTF P (Complex.I * (ω a : ℂ))) 0 = fun _ ↦ 1 from
        funext fun a ↦ by simp [partialEndoMatrix], Matrix.multilinearContract_one]
    | succ r ih =>
      rw [seqFullImpulseConv, angFourierTensor_singleModeImpulseConv P.S (causalImpulseMinus P)
        ⟨r, hr⟩ _ hg (integrable_seqFullImpulseConv P.S (causalImpulseMinus P) V hg hV r
          (Nat.le_of_succ_le hr)) ω, ih (Nat.le_of_succ_le hr),
        add_angFourierMat_causalImpulseMinus P hP hH (ω ⟨r, hr⟩), Matrix.modeEndo_def,
        Matrix.multilinearContract_multilinearContract]
      congr 1; funext a; by_cases har : a = ⟨r, hr⟩
      · subst har; simp [partialEndoMatrix]
      · have hne : a.1 ≠ r := fun h ↦ har (Fin.ext h)
        rw [Matrix.singleModeEndo_ne _ _ har, Matrix.one_mul]
        by_cases hlt : a.1 < r
        · simp [partialEndoMatrix, hlt, Nat.lt_succ_of_lt hlt]
        · have hlt' : ¬ a.1 < r + 1 := fun h ↦ hlt (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hne)
          simp [partialEndoMatrix, hlt, hlt']
  rw [multiWayFullImpulseConv, hprefix d le_rfl, Matrix.seqModeProd_eq_multilinearContract]
  congr 1; funext a; simp [partialEndoMatrix, a.2]
/-- Bridge from `multiWayFullImpulseConv` to `IsMultiPhotonState.passive_steadyState_output`. -/
theorem isMultiPhotonState_passive_fullImpulseTransfer
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] {m : ℕ} {ℓ : Fin m → ℕ}
    {Ψ_in : (j : Fin m) → MultiPhotonSector (ℓ j) m} (hΨ : IsMultiPhotonState ℓ Ψ_in)
    (P : BosonicSLH ι (Fin m) μ) (hP : P.IsPassive) (hH : P.toQuadratureSLH.IsHurwitzStable)
    (V_in : (j : Fin m) → (Fin (ℓ j) → ℝ) → (Fin (ℓ j) → Fin m) → ℂ)
    (hV_int : ∀ (j : Fin m) (k : Fin (ℓ j) → Fin m),
      Integrable (fun τ : Fin (ℓ j) → ℝ ↦ V_in j τ k) volume)
    (hV_fourier : ∀ (j : Fin m) (k : Fin (ℓ j) → Fin m), ∀ᵐ ν : EuclideanSpace ℝ (Fin (ℓ j)),
      ((multiPhotonFourierUnitary (ℓ j) m (Ψ_in j)).ofLp k) ν =
        angFourierTensor (V_in j) (fun a ↦ 2 * Real.pi * ν.ofLp a) k) :
    IsMultiPhotonState ℓ (fun j ↦ passiveMultiPhotonScatter (ℓ j) P hP hH (Ψ_in j)) ∧
    ∀ (j : Fin m) (r : Fin (ℓ j) → Fin m), ∀ᵐ ν : EuclideanSpace ℝ (Fin (ℓ j)),
      ((multiPhotonFourierUnitary (ℓ j) m
        (passiveMultiPhotonScatter (ℓ j) P hP hH (Ψ_in j))).ofLp r) ν =
        angFourierTensor (multiWayFullImpulseConv P.S (causalImpulseMinus P) (V_in j))
          (fun a ↦ 2 * Real.pi * ν.ofLp a) r := by
  have hout := hΨ.passive_steadyState_output P hP hH; refine ⟨hout.1, fun j r ↦ ?_⟩
  filter_upwards [hout.2.2 j r, eventually_all.mpr (hV_fourier j)] with ν h1 h2
  rw [h1, angFourierTensor_multiWayFullImpulseConv_eq_seqModeProd P hP hH (V_in j) (hV_int j)
    (fun a ↦ 2 * Real.pi * ν.ofLp a)]
  simp only [Matrix.seqModeProd_eq_multilinearContract, Matrix.multilinearContract_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [h2 k]

end TimeDomainFullImpulseTransfer

end Papers.arxiv_2205_04080
