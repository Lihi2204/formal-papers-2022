module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Al-Zoubi, Alev Kelleci, Tareq
   Hamadneh, "Surfaces of coordinate finite type in the Lorentz-Minkowski 3-space",
   arXiv:2208.12578 (v1), https://arxiv.org/abs/2208.12578. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12578.TypeI
public import Papers.arxiv_2208_12578.TypeIB
public import Papers.arxiv_2208_12578.TypeII
public import Papers.arxiv_2208_12578.TypeIII
public import Papers.arxiv_2208_12578.TypeIIIGen

/-!
# Unified Classification of Coordinate Finite `III`-Type Surfaces of Revolution

Coordinate-swap quadric transfers, Enneper 2nd/3rd-kind classification for minimal `(4.43)` Type III
surfaces, branch-level geometric corollaries for Types I, IB, II, III, and general Type III, and
the unified Classification Theorem (`main.tex:2088--2096`) for `arXiv:2208.12578v1`.

## Main declarations

- `swapCoordEquiv_isOnPseudosphere_iff`, `swapCoordEquiv_isOnHyperbolicSpace_iff`
- `typeIII_minimal_enneper_branches`, `typeIII_minimal_enneper`
- `typeI_coordFiniteTypeIII_catenoid_or_quadric`, `typeIB_coordFiniteTypeIII_catenoid_or_quadric`,
  `typeII_coordFiniteTypeIII_catenoid_or_quadric`, `typeIII_coordFiniteTypeIII_enneper_or_quadric`,
  `typeIIIGen_coordFiniteTypeIII_enneper_or_quadric`
- `SurfaceOfRevolution`, `SurfaceOfRevolution.sign`, `SurfaceOfRevolution.param`,
  `SurfaceOfRevolution.normal`, `SurfaceOfRevolution.ambientParam`, `SurfaceOfRevolution.domain`,
  `SurfaceOfRevolution.IsValid`
- `classification_coordFiniteTypeIII`

## Source correspondence

- `main.tex` (`arXiv:2208.12578v1`, Section 3):
  - Lines 470--478: `typeI_coordFiniteTypeIII_catenoid_or_quadric`
  - Line 141 (Type IB): `typeIB_coordFiniteTypeIII_catenoid_or_quadric`
  - Lines 718--724: `typeII_coordFiniteTypeIII_catenoid_or_quadric`
  - Lines 2055--2084: `typeIII_minimal_enneper`,
    `typeIII_coordFiniteTypeIII_enneper_or_quadric`,
    `typeIIIGen_coordFiniteTypeIII_enneper_or_quadric`
  - Lines 2088--2096 (Classification Theorem): `classification_coordFiniteTypeIII`

## Formalization notes

See `Papers/arxiv_2208_12578/README.md` (`## Formalization Notes`) and `Counterexamples.lean`
regarding the metric signature interchange resolved by `swapCoordEquiv`, Type II Case II, and
Type III `S²₁(0, c)` branch bounds.
-/

public section

open PseudoEuclidean

namespace Papers.arxiv_2208_12578

private lemma fin2_eta (y : Fin 2 → ℝ) : ![y 0, y 1] = y := by ext i; fin_cases i <;> rfl

/-! ### 1. Coordinate-Swap Quadric Transfer and Minimal `(4.43)` Enneper Classification -/

/-- `swapCoordEquiv` maps `IsOnPseudosphere lorentzMPPSign` to
`IsOnPseudosphere lorentzPPMSign`. -/
theorem swapCoordEquiv_isOnPseudosphere_iff (Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (U : Set (Fin 2 → ℝ)) (c : ℝ) :
    IsOnPseudosphere lorentzPPMSign (fun y ↦ swapCoordEquiv (Ψ y)) U c ↔
      IsOnPseudosphere lorentzMPPSign Ψ U c := by
  simp only [isOnPseudosphere_iff]
  refine forall₂_congr fun y _ ↦ ?_
  rw [← swapCoordEquiv_swapCoordEquiv (Ψ y)]
  simpa only [swapCoordEquiv_swapCoordEquiv] using
    (swapCoordEquiv_mem_pseudoSphere_iff (swapCoordEquiv (Ψ y)) c).symm

/-- `swapCoordEquiv` maps `IsOnHyperbolicSpace lorentzMPPSign` to
`IsOnHyperbolicSpace lorentzPPMSign`. -/
theorem swapCoordEquiv_isOnHyperbolicSpace_iff (Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (U : Set (Fin 2 → ℝ)) (c : ℝ) :
    IsOnHyperbolicSpace lorentzPPMSign (fun y ↦ swapCoordEquiv (Ψ y)) U c ↔
      IsOnHyperbolicSpace lorentzMPPSign Ψ U c := by
  simp only [isOnHyperbolicSpace_iff]
  refine forall₂_congr fun y _ ↦ ?_
  rw [← swapCoordEquiv_swapCoordEquiv (Ψ y)]
  simpa only [swapCoordEquiv_swapCoordEquiv] using
    (swapCoordEquiv_mem_pseudoHyperbolicSphere_iff (swapCoordEquiv (Ψ y)) c).symm

/-- Every non-parabolic minimal `(4.43)` Type III surface `typeIIIParam k`, transformed to
`lorentzPPMSign` via `swapCoordEquiv`, is an open part of the surface of Enneper of the 2nd kind
(when `k' > 0`) or the 3rd kind (when `k' < 0`). -/
theorem typeIII_minimal_enneper_branches {a b : ℝ} {J : Set ℝ} {k : ℝ → ℝ}
    (hab : a < b) (hJne : J.Nonempty) (hk : ContDiffOn ℝ 3 k (Set.Ioo a b))
    (hnp : IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J))
    (hmin : IsMinimalHypersurfaceOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J)) :
    ((∀ s ∈ Set.Ioo a b, 0 < deriv k s) →
      IsEnneperSecondKind (fun y ↦ swapCoordEquiv (typeIIIParam k y))
        (paramRect (Set.Ioo a b) J)) ∧
    ((∀ s ∈ Set.Ioo a b, deriv k s < 0) →
      IsEnneperThirdKind (fun y ↦ swapCoordEquiv (typeIIIParam k y))
        (paramRect (Set.Ioo a b) J)) ∧
    (IsEnneperSecondKind (fun y ↦ swapCoordEquiv (typeIIIParam k y))
        (paramRect (Set.Ioo a b) J) ∨
      IsEnneperThirdKind (fun y ↦ swapCoordEquiv (typeIIIParam k y))
        (paramRect (Set.Ioo a b) J)) := by
  obtain ⟨a₀, b₀, _, hk_eq, ha₀_pos, ha₀_neg⟩ := typeIII_minimal_profile hab hJne hk hnp hmin
  have hne := typeIIIParam_nonparabolic_ne_zero hJne hk hnp
  have him : ∀ y ∈ paramRect (Set.Ioo a b) J,
      swapCoordEquiv (typeIIIParam k y) ∈ enneperSurfaceSetPPM a₀ b₀ := by
    intro y hy
    have hy' := mem_paramRect_iff.mp hy
    refine mem_enneperSurfaceSetPPM_iff.mpr ?_
    rw [swapCoordEquiv_swapCoordEquiv]
    refine mem_enneperSurfaceSetMPP_iff.mpr ⟨y 0, y 1, (hne (y 0) hy'.1).1, ?_⟩
    rw [← fin2_eta y]
    ext i
    fin_cases i <;> simp [hk_eq (y 0) hy'.1]
  have h2nd : (∀ s ∈ Set.Ioo a b, 0 < deriv k s) →
      IsEnneperSecondKind (fun y ↦ swapCoordEquiv (typeIIIParam k y))
        (paramRect (Set.Ioo a b) J) := fun hpos ↦
    isEnneperSecondKind_iff.mpr ⟨a₀, b₀, ha₀_pos hpos, him⟩
  have h3rd : (∀ s ∈ Set.Ioo a b, deriv k s < 0) →
      IsEnneperThirdKind (fun y ↦ swapCoordEquiv (typeIIIParam k y))
        (paramRect (Set.Ioo a b) J) := fun hneg ↦
    isEnneperThirdKind_iff.mpr ⟨a₀, b₀, ha₀_neg hneg, him⟩
  refine ⟨h2nd, h3rd, ?_⟩
  rcases typeIIIParam_nonparabolic_sign hJne hk hnp with hpos | hneg
  · exact Or.inl (h2nd hpos)
  · exact Or.inr (h3rd hneg)

/-- Every non-parabolic minimal `(4.43)` Type III surface `typeIIIParam k`, transformed to
`lorentzPPMSign` via `swapCoordEquiv`, is an open part of the surface of Enneper of the 2nd or
3rd kind. -/
theorem typeIII_minimal_enneper {a b : ℝ} {J : Set ℝ} {k : ℝ → ℝ}
    (hab : a < b) (hJne : J.Nonempty) (hk : ContDiffOn ℝ 3 k (Set.Ioo a b))
    (hnp : IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J))
    (hmin : IsMinimalHypersurfaceOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J)) :
    IsEnneperSecondKind (fun y ↦ swapCoordEquiv (typeIIIParam k y))
        (paramRect (Set.Ioo a b) J) ∨
      IsEnneperThirdKind (fun y ↦ swapCoordEquiv (typeIIIParam k y))
        (paramRect (Set.Ioo a b) J) :=
  (typeIII_minimal_enneper_branches hab hJne hk hnp hmin).2.2

/-! ### 2. Branch-Level Geometric Classification Corollaries -/

/-- Geometric classification for non-parabolic Type I surfaces `(2.1)` of coordinate finite
`III`-type: catenoid of the 5th kind or `S²₁(0, c)`. -/
theorem typeI_coordFiniteTypeIII_catenoid_or_quadric {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 + deriv g s ^ 2 = 1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIParam f g) (typeINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hft : IsCoordFiniteTypeIII lorentzPPMSign (typeIParam f g) (typeINormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCatenoidFifthKind (typeIParam f g) (paramRect (Set.Ioo a b) J) ∨
      ∃ c : ℝ, 0 < c ∧
        IsOnPseudosphere lorentzPPMSign (typeIParam f g) (paramRect (Set.Ioo a b) J) c := by
  rcases (typeI_coordFiniteTypeIII_iff hab hJ hJne hf hg hunit hnp).mp hft with hmin | hsph
  · exact Or.inl (typeI_minimal_isCatenoidFifthKind hab hJne hf hg hunit hnp hmin)
  · exact Or.inr hsph

/-- Geometric classification for non-parabolic Type IB surfaces (line 141) of coordinate finite
`III`-type: catenoid of the 2nd or 4th kind, `S²₁(0, c)`, or `H²(0, c)`. -/
theorem typeIB_coordFiniteTypeIII_catenoid_or_quadric {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = 1 ∨
      deriv g s ^ 2 - deriv f s ^ 2 = -1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J))
    (hft : IsCoordFiniteTypeIII lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCatenoidSecondKind (typeIBParam f g) (paramRect (Set.Ioo a b) J) ∨
      IsCatenoidFourthKind (typeIBParam f g) (paramRect (Set.Ioo a b) J) ∨
      (∃ c : ℝ, 0 < c ∧
        IsOnPseudosphere lorentzPPMSign (typeIBParam f g) (paramRect (Set.Ioo a b) J) c) ∨
      (∃ c : ℝ, 0 < c ∧
        IsOnHyperbolicSpace lorentzPPMSign (typeIBParam f g) (paramRect (Set.Ioo a b) J) c) := by
  rcases (typeIB_coordFiniteTypeIII_iff hab hJ hJne hf hg hunit hnp).mp hft with
    hmin | hsph | hhyp
  · rcases typeIB_minimal_catenoid hab hJne hf hg hunit hnp hmin with h2 | h4
    · exact Or.inl h2
    · exact Or.inr (Or.inl h4)
  · exact Or.inr (Or.inr (Or.inl hsph))
  · exact Or.inr (Or.inr (Or.inr hhyp))

/-- Geometric classification for non-parabolic Type II surfaces `(2.2)` of coordinate finite
`III`-type: catenoid of the 1st or 3rd kind, `S²₁(0, c)`, or `H²(0, c)`. -/
theorem typeII_coordFiniteTypeIII_catenoid_or_quadric {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = 1 ∨
      deriv f s ^ 2 - deriv g s ^ 2 = -1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hft : IsCoordFiniteTypeIII lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCatenoidFirstKind (typeIIParam f g) (paramRect (Set.Ioo a b) J) ∨
      IsCatenoidThirdKind (typeIIParam f g) (paramRect (Set.Ioo a b) J) ∨
      (∃ c : ℝ, 0 < c ∧
        IsOnPseudosphere lorentzPPMSign (typeIIParam f g) (paramRect (Set.Ioo a b) J) c) ∨
      (∃ c : ℝ, 0 < c ∧
        IsOnHyperbolicSpace lorentzPPMSign (typeIIParam f g) (paramRect (Set.Ioo a b) J) c) := by
  rcases (typeII_coordFiniteTypeIII_iff hab hJ hJne hf hg hunit hnp).mp hft with
    hmin | hsph | hhyp
  · rcases typeII_minimal_catenoid hab hJne hf hg hunit hnp hmin with h1 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr (Or.inl hsph))
  · exact Or.inr (Or.inr (Or.inr hhyp))

/-- Geometric classification for non-parabolic Type III surfaces `(4.43)` of coordinate finite
`III`-type (in `lorentzPPMSign` via `swapCoordEquiv`): surface of Enneper of the 2nd or 3rd kind,
`S²₁(0, c)`, or `H²(0, c)`. -/
theorem typeIII_coordFiniteTypeIII_enneper_or_quadric {a b : ℝ} {J : Set ℝ} {k : ℝ → ℝ}
    (hab : a < b) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hk : ContDiffOn ℝ 3 k (Set.Ioo a b))
    (hnp : IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J))
    (hft : IsCoordFiniteTypeIII lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J)) :
    IsEnneperSecondKind (fun y ↦ swapCoordEquiv (typeIIIParam k y))
        (paramRect (Set.Ioo a b) J) ∨
      IsEnneperThirdKind (fun y ↦ swapCoordEquiv (typeIIIParam k y))
        (paramRect (Set.Ioo a b) J) ∨
      (∃ c : ℝ, 0 < c ∧
        IsOnPseudosphere lorentzPPMSign (fun y ↦ swapCoordEquiv (typeIIIParam k y))
          (paramRect (Set.Ioo a b) J) c) ∨
      (∃ c : ℝ, 0 < c ∧
        IsOnHyperbolicSpace lorentzPPMSign (fun y ↦ swapCoordEquiv (typeIIIParam k y))
          (paramRect (Set.Ioo a b) J) c) := by
  rcases (typeIII_coordFiniteTypeIII_iff hab hJ hJne hk hnp).mp hft with
    hmin | ⟨c, hc, hsph⟩ | ⟨c, hc, hhyp⟩
  · rcases typeIII_minimal_enneper hab hJne hk hnp hmin with h2 | h3
    · exact Or.inl h2
    · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr (Or.inl
      ⟨c, hc, (swapCoordEquiv_isOnPseudosphere_iff (typeIIIParam k) _ c).mpr hsph⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨c, hc, (swapCoordEquiv_isOnHyperbolicSpace_iff (typeIIIParam k) _ c).mpr hhyp⟩))

/-- Geometric classification for non-parabolic general Type III surfaces `(2.3)` of coordinate
finite `III`-type with any continuous unit normal `N`: surface of Enneper of the 2nd or 3rd kind,
`S²₁(0, c)`, or `H²(0, c)`. -/
theorem typeIIIGen_coordFiniteTypeIII_enneper_or_quadric {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ} (hab : a < b) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hNcont : ContinuousOn N (paramRect (Set.Ioo a b) J))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIIGenParam f g) N
      (paramRect (Set.Ioo a b) J))
    (hft : IsCoordFiniteTypeIII lorentzPPMSign (typeIIIGenParam f g) N
      (paramRect (Set.Ioo a b) J)) :
    IsEnneperSecondKind (typeIIIGenParam f g) (paramRect (Set.Ioo a b) J) ∨
      IsEnneperThirdKind (typeIIIGenParam f g) (paramRect (Set.Ioo a b) J) ∨
      (∃ c : ℝ, 0 < c ∧
        IsOnPseudosphere lorentzPPMSign (typeIIIGenParam f g) (paramRect (Set.Ioo a b) J) c) ∨
      (∃ c : ℝ, 0 < c ∧
        IsOnHyperbolicSpace lorentzPPMSign (typeIIIGenParam f g)
          (paramRect (Set.Ioo a b) J) c) := by
  rcases (typeIIIGen_coordFiniteTypeIII_iff hab hJ hJne hf hg hNcont hnp).mp hft with
    hmin | hsph | hhyp
  · rcases typeIIIGen_minimal_enneper hab hJne hf hg hnp hmin with h2 | h3
    · exact Or.inl h2
    · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr (Or.inl hsph))
  · exact Or.inr (Or.inr (Or.inr hhyp))

/-! ### 3. Unified Surface-of-Revolution Carrier and Global Classification Theorem -/

/-- Unified representation of the Lorentz--Minkowski surfaces of revolution in `arXiv:2208.12578v1`
covering Type I `(2.1)`, companion Type IB (`line 141`), Type II `(2.2)`, reparametrized Type III
`(4.43)`, and general Type III `(2.3)` with continuous unit normal `N`. -/
inductive SurfaceOfRevolution : Type
  | typeI (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ)
  | typeIB (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ)
  | typeII (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ)
  | typeIII (a b : ℝ) (J : Set ℝ) (k : ℝ → ℝ)
  | typeIIIGen (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ) (N : (Fin 2 → ℝ) → Fin 3 → ℝ)

namespace SurfaceOfRevolution

/-- Ambient Lorentz--Minkowski metric signature associated with `S`. -/
def sign : SurfaceOfRevolution → Fin 3 → ℝ
  | typeI _ _ _ _ _ => lorentzPPMSign
  | typeIB _ _ _ _ _ => lorentzPPMSign
  | typeII _ _ _ _ _ => lorentzPPMSign
  | typeIII _ _ _ _ => lorentzMPPSign
  | typeIIIGen _ _ _ _ _ _ => lorentzPPMSign

@[simp] theorem sign_typeI (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ) :
    (typeI a b J f g).sign = lorentzPPMSign := by rfl
@[simp] theorem sign_typeIB (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ) :
    (typeIB a b J f g).sign = lorentzPPMSign := by rfl
@[simp] theorem sign_typeII (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ) :
    (typeII a b J f g).sign = lorentzPPMSign := by rfl
@[simp] theorem sign_typeIII (a b : ℝ) (J : Set ℝ) (k : ℝ → ℝ) :
    (typeIII a b J k).sign = lorentzMPPSign := by rfl
@[simp] theorem sign_typeIIIGen (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ)
    (N : (Fin 2 → ℝ) → Fin 3 → ℝ) :
    (typeIIIGen a b J f g N).sign = lorentzPPMSign := by rfl

/-- Parametrization map of `S` in its native ambient metric signature `S.sign`. -/
noncomputable def param : SurfaceOfRevolution → (Fin 2 → ℝ) → Fin 3 → ℝ
  | typeI _ _ _ f g => typeIParam f g
  | typeIB _ _ _ f g => typeIBParam f g
  | typeII _ _ _ f g => typeIIParam f g
  | typeIII _ _ _ k => typeIIIParam k
  | typeIIIGen _ _ _ f g _ => typeIIIGenParam f g

@[simp] theorem param_typeI (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ) :
    (typeI a b J f g).param = typeIParam f g := by rfl
@[simp] theorem param_typeIB (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ) :
    (typeIB a b J f g).param = typeIBParam f g := by rfl
@[simp] theorem param_typeII (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ) :
    (typeII a b J f g).param = typeIIParam f g := by rfl
@[simp] theorem param_typeIII (a b : ℝ) (J : Set ℝ) (k : ℝ → ℝ) :
    (typeIII a b J k).param = typeIIIParam k := by rfl
@[simp] theorem param_typeIIIGen (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ)
    (N : (Fin 2 → ℝ) → Fin 3 → ℝ) :
    (typeIIIGen a b J f g N).param = typeIIIGenParam f g := by rfl

/-- Unit normal vector field of `S`. -/
noncomputable def normal : SurfaceOfRevolution → (Fin 2 → ℝ) → Fin 3 → ℝ
  | typeI _ _ _ f g => typeINormal f g
  | typeIB _ _ _ f g => typeIBNormal f g
  | typeII _ _ _ f g => typeIINormal f g
  | typeIII _ _ _ k => typeIIINormal k
  | typeIIIGen _ _ _ _ _ N => N

@[simp] theorem normal_typeI (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ) :
    (typeI a b J f g).normal = typeINormal f g := by rfl
@[simp] theorem normal_typeIB (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ) :
    (typeIB a b J f g).normal = typeIBNormal f g := by rfl
@[simp] theorem normal_typeII (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ) :
    (typeII a b J f g).normal = typeIINormal f g := by rfl
@[simp] theorem normal_typeIII (a b : ℝ) (J : Set ℝ) (k : ℝ → ℝ) :
    (typeIII a b J k).normal = typeIIINormal k := by rfl
@[simp] theorem normal_typeIIIGen (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ)
    (N : (Fin 2 → ℝ) → Fin 3 → ℝ) :
    (typeIIIGen a b J f g N).normal = N := by rfl

/-- Parametrization of `S` uniformly realized in `(ℝ³, dx² + dy² - dz²)` (`lorentzPPMSign`),
applying `swapCoordEquiv` for `typeIII`. -/
noncomputable def ambientParam : SurfaceOfRevolution → (Fin 2 → ℝ) → Fin 3 → ℝ
  | typeIII _ _ _ k => fun y ↦ swapCoordEquiv (typeIIIParam k y)
  | S => S.param

@[simp] theorem ambientParam_typeI (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ) :
    (typeI a b J f g).ambientParam = typeIParam f g := by rfl
@[simp] theorem ambientParam_typeIB (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ) :
    (typeIB a b J f g).ambientParam = typeIBParam f g := by rfl
@[simp] theorem ambientParam_typeII (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ) :
    (typeII a b J f g).ambientParam = typeIIParam f g := by rfl
@[simp] theorem ambientParam_typeIII (a b : ℝ) (J : Set ℝ) (k : ℝ → ℝ) :
    (typeIII a b J k).ambientParam = fun y ↦ swapCoordEquiv (typeIIIParam k y) := by rfl
@[simp] theorem ambientParam_typeIIIGen (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ)
    (N : (Fin 2 → ℝ) → Fin 3 → ℝ) :
    (typeIIIGen a b J f g N).ambientParam = typeIIIGenParam f g := by rfl

/-- Parameter rectangle `paramRect (Set.Ioo a b) J` of `S`. -/
def domain : SurfaceOfRevolution → Set (Fin 2 → ℝ)
  | typeI a b J _ _ => paramRect (Set.Ioo a b) J
  | typeIB a b J _ _ => paramRect (Set.Ioo a b) J
  | typeII a b J _ _ => paramRect (Set.Ioo a b) J
  | typeIII a b J _ => paramRect (Set.Ioo a b) J
  | typeIIIGen a b J _ _ _ => paramRect (Set.Ioo a b) J

@[simp] theorem domain_typeI (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ) :
    (typeI a b J f g).domain = paramRect (Set.Ioo a b) J := by rfl
@[simp] theorem domain_typeIB (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ) :
    (typeIB a b J f g).domain = paramRect (Set.Ioo a b) J := by rfl
@[simp] theorem domain_typeII (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ) :
    (typeII a b J f g).domain = paramRect (Set.Ioo a b) J := by rfl
@[simp] theorem domain_typeIII (a b : ℝ) (J : Set ℝ) (k : ℝ → ℝ) :
    (typeIII a b J k).domain = paramRect (Set.Ioo a b) J := by rfl
@[simp] theorem domain_typeIIIGen (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ)
    (N : (Fin 2 → ℝ) → Fin 3 → ℝ) :
    (typeIIIGen a b J f g N).domain = paramRect (Set.Ioo a b) J := by rfl

/-- Regularity, unit-speed, continuity, and non-parabolicity validity conditions on `S`. -/
def IsValid : SurfaceOfRevolution → Prop
  | typeI a b J f g =>
      a < b ∧ IsOpen J ∧ J.Nonempty ∧
      ContDiffOn ℝ 3 f (Set.Ioo a b) ∧ ContDiffOn ℝ 3 g (Set.Ioo a b) ∧
      (∀ s ∈ Set.Ioo a b, deriv f s ^ 2 + deriv g s ^ 2 = 1) ∧
      IsNonParabolicOn lorentzPPMSign (typeIParam f g) (typeINormal f g)
        (paramRect (Set.Ioo a b) J)
  | typeIB a b J f g =>
      a < b ∧ IsOpen J ∧ J.Nonempty ∧
      ContDiffOn ℝ 3 f (Set.Ioo a b) ∧ ContDiffOn ℝ 3 g (Set.Ioo a b) ∧
      (∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = 1 ∨
        deriv g s ^ 2 - deriv f s ^ 2 = -1) ∧
      IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
        (paramRect (Set.Ioo a b) J)
  | typeII a b J f g =>
      a < b ∧ IsOpen J ∧ J.Nonempty ∧
      ContDiffOn ℝ 3 f (Set.Ioo a b) ∧ ContDiffOn ℝ 3 g (Set.Ioo a b) ∧
      (∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = 1 ∨
        deriv f s ^ 2 - deriv g s ^ 2 = -1) ∧
      IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
        (paramRect (Set.Ioo a b) J)
  | typeIII a b J k =>
      a < b ∧ IsOpen J ∧ J.Nonempty ∧
      ContDiffOn ℝ 3 k (Set.Ioo a b) ∧
      IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
        (paramRect (Set.Ioo a b) J)
  | typeIIIGen a b J f g N =>
      a < b ∧ IsOpen J ∧ J.Nonempty ∧
      ContDiffOn ℝ 3 f (Set.Ioo a b) ∧ ContDiffOn ℝ 3 g (Set.Ioo a b) ∧
      ContinuousOn N (paramRect (Set.Ioo a b) J) ∧
      IsNonParabolicOn lorentzPPMSign (typeIIIGenParam f g) N (paramRect (Set.Ioo a b) J)

@[simp] theorem isValid_typeI (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ) :
    (typeI a b J f g).IsValid ↔
      a < b ∧ IsOpen J ∧ J.Nonempty ∧
      ContDiffOn ℝ 3 f (Set.Ioo a b) ∧ ContDiffOn ℝ 3 g (Set.Ioo a b) ∧
      (∀ s ∈ Set.Ioo a b, deriv f s ^ 2 + deriv g s ^ 2 = 1) ∧
      IsNonParabolicOn lorentzPPMSign (typeIParam f g) (typeINormal f g)
        (paramRect (Set.Ioo a b) J) := by rfl

@[simp] theorem isValid_typeIB (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ) :
    (typeIB a b J f g).IsValid ↔
      a < b ∧ IsOpen J ∧ J.Nonempty ∧
      ContDiffOn ℝ 3 f (Set.Ioo a b) ∧ ContDiffOn ℝ 3 g (Set.Ioo a b) ∧
      (∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = 1 ∨
        deriv g s ^ 2 - deriv f s ^ 2 = -1) ∧
      IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
        (paramRect (Set.Ioo a b) J) := by rfl

@[simp] theorem isValid_typeII (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ) :
    (typeII a b J f g).IsValid ↔
      a < b ∧ IsOpen J ∧ J.Nonempty ∧
      ContDiffOn ℝ 3 f (Set.Ioo a b) ∧ ContDiffOn ℝ 3 g (Set.Ioo a b) ∧
      (∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = 1 ∨
        deriv f s ^ 2 - deriv g s ^ 2 = -1) ∧
      IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
        (paramRect (Set.Ioo a b) J) := by rfl

@[simp] theorem isValid_typeIII (a b : ℝ) (J : Set ℝ) (k : ℝ → ℝ) :
    (typeIII a b J k).IsValid ↔
      a < b ∧ IsOpen J ∧ J.Nonempty ∧
      ContDiffOn ℝ 3 k (Set.Ioo a b) ∧
      IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
        (paramRect (Set.Ioo a b) J) := by rfl

@[simp] theorem isValid_typeIIIGen (a b : ℝ) (J : Set ℝ) (f g : ℝ → ℝ)
    (N : (Fin 2 → ℝ) → Fin 3 → ℝ) :
    (typeIIIGen a b J f g N).IsValid ↔
      a < b ∧ IsOpen J ∧ J.Nonempty ∧
      ContDiffOn ℝ 3 f (Set.Ioo a b) ∧ ContDiffOn ℝ 3 g (Set.Ioo a b) ∧
      ContinuousOn N (paramRect (Set.Ioo a b) J) ∧
      IsNonParabolicOn lorentzPPMSign (typeIIIGenParam f g) N
        (paramRect (Set.Ioo a b) J) := by rfl

end SurfaceOfRevolution

/-- Classification Theorem (`main.tex:2088--2096`): every non-parabolic surface of revolution in
Lorentz--Minkowski 3-space satisfying `Δ^{III} x = A x` is (up to the ambient coordinate permutation
`swapCoordEquiv` for `(4.43)`) an open part of a catenoid of the 1st, 2nd, 3rd, 4th, or 5th kind,
the surface of Enneper of the 2nd or 3rd kind, `S²₁(0, c)`, or `H²(0, c)` (`c > 0`). -/
theorem classification_coordFiniteTypeIII (S : SurfaceOfRevolution) (hval : S.IsValid)
    (hft : IsCoordFiniteTypeIII S.sign S.param S.normal S.domain) :
    IsCatenoidFirstKind S.ambientParam S.domain ∨
    IsCatenoidSecondKind S.ambientParam S.domain ∨
    IsCatenoidThirdKind S.ambientParam S.domain ∨
    IsCatenoidFourthKind S.ambientParam S.domain ∨
    IsCatenoidFifthKind S.ambientParam S.domain ∨
    IsEnneperSecondKind S.ambientParam S.domain ∨
    IsEnneperThirdKind S.ambientParam S.domain ∨
    (∃ c : ℝ, 0 < c ∧ IsOnPseudosphere lorentzPPMSign S.ambientParam S.domain c) ∨
    (∃ c : ℝ, 0 < c ∧ IsOnHyperbolicSpace lorentzPPMSign S.ambientParam S.domain c) := by
  cases S with
  | typeI a b J f g =>
    obtain ⟨hab, hJ, hJne, hf, hg, hunit, hnp⟩ := hval
    rcases typeI_coordFiniteTypeIII_catenoid_or_quadric hab hJ hJne hf hg hunit hnp hft with
      h5 | hsph
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsph)))))))
  | typeIB a b J f g =>
    obtain ⟨hab, hJ, hJne, hf, hg, hunit, hnp⟩ := hval
    rcases typeIB_coordFiniteTypeIII_catenoid_or_quadric hab hJ hJne hf hg hunit hnp hft with
      h2 | h4 | hsph | hhyp
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsph)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hhyp)))))))
  | typeII a b J f g =>
    obtain ⟨hab, hJ, hJne, hf, hg, hunit, hnp⟩ := hval
    rcases typeII_coordFiniteTypeIII_catenoid_or_quadric hab hJ hJne hf hg hunit hnp hft with
      h1 | h3 | hsph | hhyp
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsph)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hhyp)))))))
  | typeIII a b J k =>
    obtain ⟨hab, hJ, hJne, hk, hnp⟩ := hval
    rcases typeIII_coordFiniteTypeIII_enneper_or_quadric hab hJ hJne hk hnp hft with
      h2 | h3 | hsph | hhyp
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsph)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hhyp)))))))
  | typeIIIGen a b J f g N =>
    obtain ⟨hab, hJ, hJne, hf, hg, hNcont, hnp⟩ := hval
    rcases typeIIIGen_coordFiniteTypeIII_enneper_or_quadric hab hJ hJne hf hg hNcont hnp hft with
      h2 | h3 | hsph | hhyp
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsph)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hhyp)))))))

end Papers.arxiv_2208_12578
