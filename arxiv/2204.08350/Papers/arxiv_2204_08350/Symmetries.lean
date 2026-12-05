module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddie Nijholt, Lee DeVille, "Dynamical
   systems defined on simplicial complexes: symmetries, conjugacies, and invariant subspaces",
   arXiv:2204.08350, https://arxiv.org/abs/2204.08350, DOI: https://doi.org/10.1063/5.0093842.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08350.Orientations

/-!
# Symmetries of Simplicial Dynamical Systems

Formalization of abstract simplicial complex symmetry groups, induced cell permutations, unsigned
and signed chain-space representations, the orientation-sign cocycle identity, boundary and adjoint
intertwining relations, symmetry equivariance of upper and lower simplicial couplings under
uniformly odd componentwise maps, and concrete symmetry calculations on the diamond simplicial
complex (`arXiv:2204.08350v1`, Section 6), proved under standard Lean axioms.

## Main declarations

- **Symmetry group and induced chain representations**:
  `symmGroup`, `mem_symmGroup_iff_of_finite`, `symmCellMap`, `unsignedSymmRep`, `signedSymmRep`,
  `signedSymmPrevRep`, `simplexSign_map_mul`, `unsignedSymmMonoidHom`, `signedSymmMonoidHom`.
- **Boundary commutation, orthogonal adjoints, and coupling equivariance**:
  `signedSymmRep_comp_boundaryUp`, `signedSymmPrevRep_comp_boundaryDown`,
  `signedSymmRep_comp_boundaryDown_succ`, `adjoint_signedSymmRep`, `adjoint_signedSymmPrevRep`,
  `adjoint_boundaryUp_comp_signedSymmRep`, `adjoint_boundaryDown_comp_signedSymmPrevRep`,
  `upCoupling_comp_signedSymmRep`, `downCoupling_comp_signedSymmRep`,
  `simplicialCoupling_comp_signedSymmRep`.
- **Diamond complex symmetry examples**:
  `diamondSwap02Symm`, `symmCellMap_diamondSwap02_edges`, `simplexSign_diamondSwap02_edges`,
  `unsignedSymmRep_diamondSwap02_coords`, `signedSymmRep_diamondSwap02_coords`,
  `upCoupling_diamond_unsignedSymmRep_comparison`, `upCoupling_diamond_signedSymmRep_coords`,
  `unsignedSymmRep_diamond_not_commute_upCoupling`, `downCoupling_diamond_edges_coords`,
  `unsignedSymmRep_diamond_not_commute_downCoupling`, `signedSymmRep_diamond_commute_couplings`.
-/

public section
noncomputable section

namespace Papers.arxiv_2204_08350

open AbstractSimplicialComplex
open scoped InnerProductSpace

universe u

/-! ### 1. Simplicial symmetry group, sign cocycle, and chain representations -/

section SimplicialSymmetries
variable {ι : Type u}

/-- Symmetry group `\mathcal{S}_X` of an abstract simplicial complex `K`. -/
def symmGroup (K : AbstractSimplicialComplex ι) : Subgroup (Equiv.Perm ι) where
  carrier := {σ : Equiv.Perm ι | ∀ s : Finset ι, s.map σ.toEmbedding ∈ K ↔ s ∈ K}
  mul_mem' {σ τ} hσ hτ s := by
    have hcomp : (σ * τ).toEmbedding = τ.toEmbedding.trans σ.toEmbedding := by ext x; simp
    rw [hcomp, ← Finset.map_map, hσ, hτ]
  one_mem' s := by
    have h1 : (1 : Equiv.Perm ι).toEmbedding = Function.Embedding.refl ι := by ext x; rfl
    rw [h1, Finset.map_refl]
  inv_mem' {σ} hσ s := by
    rw [← hσ (s.map σ⁻¹.toEmbedding), Finset.map_map]
    have hcomp : σ⁻¹.toEmbedding.trans σ.toEmbedding = Function.Embedding.refl ι := by ext x; simp
    rw [hcomp, Finset.map_refl]

/-- Definitional unfolding of membership in `symmGroup K`. -/
theorem mem_symmGroup_def (K : AbstractSimplicialComplex ι) (σ : Equiv.Perm ι) :
    σ ∈ symmGroup K ↔ ∀ s : Finset ι, s.map σ.toEmbedding ∈ K ↔ s ∈ K := Iff.rfl

/-- Characterization of membership in `symmGroup K`. -/
@[simp, grind =] theorem mem_symmGroup_iff {K : AbstractSimplicialComplex ι} {σ : Equiv.Perm ι} :
    σ ∈ symmGroup K ↔ ∀ s : Finset ι, s.map σ.toEmbedding ∈ K ↔ s ∈ K := Iff.rfl

/-- On finite complexes, a vertex permutation is a symmetry iff it maps every simplex into `K`. -/
theorem mem_symmGroup_iff_of_finite (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (σ : Equiv.Perm ι) :
    σ ∈ symmGroup K ↔ ∀ s ∈ K, s.map σ.toEmbedding ∈ K := by
  refine ⟨fun h s hs ↦ (h s).mpr hs, fun h s ↦ ⟨fun hmap ↦ ?_, h s⟩⟩
  let φ : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K :=
    fun f ↦ ⟨f.1.map σ.toEmbedding, h f.1 f.2⟩
  have hinj : Function.Injective φ := fun f₁ f₂ heq ↦
    Subtype.ext (Finset.map_inj.mp (congrArg Subtype.val heq))
  obtain ⟨f, hf⟩ := Finite.surjective_of_injective hinj ⟨s.map σ.toEmbedding, hmap⟩
  have hfeq : f.1 = s := Finset.map_inj.mp (congrArg Subtype.val hf)
  exact hfeq ▸ f.2

/-- Permutation of `d`-cells induced by a symmetry `σ ∈ symmGroup K`. -/
def symmCellMap {K : AbstractSimplicialComplex ι} (σ : symmGroup K) (d : ℕ) :
    K.RealizationCell d ≃ K.RealizationCell d where
  toFun c := ⟨⟨c.1.1.map σ.1.toEmbedding, (σ.2 c.1.1).mpr c.1.2⟩, by
    rw [Finset.card_map]; exact c.2⟩
  invFun c := ⟨⟨c.1.1.map σ⁻¹.1.toEmbedding, (σ⁻¹.2 c.1.1).mpr c.1.2⟩, by
    rw [Finset.card_map]; exact c.2⟩
  left_inv c := by
    apply RealizationCell.ext
    change (c.1.1.map σ.1.toEmbedding).map σ⁻¹.1.toEmbedding = c.1.1
    rw [Finset.map_map]
    have hcomp : σ.1.toEmbedding.trans σ⁻¹.1.toEmbedding = Function.Embedding.refl ι := by
      ext x; simp
    rw [hcomp, Finset.map_refl]
  right_inv c := by
    apply RealizationCell.ext
    change (c.1.1.map σ⁻¹.1.toEmbedding).map σ.1.toEmbedding = c.1.1
    rw [Finset.map_map]
    have hcomp : σ⁻¹.1.toEmbedding.trans σ.1.toEmbedding = Function.Embedding.refl ι := by
      ext x; simp
    rw [hcomp, Finset.map_refl]

/-- Underlying vertex set of `symmCellMap σ d c`. -/
@[simp, grind =] theorem symmCellMap_val {K : AbstractSimplicialComplex ι} (σ : symmGroup K)
    (d : ℕ) (c : K.RealizationCell d) :
    (symmCellMap σ d c).1.1 = c.1.1.map σ.1.toEmbedding := by rfl

/-- `symmCellMap` of the identity symmetry is `Equiv.refl`. -/
@[simp, grind =] theorem symmCellMap_one {K : AbstractSimplicialComplex ι} (d : ℕ) :
    symmCellMap (1 : symmGroup K) d = Equiv.refl _ := by
  refine Equiv.ext fun c ↦ RealizationCell.ext ?_
  have h1 : (1 : symmGroup K).1.toEmbedding = Function.Embedding.refl ι := by ext x; rfl
  rw [symmCellMap_val, h1, Finset.map_refl]
  rfl

/-- Multiplicativity of `symmCellMap`. -/
@[simp, grind =] theorem symmCellMap_mul {K : AbstractSimplicialComplex ι} (σ τ : symmGroup K)
    (d : ℕ) (c : K.RealizationCell d) :
    symmCellMap (σ * τ) d c = symmCellMap σ d (symmCellMap τ d c) := by
  apply RealizationCell.ext
  rw [symmCellMap_val, symmCellMap_val, symmCellMap_val, Finset.map_map]
  congr 1

/-- Inverse of `symmCellMap σ d` equals `symmCellMap σ⁻¹ d`. -/
@[simp, grind =] theorem symmCellMap_symm {K : AbstractSimplicialComplex ι} (σ : symmGroup K)
    (d : ℕ) : (symmCellMap σ d).symm = symmCellMap σ⁻¹ d := by rfl

/-- Unsigned symmetry representation `\tilde{S}_σ^d : ℋ_d(K) →L[ℝ] ℋ_d(K)`. -/
def unsignedSymmRep (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (σ : symmGroup K) (d : ℕ) : K.HilbertChain d →L[ℝ] K.HilbertChain d :=
  LinearMap.mkContinuous
    { toFun := fun (x : K.HilbertChain d) ↦ ⟨fun c ↦ x (symmCellMap σ⁻¹ d c), Memℓp.all _⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by
      have hp : 0 < (2 : ENNReal).toReal := by simp
      let y : K.HilbertChain d := ⟨fun c ↦ x (symmCellMap σ⁻¹ d c), Memℓp.all _⟩
      change ‖y‖ ≤ 1 * ‖x‖
      rw [one_mul, lp.norm_eq_tsum_rpow hp y, lp.norm_eq_tsum_rpow hp x]
      have htsum := (symmCellMap σ⁻¹ d).tsum_eq fun c ↦ ‖x c‖ ^ (2 : ENNReal).toReal
      exact le_of_eq (by change (∑' c, ‖x (symmCellMap σ⁻¹ d c)‖ ^ _) ^ _ = _; rw [htsum])

/-- Definitional unfolding of `unsignedSymmRep`. -/
theorem unsignedSymmRep_def (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (σ : symmGroup K) (d : ℕ) (x : K.HilbertChain d) :
    unsignedSymmRep K σ d x = ⟨fun c ↦ x (symmCellMap σ⁻¹ d c), Memℓp.all _⟩ := by rfl

/-- Coordinate evaluation of `unsignedSymmRep`. -/
@[simp, grind =] theorem unsignedSymmRep_apply (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (σ : symmGroup K) (d : ℕ) (x : K.HilbertChain d)
    (c : K.RealizationCell d) :
    unsignedSymmRep K σ d x c = x (symmCellMap σ⁻¹ d c) := by rfl

/-- Action of `unsignedSymmRep` on a Hilbert basis element. -/
theorem unsignedSymmRep_hilbertBasis [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (σ : symmGroup K) (d : ℕ) (s : K.RealizationCell d) :
    unsignedSymmRep K σ d (K.hilbertBasis d s) = K.hilbertBasis d (symmCellMap σ d s) := by
  ext c
  rw [unsignedSymmRep_apply]
  have hiff : symmCellMap σ⁻¹ d c = s ↔ c = symmCellMap σ d s := by
    constructor
    · rintro rfl; rw [← symmCellMap_mul, mul_inv_cancel, symmCellMap_one, Equiv.refl_apply]
    · rintro rfl; rw [← symmCellMap_mul, inv_mul_cancel, symmCellMap_one, Equiv.refl_apply]
  by_cases h : c = symmCellMap σ d s
  · subst h; rw [hiff.mpr rfl, K.hilbertBasis_apply_self, K.hilbertBasis_apply_self]
  · rw [K.hilbertBasis_apply_of_ne d (mt hiff.mp h), K.hilbertBasis_apply_of_ne d h]

/-- Unsigned symmetry representation of `1` is `1`. -/
@[simp, grind =] theorem unsignedSymmRep_one (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (d : ℕ) :
    unsignedSymmRep K 1 d = 1 := by
  ext x c; simp

/-- Multiplicativity `\tilde{S}_{σ * τ}^d = \tilde{S}_σ^d ∘L \tilde{S}_τ^d`. -/
@[simp, grind =] theorem unsignedSymmRep_mul (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (σ τ : symmGroup K) (d : ℕ) :
    unsignedSymmRep K (σ * τ) d = unsignedSymmRep K σ d ∘L unsignedSymmRep K τ d := by
  ext x c; simp [mul_inv_rev]

/-- Unsigned representation of `symmGroup K` as a monoid homomorphism. -/
def unsignedSymmMonoidHom (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (d : ℕ) : symmGroup K →* (K.HilbertChain d →L[ℝ] K.HilbertChain d) where
  toFun σ := unsignedSymmRep K σ d
  map_one' := unsignedSymmRep_one K d
  map_mul' σ τ := unsignedSymmRep_mul K σ τ d

/-- Definitional unfolding of `unsignedSymmMonoidHom`. -/
theorem unsignedSymmMonoidHom_def (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (d : ℕ) :
    unsignedSymmMonoidHom K d =
      ⟨⟨fun σ ↦ unsignedSymmRep K σ d, unsignedSymmRep_one K d⟩,
        fun σ τ ↦ unsignedSymmRep_mul K σ τ d⟩ := by rfl

/-- Evaluation of `unsignedSymmMonoidHom`. -/
@[simp, grind =] theorem unsignedSymmMonoidHom_apply (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (d : ℕ) (σ : symmGroup K) :
    unsignedSymmMonoidHom K d σ = unsignedSymmRep K σ d := by rfl

/-- Signed symmetry representation `S_σ^d : ℋ_d(K) →L[ℝ] ℋ_d(K)`. -/
def signedSymmRep [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (σ : symmGroup K) (d : ℕ) :
    K.HilbertChain d →L[ℝ] K.HilbertChain d :=
  unsignedSymmRep K σ d ∘L relabelSignMap K σ.1 d

/-- Definitional unfolding of `signedSymmRep`. -/
theorem signedSymmRep_def [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (σ : symmGroup K) (d : ℕ) :
    signedSymmRep K σ d = unsignedSymmRep K σ d ∘L relabelSignMap K σ.1 d := by rfl

/-- Coordinate evaluation of `signedSymmRep`. -/
@[simp, grind =] theorem signedSymmRep_apply [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (σ : symmGroup K) (d : ℕ) (x : K.HilbertChain d)
    (c : K.RealizationCell d) :
    signedSymmRep K σ d x c =
      (simplexSign (symmCellMap σ⁻¹ d c).1.1 σ.1 : ℝ) * x (symmCellMap σ⁻¹ d c) := by
  rw [signedSymmRep_def, ContinuousLinearMap.comp_apply, unsignedSymmRep_apply,
    relabelSignMap_apply]

/-- Action of `signedSymmRep` on a Hilbert basis element. -/
theorem signedSymmRep_hilbertBasis [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (σ : symmGroup K) (d : ℕ)
    (s : K.RealizationCell d) :
    signedSymmRep K σ d (K.hilbertBasis d s) =
      (simplexSign s.1.1 σ.1 : ℝ) • K.hilbertBasis d (symmCellMap σ d s) := by
  rw [signedSymmRep_def, ContinuousLinearMap.comp_apply, relabelSignMap_hilbertBasis, map_smul,
    unsignedSymmRep_hilbertBasis]

/-- Outgoing signed symmetry representation on `K.PrevHilbertChain d`. -/
def signedSymmPrevRep [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (σ : symmGroup K) :
    (d : ℕ) → K.PrevHilbertChain d →L[ℝ] K.PrevHilbertChain d
  | 0 => 0
  | m + 1 => signedSymmRep K σ m

/-- Definitional unfolding of `signedSymmPrevRep`. -/
theorem signedSymmPrevRep_def [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (σ : symmGroup K) (d : ℕ) :
    signedSymmPrevRep K σ d = match d with | 0 => 0 | m + 1 => signedSymmRep K σ m := by rfl

/-- Outgoing signed symmetry representation vanishes in degree `0`. -/
@[simp, grind =] theorem signedSymmPrevRep_zero [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (σ : symmGroup K) :
    signedSymmPrevRep K σ 0 = 0 := by rfl

/-- Outgoing signed symmetry representation in degree `m + 1` equals `signedSymmRep`. -/
@[simp, grind =] theorem signedSymmPrevRep_succ [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (σ : symmGroup K) (m : ℕ) :
    signedSymmPrevRep K σ (m + 1) = signedSymmRep K σ m := by rfl

private theorem orderEmbOfFin_congr_map [LinearOrder ι] {S₁ S₂ : Finset ι} (hS : S₁ = S₂)
    {n : ℕ} (h₁ : S₁.card = n) (h₂ : S₂.card = n) (k : Fin n) :
    (S₁.orderEmbOfFin h₁) k = (S₂.orderEmbOfFin h₂) k := by
  subst hS; rfl

/-- Cocycle identity `\mathrm{sgn}(σ(A), τ) · \mathrm{sgn}(A, σ) = \mathrm{sgn}(A, τ · σ)`. -/
theorem simplexSign_map_mul [LinearOrder ι] (A : Finset ι) (σ τ : Equiv.Perm ι) :
    simplexSign (A.map σ.toEmbedding) τ * simplexSign A σ = simplexSign A (τ * σ) := by
  let κ₁ := simplexSortPerm A σ
  let κ₂ := (finCongr (Finset.card_map _)).permCongr
    (simplexSortPerm (A.map σ.toEmbedding) τ)
  have hmap : (A.map σ.toEmbedding).map τ.toEmbedding = A.map (τ * σ).toEmbedding := by
    rw [Finset.map_map]; congr 1
  have huniq : simplexSortPerm A (τ * σ) = κ₁ * κ₂ := by
    refine (simplexSortPerm_unique A (τ * σ) (κ₁ * κ₂) fun k ↦ ?_).symm
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, simplexSortPerm_apply]
    have hk2 : ((A.map σ.toEmbedding).orderEmbOfFin (Finset.card_map _)) (κ₂ k) =
        ((A.map σ.toEmbedding).orderEmbOfFin rfl)
          (simplexSortPerm (A.map σ.toEmbedding) τ (k.cast (Finset.card_map _).symm)) := by
      dsimp only [κ₂]
      exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp)
    rw [hk2, simplexSortPerm_apply]
    have h1 := orderEmbOfFin_congr_map hmap
      ((Finset.card_map _).trans (Finset.card_map _)) (Finset.card_map _) k
    refine (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr ?_).trans h1
    simp
  simp only [simplexSign_def]
  rw [huniq, Equiv.Perm.sign_mul, Units.val_mul, mul_comm]
  congr 1; simp [κ₂]

end SimplicialSymmetries

/-! ### 2. Boundary commutation, orthogonal adjoints, and coupling equivariance -/

section RepresentationsAndEquivariance
variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

private instance instSubsingletonPrevZeroSymm : Subsingleton (K.PrevHilbertChain 0) :=
  ⟨fun x y ↦ by ext c; exact PEmpty.elim c⟩

/-- Signed symmetry representation of `1` is `1`. -/
@[simp, grind =] theorem signedSymmRep_one (d : ℕ) :
    signedSymmRep K 1 d = 1 := by
  rw [signedSymmRep_def, Subgroup.coe_one, unsignedSymmRep_one, relabelSignMap_one]
  ext x c; rfl

/-- Multiplicativity `S_{σ * τ}^d = S_σ^d ∘L S_τ^d`. -/
@[simp, grind =] theorem signedSymmRep_mul (σ τ : symmGroup K) (d : ℕ) :
    signedSymmRep K (σ * τ) d = signedSymmRep K σ d ∘L signedSymmRep K τ d := by
  refine ext_hilbertBasis K d fun s ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, signedSymmRep_hilbertBasis, map_smul, smul_smul,
    symmCellMap_mul, Subgroup.coe_mul]
  congr 1
  have hcocycle : (simplexSign (symmCellMap τ d s).1.1 σ.1 : ℝ) * (simplexSign s.1.1 τ.1 : ℝ) =
      (simplexSign s.1.1 (σ.1 * τ.1) : ℝ) := by
    exact_mod_cast simplexSign_map_mul s.1.1 τ.1 σ.1
  rw [← hcocycle]; ring

/-- Signed representation of `symmGroup K` as a monoid homomorphism. -/
def signedSymmMonoidHom (d : ℕ) :
    symmGroup K →* (K.HilbertChain d →L[ℝ] K.HilbertChain d) where
  toFun σ := signedSymmRep K σ d
  map_one' := signedSymmRep_one K d
  map_mul' σ τ := signedSymmRep_mul K σ τ d

/-- Definitional unfolding of `signedSymmMonoidHom`. -/
theorem signedSymmMonoidHom_def (d : ℕ) :
    signedSymmMonoidHom K d =
      ⟨⟨fun σ ↦ signedSymmRep K σ d, signedSymmRep_one K d⟩,
        fun σ τ ↦ signedSymmRep_mul K σ τ d⟩ := by rfl

/-- Evaluation of `signedSymmMonoidHom`. -/
@[simp, grind =] theorem signedSymmMonoidHom_apply (d : ℕ) (σ : symmGroup K) :
    signedSymmMonoidHom K d σ = signedSymmRep K σ d := by rfl

omit [Finite (TauCeti.SetLike.Face K)] in
private theorem symmCellMap_face_eq (σ : symmGroup K) (d : ℕ) (t : K.RealizationCell (d + 1))
    (j : Fin (d + 2)) :
    (symmCellMap σ (d + 1) t).face j =
      symmCellMap σ d (t.face (((simplexSortPerm t.1.1 σ.1) (j.cast t.2.symm)).cast t.2)) := by
  apply RealizationCell.ext
  rw [RealizationCell.face_val, symmCellMap_val, symmCellMap_val, RealizationCell.face_val]
  let τ := simplexSortPerm t.1.1 σ.1
  have he1 : ((symmCellMap σ (d + 1) t).vertexEmbedding j) =
      ((t.1.1.map σ.1.toEmbedding).orderEmbOfFin (Finset.card_map _)) (j.cast t.2.symm) := by
    rw [realizationCell_vertexEmbedding_eq_orderEmbOfFin]
    have hval : (symmCellMap σ (d + 1) t).1.1 = t.1.1.map σ.1.toEmbedding := rfl
    exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp)
  have he2 : t.vertexEmbedding ((τ (j.cast t.2.symm)).cast t.2) =
      (t.1.1.orderEmbOfFin rfl) (τ (j.cast t.2.symm)) := by
    rw [realizationCell_vertexEmbedding_eq_orderEmbOfFin]
    exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp)
  rw [he1, ← simplexSortPerm_apply t.1.1 σ.1 (j.cast t.2.symm), he2]
  ext x
  simp only [Finset.mem_erase, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨hxne, a, ha, rfl⟩; exact ⟨a, ⟨fun h ↦ hxne (congrArg σ.1 h), ha⟩, rfl⟩
  · rintro ⟨a, ⟨hane, ha⟩, rfl⟩; exact ⟨σ.1.injective.ne hane, a, ha, rfl⟩

/-- Commutation of `signedSymmRep` with `boundaryUp`:
`S_σ^d ∘L B_{d + 1} = B_{d + 1} ∘L S_σ^{d + 1}`. -/
theorem signedSymmRep_comp_boundaryUp (σ : symmGroup K) (d : ℕ) :
    signedSymmRep K σ d ∘L boundaryUp K d =
      boundaryUp K d ∘L signedSymmRep K σ (d + 1) := by
  refine ext_hilbertBasis K (d + 1) fun t ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    boundaryUp_hilbertBasis, signedSymmRep_hilbertBasis, map_sum, map_smul,
    boundaryUp_hilbertBasis, Finset.smul_sum]
  let τ := simplexSortPerm t.1.1 σ.1
  let e : Fin (d + 2) ≃ Fin (d + 2) := (finCongr t.2.symm).trans (τ.symm.trans (finCongr t.2))
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, signedSymmRep_hilbertBasis]
  have hek : ((τ ((e k).cast t.2.symm)).cast t.2) = k := by ext; simp [e, τ]
  have hface : (symmCellMap σ (d + 1) t).face (e k) = symmCellMap σ d (t.face k) := by
    rw [symmCellMap_face_eq K σ d t (e k), hek]
  rw [hface, smul_smul, smul_smul]; congr 1
  have hid := simplexSign_erase_identity t.1.1 σ.1 (k.cast t.2.symm)
  have hval : (((τ.symm (k.cast t.2.symm)) : Fin t.1.1.card) : ℕ) = (e k : ℕ) := by simp [e, τ]
  have herase : t.1.1.erase ((t.1.1.orderEmbOfFin rfl) (k.cast t.2.symm)) = (t.face k).1.1 := by
    rw [RealizationCell.face_val, realizationCell_vertexEmbedding_eq_orderEmbOfFin]
    congr 1
  rw [hval, herase] at hid
  have hidR : (simplexSign t.1.1 σ.1 : ℝ) * (-1 : ℝ) ^ (k : ℕ) *
      (simplexSign (t.face k).1.1 σ.1 : ℝ) = (-1 : ℝ) ^ (e k : ℕ) := by exact_mod_cast hid
  calc (-1 : ℝ) ^ (k : ℕ) * (simplexSign (t.face k).1.1 σ.1 : ℝ)
      = (simplexSign t.1.1 σ.1 : ℝ) * (simplexSign t.1.1 σ.1 : ℝ) *
          (-1 : ℝ) ^ (k : ℕ) * (simplexSign (t.face k).1.1 σ.1 : ℝ) := by
        have hsq : (simplexSign t.1.1 σ.1 : ℝ) * (simplexSign t.1.1 σ.1 : ℝ) = 1 := by
          exact_mod_cast simplexSign_mul_self t.1.1 σ.1
        rw [hsq, one_mul]
    _ = (simplexSign t.1.1 σ.1 : ℝ) *
          ((simplexSign t.1.1 σ.1 : ℝ) * (-1 : ℝ) ^ (k : ℕ) *
            (simplexSign (t.face k).1.1 σ.1 : ℝ)) := by ring
    _ = (simplexSign t.1.1 σ.1 : ℝ) * (-1 : ℝ) ^ (e k : ℕ) := by rw [hidR]

/-- Commutation of `signedSymmPrevRep` with `boundaryDown`. -/
theorem signedSymmPrevRep_comp_boundaryDown (σ : symmGroup K) (d : ℕ) :
    signedSymmPrevRep K σ d ∘L boundaryDown K d =
      boundaryDown K d ∘L signedSymmRep K σ d := by
  cases d with
  | zero => simp
  | succ m =>
    rw [signedSymmPrevRep_succ, boundaryDown_succ]
    exact signedSymmRep_comp_boundaryUp K σ m

/-- Positive-degree specialization `S_σ^d ∘L B_{d + 1} = B_{d + 1} ∘L S_σ^{d + 1}`. -/
theorem signedSymmRep_comp_boundaryDown_succ (σ : symmGroup K) (d : ℕ) :
    signedSymmRep K σ d ∘L boundaryDown K (d + 1) =
      boundaryDown K (d + 1) ∘L signedSymmRep K σ (d + 1) :=
  signedSymmPrevRep_comp_boundaryDown K σ (d + 1)

/-- Adjoint of `signedSymmRep K σ d` equals `signedSymmRep K σ⁻¹ d`. -/
@[simp, grind =] theorem adjoint_signedSymmRep (σ : symmGroup K) (d : ℕ) :
    ContinuousLinearMap.adjoint (signedSymmRep K σ d) = signedSymmRep K σ⁻¹ d := by
  ext x c
  rw [← K.inner_hilbertBasis_left d c, ContinuousLinearMap.adjoint_inner_right,
    signedSymmRep_hilbertBasis, inner_smul_left, RCLike.conj_to_real,
    K.inner_hilbertBasis_left, signedSymmRep_apply, inv_inv]
  congr 1
  have hcocycle := simplexSign_map_mul c.1.1 σ.1 σ⁻¹.1
  rw [← symmCellMap_val σ d c, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one,
    simplexSign_one] at hcocycle
  have hZ : simplexSign c.1.1 σ.1 = simplexSign (symmCellMap σ d c).1.1 σ⁻¹.1 := by
    calc simplexSign c.1.1 σ.1
        = (simplexSign (symmCellMap σ d c).1.1 σ⁻¹.1 * simplexSign c.1.1 σ.1) *
            simplexSign (symmCellMap σ d c).1.1 σ⁻¹.1 := by
          rw [mul_comm (simplexSign _ _), mul_assoc, simplexSign_mul_self, mul_one]
      _ = simplexSign (symmCellMap σ d c).1.1 σ⁻¹.1 := by rw [hcocycle, one_mul]
  exact_mod_cast hZ

/-- Adjoint of `signedSymmPrevRep K σ d` equals `signedSymmPrevRep K σ⁻¹ d`. -/
@[simp, grind =] theorem adjoint_signedSymmPrevRep (σ : symmGroup K) (d : ℕ) :
    ContinuousLinearMap.adjoint (signedSymmPrevRep K σ d) = signedSymmPrevRep K σ⁻¹ d := by
  cases d with
  | zero => simp
  | succ m => exact adjoint_signedSymmRep K σ m

/-- Adjoint upper boundary intertwining `B_{d + 1}^* ∘L S_σ^d = S_σ^{d + 1} ∘L B_{d + 1}^*`. -/
theorem adjoint_boundaryUp_comp_signedSymmRep (σ : symmGroup K) (d : ℕ) :
    ContinuousLinearMap.adjoint (boundaryUp K d) ∘L signedSymmRep K σ d =
      signedSymmRep K σ (d + 1) ∘L ContinuousLinearMap.adjoint (boundaryUp K d) := by
  have h := congrArg ContinuousLinearMap.adjoint (signedSymmRep_comp_boundaryUp K σ⁻¹ d)
  rwa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    adjoint_signedSymmRep, adjoint_signedSymmRep, inv_inv] at h

/-- Adjoint outgoing boundary intertwining
`B_d^* ∘L S_σ^{\mathrm{prev}, d} = S_σ^d ∘L B_d^*`. -/
theorem adjoint_boundaryDown_comp_signedSymmPrevRep (σ : symmGroup K) (d : ℕ) :
    ContinuousLinearMap.adjoint (boundaryDown K d) ∘L signedSymmPrevRep K σ d =
      signedSymmRep K σ d ∘L ContinuousLinearMap.adjoint (boundaryDown K d) := by
  have h := congrArg ContinuousLinearMap.adjoint (signedSymmPrevRep_comp_boundaryDown K σ⁻¹ d)
  rwa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    adjoint_signedSymmPrevRep, adjoint_signedSymmRep, inv_inv] at h

private theorem commute_signedSymmRep_of_uniformOdd (σ : symmGroup K) (d : ℕ)
    {f : K.HilbertChain d → K.HilbertChain d} (hf : IsUniformOddComponentwiseMap f) :
    Function.Commute f (signedSymmRep K σ d) := by
  rw [isUniformOddComponentwiseMap_def] at hf
  obtain ⟨φ, hodd, hφ⟩ := hf
  intro x; ext c
  rw [signedSymmRep_apply, hφ, hφ, signedSymmRep_apply]
  rcases simplexSign_eq_one_or_neg_one (symmCellMap σ⁻¹ d c).1.1 σ.1 with h | h
  · rw [h]; simp
  · rw [h]; simp [hodd _]

/-- Symmetry equivariance of upper coupling `G_d^↑ ∘ S_σ^d = S_σ^d ∘ G_d^↑`. -/
theorem upCoupling_comp_signedSymmRep (σ : symmGroup K) (d : ℕ)
    {fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)}
    (hf : IsUniformOddComponentwiseMap fUp) :
    upCoupling K d fUp ∘ signedSymmRep K σ d =
      signedSymmRep K σ d ∘ upCoupling K d fUp := by
  refine funext fun x ↦ ?_
  have h1 := DFunLike.congr_fun (adjoint_boundaryUp_comp_signedSymmRep K σ d) x
  have h2 := commute_signedSymmRep_of_uniformOdd K σ (d + 1) hf
    (ContinuousLinearMap.adjoint (boundaryUp K d) x)
  have h3 := DFunLike.congr_fun (signedSymmRep_comp_boundaryUp K σ d)
    (fUp (ContinuousLinearMap.adjoint (boundaryUp K d) x))
  simp only [ContinuousLinearMap.comp_apply] at h1 h3
  rw [Function.comp_apply, upCoupling_apply, h1, h2, ← h3, Function.comp_apply, upCoupling_apply]

/-- Symmetry equivariance of lower coupling `G_d^↓ ∘ S_σ^d = S_σ^d ∘ G_d^↓`. -/
theorem downCoupling_comp_signedSymmRep (σ : symmGroup K) (d : ℕ)
    {fDown : K.PrevHilbertChain d → K.PrevHilbertChain d}
    (hf : IsUniformOddComponentwiseMap fDown) :
    downCoupling K d fDown ∘ signedSymmRep K σ d =
      signedSymmRep K σ d ∘ downCoupling K d fDown := by
  refine funext fun x ↦ ?_
  have h1 := DFunLike.congr_fun (signedSymmPrevRep_comp_boundaryDown K σ d) x
  have h3 := DFunLike.congr_fun (adjoint_boundaryDown_comp_signedSymmPrevRep K σ d)
    (fDown (boundaryDown K d x))
  simp only [ContinuousLinearMap.comp_apply] at h1 h3
  have h2 : fDown (signedSymmPrevRep K σ d (boundaryDown K d x)) =
      signedSymmPrevRep K σ d (fDown (boundaryDown K d x)) := by
    cases d with
    | zero => exact Subsingleton.elim _ _
    | succ m => exact commute_signedSymmRep_of_uniformOdd K σ m hf (boundaryDown K (m + 1) x)
  rw [Function.comp_apply, downCoupling_apply, ← h1, h2, h3,
    Function.comp_apply, downCoupling_apply]

/-- Symmetry equivariance of the combined simplicial coupling `(G_d^↓ + G_d^↑) ∘ S_σ^d =
S_σ^d ∘ (G_d^↓ + G_d^↑)`. -/
theorem simplicialCoupling_comp_signedSymmRep (σ : symmGroup K) (d : ℕ)
    {fDown : K.PrevHilbertChain d → K.PrevHilbertChain d}
    (hfDown : IsUniformOddComponentwiseMap fDown)
    {fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)}
    (hfUp : IsUniformOddComponentwiseMap fUp) :
    simplicialCoupling K d fDown fUp ∘ signedSymmRep K σ d =
      signedSymmRep K σ d ∘ simplicialCoupling K d fDown fUp := by
  refine funext fun x ↦ ?_
  have hd := congrFun (downCoupling_comp_signedSymmRep K σ d hfDown) x
  have hu := congrFun (upCoupling_comp_signedSymmRep K σ d hfUp) x
  simp only [Function.comp_apply] at hd hu ⊢
  rw [simplicialCoupling_apply, hd, hu, ← map_add, simplicialCoupling_apply]

end RepresentationsAndEquivariance

/-! ### 3. Concrete symmetry calculations on `diamondComplex` -/

section DiamondSymmetryExamples

/-- Vertex transposition `swap 0 2` (vertices `1` and `3` in 1-based labels) as a symmetry of
`diamondComplex`. -/
def diamondSwap02Symm : symmGroup diamondComplex :=
  ⟨Equiv.swap 0 2, by
    rw [mem_symmGroup_iff_of_finite]
    intro s hs
    rw [mem_diamondComplex_iff] at hs ⊢
    rcases hs with ⟨hne, hsub | hsub⟩
    · refine ⟨hne.map, Or.inl ?_⟩
      intro x hx; rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
      have ha' := hsub ha; fin_cases a <;> revert ha' <;> decide
    · refine ⟨hne.map, Or.inr ?_⟩
      intro x hx; rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
      have ha' := hsub ha; fin_cases a <;> revert ha' <;> decide⟩

/-- `diamondSwap02Symm` is self-inverse in `symmGroup diamondComplex`. -/
@[simp, grind =] theorem diamondSwap02Symm_inv : diamondSwap02Symm⁻¹ = diamondSwap02Symm := by
  ext x; simp [diamondSwap02Symm]

/-- Action of `diamondSwap02Symm` on the `1`-cells `diamondE1 .. diamondE5` of `diamondComplex`. -/
theorem symmCellMap_diamondSwap02_edges :
    symmCellMap diamondSwap02Symm 1 diamondE1 = diamondE2 ∧
    symmCellMap diamondSwap02Symm 1 diamondE2 = diamondE1 ∧
    symmCellMap diamondSwap02Symm 1 diamondE3 = diamondE3 ∧
    symmCellMap diamondSwap02Symm 1 diamondE4 = diamondE5 ∧
    symmCellMap diamondSwap02Symm 1 diamondE5 = diamondE4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply RealizationCell.ext <;>
    (simp only [symmCellMap_val, diamondE1_val, diamondE2_val, diamondE3_val, diamondE4_val,
      diamondE5_val, diamondSwap02Symm]; decide)

/-- Orientation signs of `diamondE1 .. diamondE5` under `diamondSwap02Symm`: `e₁, e₂, e₃` reverse
orientation (`-1`) and `e₄, e₅` preserve orientation (`1`). -/
theorem simplexSign_diamondSwap02_edges :
    simplexSign diamondE1.1.1 diamondSwap02Symm.1 = -1 ∧
    simplexSign diamondE2.1.1 diamondSwap02Symm.1 = -1 ∧
    simplexSign diamondE3.1.1 diamondSwap02Symm.1 = -1 ∧
    simplexSign diamondE4.1.1 diamondSwap02Symm.1 = 1 ∧
    simplexSign diamondE5.1.1 diamondSwap02Symm.1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [simplexSign_eq_neg_one_pow_inversions];
      simp only [diamondE1_val, diamondE2_val, diamondE3_val, diamondE4_val, diamondE5_val,
        diamondSwap02Symm]; decide)

/-- Coordinate formula for the unsigned symmetry operator `\tilde{S}_σ^1` of `diamondSwap02Symm`
on `diamondComplex` edges. -/
theorem unsignedSymmRep_diamondSwap02_coords (x : diamondComplex.HilbertChain 1) :
    unsignedSymmRep diamondComplex diamondSwap02Symm 1 x diamondE1 = x diamondE2 ∧
    unsignedSymmRep diamondComplex diamondSwap02Symm 1 x diamondE2 = x diamondE1 ∧
    unsignedSymmRep diamondComplex diamondSwap02Symm 1 x diamondE3 = x diamondE3 ∧
    unsignedSymmRep diamondComplex diamondSwap02Symm 1 x diamondE4 = x diamondE5 ∧
    unsignedSymmRep diamondComplex diamondSwap02Symm 1 x diamondE5 = x diamondE4 := by
  have he := symmCellMap_diamondSwap02_edges
  simp only [unsignedSymmRep_apply, diamondSwap02Symm_inv, he.1, he.2.1, he.2.2.1, he.2.2.2.1,
    he.2.2.2.2, and_self]

/-- Basis action of the unsigned symmetry operator `\tilde{S}_σ^1` on `diamondE1 .. diamondE5`. -/
theorem unsignedSymmRep_diamondSwap02_hilbertBasis :
    unsignedSymmRep diamondComplex diamondSwap02Symm 1 (diamondComplex.hilbertBasis 1 diamondE1) =
      diamondComplex.hilbertBasis 1 diamondE2 ∧
    unsignedSymmRep diamondComplex diamondSwap02Symm 1 (diamondComplex.hilbertBasis 1 diamondE2) =
      diamondComplex.hilbertBasis 1 diamondE1 ∧
    unsignedSymmRep diamondComplex diamondSwap02Symm 1 (diamondComplex.hilbertBasis 1 diamondE3) =
      diamondComplex.hilbertBasis 1 diamondE3 ∧
    unsignedSymmRep diamondComplex diamondSwap02Symm 1 (diamondComplex.hilbertBasis 1 diamondE4) =
      diamondComplex.hilbertBasis 1 diamondE5 ∧
    unsignedSymmRep diamondComplex diamondSwap02Symm 1 (diamondComplex.hilbertBasis 1 diamondE5) =
      diamondComplex.hilbertBasis 1 diamondE4 := by
  have he := symmCellMap_diamondSwap02_edges
  simp only [unsignedSymmRep_hilbertBasis, he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2,
    and_self]

/-- Coordinate formula for the signed symmetry operator `S_σ^1` of `diamondSwap02Symm` on
`diamondComplex` edges. -/
theorem signedSymmRep_diamondSwap02_coords (x : diamondComplex.HilbertChain 1) :
    signedSymmRep diamondComplex diamondSwap02Symm 1 x diamondE1 = -x diamondE2 ∧
    signedSymmRep diamondComplex diamondSwap02Symm 1 x diamondE2 = -x diamondE1 ∧
    signedSymmRep diamondComplex diamondSwap02Symm 1 x diamondE3 = -x diamondE3 ∧
    signedSymmRep diamondComplex diamondSwap02Symm 1 x diamondE4 = x diamondE5 ∧
    signedSymmRep diamondComplex diamondSwap02Symm 1 x diamondE5 = x diamondE4 := by
  have he := symmCellMap_diamondSwap02_edges
  have hs := simplexSign_diamondSwap02_edges
  simp only [signedSymmRep_apply, diamondSwap02Symm_inv, he.1, he.2.1, he.2.2.1, he.2.2.2.1,
    he.2.2.2.2, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]
  norm_num

/-- Basis action of the signed symmetry operator `S_σ^1` on `diamondE1 .. diamondE5`. -/
theorem signedSymmRep_diamondSwap02_hilbertBasis :
    signedSymmRep diamondComplex diamondSwap02Symm 1 (diamondComplex.hilbertBasis 1 diamondE1) =
      -diamondComplex.hilbertBasis 1 diamondE2 ∧
    signedSymmRep diamondComplex diamondSwap02Symm 1 (diamondComplex.hilbertBasis 1 diamondE2) =
      -diamondComplex.hilbertBasis 1 diamondE1 ∧
    signedSymmRep diamondComplex diamondSwap02Symm 1 (diamondComplex.hilbertBasis 1 diamondE3) =
      -diamondComplex.hilbertBasis 1 diamondE3 ∧
    signedSymmRep diamondComplex diamondSwap02Symm 1 (diamondComplex.hilbertBasis 1 diamondE4) =
      diamondComplex.hilbertBasis 1 diamondE5 ∧
    signedSymmRep diamondComplex diamondSwap02Symm 1 (diamondComplex.hilbertBasis 1 diamondE5) =
      diamondComplex.hilbertBasis 1 diamondE4 := by
  have he := symmCellMap_diamondSwap02_edges
  have hs := simplexSign_diamondSwap02_edges
  simp only [signedSymmRep_hilbertBasis, he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2,
    hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2, Int.cast_neg, Int.cast_one, neg_one_smul,
    one_smul, and_self]

/-- Explicit coordinate comparison of `G_1^↑(\tilde{S}_σ^1 x)` and `\tilde{S}_σ^1(G_1^↑ x)` on
`diamondComplex` for a uniform odd coupling `φ`, exhibiting the discrepancy on `e₃, e₄, e₅`. -/
theorem upCoupling_diamond_unsignedSymmRep_comparison (φ : ℝ → ℝ) (hφ : Function.Odd φ)
    (x : diamondComplex.HilbertChain 1) :
    let fUp : diamondComplex.HilbertChain 2 → diamondComplex.HilbertChain 2 :=
      fun y ↦ ⟨fun t ↦ φ (y t), Memℓp.all _⟩
    let S := unsignedSymmRep diamondComplex diamondSwap02Symm 1
    upCoupling diamondComplex 1 fUp (S x) diamondE1 = φ (x diamondE2 + x diamondE1 - x diamondE3) ∧
    upCoupling diamondComplex 1 fUp (S x) diamondE2 = φ (x diamondE1 + x diamondE2 - x diamondE3) ∧
    upCoupling diamondComplex 1 fUp (S x) diamondE3 =
      φ (x diamondE3 - x diamondE2 - x diamondE1) +
        φ (x diamondE3 - x diamondE5 + x diamondE4) ∧
    upCoupling diamondComplex 1 fUp (S x) diamondE4 =
      φ (x diamondE5 - x diamondE3 - x diamondE4) ∧
    upCoupling diamondComplex 1 fUp (S x) diamondE5 =
      φ (x diamondE4 + x diamondE3 - x diamondE5) ∧
    S (upCoupling diamondComplex 1 fUp x) diamondE1 = φ (x diamondE2 + x diamondE1 - x diamondE3) ∧
    S (upCoupling diamondComplex 1 fUp x) diamondE2 = φ (x diamondE1 + x diamondE2 - x diamondE3) ∧
    S (upCoupling diamondComplex 1 fUp x) diamondE3 =
      φ (x diamondE3 - x diamondE1 - x diamondE2) +
        φ (x diamondE3 - x diamondE4 + x diamondE5) ∧
    S (upCoupling diamondComplex 1 fUp x) diamondE4 =
      φ (x diamondE5 + x diamondE3 - x diamondE4) ∧
    S (upCoupling diamondComplex 1 fUp x) diamondE5 =
      φ (x diamondE4 - x diamondE3 - x diamondE5) := by
  intro fUp S
  have hS := unsignedSymmRep_diamondSwap02_coords x
  have hcSx := upCoupling_diamond_edges_coords fUp (S x)
  have hcx := upCoupling_diamond_edges_coords fUp x
  have hadjSx := diamond_adjoint_boundaryUp_one_eval (S x)
  have hadjx := diamond_adjoint_boundaryUp_one_eval x
  have hSg := unsignedSymmRep_diamondSwap02_coords (upCoupling diamondComplex 1 fUp x)
  dsimp only [S] at hS hcSx hadjSx hSg ⊢
  have hneg1 : -φ (x diamondE2 + x diamondE1 - x diamondE3) =
      φ (x diamondE3 - x diamondE2 - x diamondE1) := by
    rw [← hφ (x diamondE2 + x diamondE1 - x diamondE3)]; congr 1; ring
  have hneg1' : -φ (x diamondE1 + x diamondE2 - x diamondE3) =
      φ (x diamondE3 - x diamondE1 - x diamondE2) := by
    rw [← hφ (x diamondE1 + x diamondE2 - x diamondE3)]; congr 1; ring
  have hneg2 : -φ (x diamondE3 - x diamondE5 + x diamondE4) =
      φ (x diamondE5 - x diamondE3 - x diamondE4) := by
    rw [← hφ (x diamondE3 - x diamondE5 + x diamondE4)]; congr 1; ring
  have hneg3 : -φ (x diamondE3 - x diamondE4 + x diamondE5) =
      φ (x diamondE4 - x diamondE3 - x diamondE5) := by
    rw [← hφ (x diamondE3 - x diamondE4 + x diamondE5)]; congr 1; ring
  let B1adj := ContinuousLinearMap.adjoint (boundaryUp diamondComplex 1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcSx.1]; change φ (B1adj (S x) diamondT1) = _
    rw [hadjSx.1, hS.1, hS.2.1, hS.2.2.1]
  · rw [hcSx.2.1]; change φ (B1adj (S x) diamondT1) = _
    rw [hadjSx.1, hS.1, hS.2.1, hS.2.2.1]; congr 1; ring
  · rw [hcSx.2.2.1]; change -φ (B1adj (S x) diamondT1) + φ (B1adj (S x) diamondT2) = _
    rw [hadjSx.1, hadjSx.2, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, hneg1]
  · rw [hcSx.2.2.2.1]; change -φ (B1adj (S x) diamondT2) = _
    rw [hadjSx.2, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, hneg2]
  · rw [hcSx.2.2.2.2]; change φ (B1adj (S x) diamondT2) = _
    rw [hadjSx.2, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2]; congr 1; ring
  · rw [hSg.1, hcx.2.1]; change φ (B1adj x diamondT1) = _
    rw [hadjx.1]; congr 1; ring
  · rw [hSg.2.1, hcx.1]; change φ (B1adj x diamondT1) = _; rw [hadjx.1]
  · rw [hSg.2.2.1, hcx.2.2.1]; change -φ (B1adj x diamondT1) + φ (B1adj x diamondT2) = _
    rw [hadjx.1, hadjx.2, hneg1']
  · rw [hSg.2.2.2.1, hcx.2.2.2.2]; change φ (B1adj x diamondT2) = _
    rw [hadjx.2]; congr 1; ring
  · rw [hSg.2.2.2.2, hcx.2.2.2.1]; change -φ (B1adj x diamondT2) = _
    rw [hadjx.2, hneg3]

/-- Explicit coordinate formulas for `G_1^↑(S_σ^1 x)` and `S_σ^1(G_1^↑ x)` on `diamondComplex`
for a uniform odd coupling `φ`, showing component-by-component agreement. -/
theorem upCoupling_diamond_signedSymmRep_coords (φ : ℝ → ℝ) (hφ : Function.Odd φ)
    (x : diamondComplex.HilbertChain 1) :
    let fUp : diamondComplex.HilbertChain 2 → diamondComplex.HilbertChain 2 :=
      fun y ↦ ⟨fun t ↦ φ (y t), Memℓp.all _⟩
    let S := signedSymmRep diamondComplex diamondSwap02Symm 1
    upCoupling diamondComplex 1 fUp (S x) diamondE1 = φ (-x diamondE2 - x diamondE1 + x diamondE3) ∧
    upCoupling diamondComplex 1 fUp (S x) diamondE2 = φ (-x diamondE1 - x diamondE2 + x diamondE3) ∧
    upCoupling diamondComplex 1 fUp (S x) diamondE3 =
      φ (-x diamondE3 + x diamondE2 + x diamondE1) +
        φ (-x diamondE3 - x diamondE5 + x diamondE4) ∧
    upCoupling diamondComplex 1 fUp (S x) diamondE4 =
      φ (x diamondE5 + x diamondE3 - x diamondE4) ∧
    upCoupling diamondComplex 1 fUp (S x) diamondE5 =
      φ (x diamondE4 - x diamondE3 - x diamondE5) ∧
    S (upCoupling diamondComplex 1 fUp x) diamondE1 = -φ (x diamondE2 + x diamondE1 - x diamondE3) ∧
    S (upCoupling diamondComplex 1 fUp x) diamondE2 = -φ (x diamondE1 + x diamondE2 - x diamondE3) ∧
    S (upCoupling diamondComplex 1 fUp x) diamondE3 =
      -φ (x diamondE3 - x diamondE1 - x diamondE2) -
        φ (x diamondE3 - x diamondE4 + x diamondE5) ∧
    S (upCoupling diamondComplex 1 fUp x) diamondE4 =
      φ (x diamondE5 + x diamondE3 - x diamondE4) ∧
    S (upCoupling diamondComplex 1 fUp x) diamondE5 =
      φ (x diamondE4 - x diamondE3 - x diamondE5) ∧
    upCoupling diamondComplex 1 fUp (S x) = S (upCoupling diamondComplex 1 fUp x) := by
  intro fUp S
  have hS := signedSymmRep_diamondSwap02_coords x
  have hcSx := upCoupling_diamond_edges_coords fUp (S x)
  have hcx := upCoupling_diamond_edges_coords fUp x
  have hadjSx := diamond_adjoint_boundaryUp_one_eval (S x)
  have hadjx := diamond_adjoint_boundaryUp_one_eval x
  have hSg := signedSymmRep_diamondSwap02_coords (upCoupling diamondComplex 1 fUp x)
  dsimp only [S] at hS hcSx hadjSx hSg ⊢
  let B1adj := ContinuousLinearMap.adjoint (boundaryUp diamondComplex 1)
  have hfUp : IsUniformOddComponentwiseMap fUp :=
    (isUniformOddComponentwiseMap_def _).mpr ⟨φ, hφ, fun _ _ ↦ rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    congrFun (upCoupling_comp_signedSymmRep diamondComplex diamondSwap02Symm 1 hfUp) x⟩
  · rw [hcSx.1]; change φ (B1adj (S x) diamondT1) = _
    rw [hadjSx.1, hS.1, hS.2.1, hS.2.2.1]; congr 1; ring
  · rw [hcSx.2.1]; change φ (B1adj (S x) diamondT1) = _
    rw [hadjSx.1, hS.1, hS.2.1, hS.2.2.1]; congr 1; ring
  · rw [hcSx.2.2.1]; change -φ (B1adj (S x) diamondT1) + φ (B1adj (S x) diamondT2) = _
    rw [hadjSx.1, hadjSx.2, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2,
      ← hφ (-x diamondE2 + -x diamondE1 - -x diamondE3)]
    congr 2; ring
  · rw [hcSx.2.2.2.1]; change -φ (B1adj (S x) diamondT2) = _
    rw [hadjSx.2, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2,
      ← hφ (-x diamondE3 - x diamondE5 + x diamondE4)]; congr 1; ring
  · rw [hcSx.2.2.2.2]; change φ (B1adj (S x) diamondT2) = _
    rw [hadjSx.2, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2]; congr 1; ring
  · rw [hSg.1, hcx.2.1]; change -φ (B1adj x diamondT1) = _
    rw [hadjx.1]; congr 2; ring
  · rw [hSg.2.1, hcx.1]; change -φ (B1adj x diamondT1) = _; rw [hadjx.1]
  · rw [hSg.2.2.1, hcx.2.2.1]; change -(-φ (B1adj x diamondT1) + φ (B1adj x diamondT2)) = _
    rw [hadjx.1, hadjx.2, ← hφ (x diamondE1 + x diamondE2 - x diamondE3)]
    have h1 : -(x diamondE1 + x diamondE2 - x diamondE3) =
        x diamondE3 - x diamondE1 - x diamondE2 := by ring
    rw [h1]; ring
  · rw [hSg.2.2.2.1, hcx.2.2.2.2]; change φ (B1adj x diamondT2) = _
    rw [hadjx.2]; congr 1; ring
  · rw [hSg.2.2.2.2, hcx.2.2.2.1]; change -φ (B1adj x diamondT2) = _
    rw [hadjx.2, ← hφ (x diamondE3 - x diamondE4 + x diamondE5)]; congr 1; ring

/-- Unsigned symmetry representation of `swap 0 2` does not commute with upper coupling on
`diamondComplex`. -/
theorem unsignedSymmRep_diamond_not_commute_upCoupling :
    upCoupling diamondComplex 1 id ∘ unsignedSymmRep diamondComplex diamondSwap02Symm 1 ≠
      unsignedSymmRep diamondComplex diamondSwap02Symm 1 ∘ upCoupling diamondComplex 1 id := by
  intro hcomm
  let x := diamondComplex.hilbertBasis 1 diamondE3
  have h := congrArg (fun g ↦ g x diamondE4) hcomm
  rw [Function.comp_apply, Function.comp_apply] at h
  have hS : unsignedSymmRep diamondComplex diamondSwap02Symm 1 x = x :=
    (unsignedSymmRep_diamondSwap02_hilbertBasis).2.2.1
  have hSg := (unsignedSymmRep_diamondSwap02_coords (upCoupling diamondComplex 1 id x)).2.2.2.1
  rw [hS, hSg] at h
  have hc := upCoupling_diamond_edges_coords id x
  dsimp only [id_eq] at hc
  rw [hc.2.2.2.1, hc.2.2.2.2, (diamond_adjoint_boundaryUp_one_eval x).2] at h
  simp only [x, diamondEdgeBasis_apply, diamondE3_val, diamondE4_val, diamondE5_val,
    show ({0, 3} : Finset (Fin 4)) ≠ {0, 2} by decide,
    show ({2, 3} : Finset (Fin 4)) ≠ {0, 2} by decide, ↓reduceIte] at h
  norm_num at h

private theorem diamond_chain1_expand (x : diamondComplex.HilbertChain 1) :
    x = x diamondE1 • diamondComplex.hilbertBasis 1 diamondE1 +
      x diamondE2 • diamondComplex.hilbertBasis 1 diamondE2 +
      x diamondE3 • diamondComplex.hilbertBasis 1 diamondE3 +
      x diamondE4 • diamondComplex.hilbertBasis 1 diamondE4 +
      x diamondE5 • diamondComplex.hilbertBasis 1 diamondE5 := by
  have hc := diamondEdgeLinearComb_coords (x diamondE1) (x diamondE2) (x diamondE3)
    (x diamondE4) (x diamondE5)
  ext e
  rcases diamond_cell1_eq_cases e with rfl | rfl | rfl | rfl | rfl
  · exact hc.1.symm
  · exact hc.2.1.symm
  · exact hc.2.2.1.symm
  · exact hc.2.2.2.1.symm
  · exact hc.2.2.2.2.symm

private theorem diamondVertexLinearComb_coords (a₀ a₁ a₂ a₃ : ℝ) :
    let v : diamondComplex.HilbertChain 0 :=
      a₀ • diamondComplex.hilbertBasis 0 (diamondVertex 0) +
      a₁ • diamondComplex.hilbertBasis 0 (diamondVertex 1) +
      a₂ • diamondComplex.hilbertBasis 0 (diamondVertex 2) +
      a₃ • diamondComplex.hilbertBasis 0 (diamondVertex 3)
    v (diamondVertex 0) = a₀ ∧ v (diamondVertex 1) = a₁ ∧
      v (diamondVertex 2) = a₂ ∧ v (diamondVertex 3) = a₃ := by
  intro v
  have eval_at : ∀ u : diamondComplex.RealizationCell 0,
      v u = a₀ * (if u.1.1 = {0} then 1 else 0) +
        a₁ * (if u.1.1 = {1} then 1 else 0) +
        a₂ * (if u.1.1 = {2} then 1 else 0) +
        a₃ * (if u.1.1 = {3} then 1 else 0) := fun u ↦ by
    simp only [v, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      diamondVertexBasis_apply, diamondVertex_val]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eval_at (diamondVertex 0), diamondVertex_val]; norm_num [
      show ({0} : Finset (Fin 4)) ≠ {1} by decide,
      show ({0} : Finset (Fin 4)) ≠ {2} by decide,
      show ({0} : Finset (Fin 4)) ≠ {3} by decide]
  · rw [eval_at (diamondVertex 1), diamondVertex_val]; norm_num [
      show ({1} : Finset (Fin 4)) ≠ {0} by decide,
      show ({1} : Finset (Fin 4)) ≠ {2} by decide,
      show ({1} : Finset (Fin 4)) ≠ {3} by decide]
  · rw [eval_at (diamondVertex 2), diamondVertex_val]; norm_num [
      show ({2} : Finset (Fin 4)) ≠ {0} by decide,
      show ({2} : Finset (Fin 4)) ≠ {1} by decide,
      show ({2} : Finset (Fin 4)) ≠ {3} by decide]
  · rw [eval_at (diamondVertex 3), diamondVertex_val]; norm_num [
      show ({3} : Finset (Fin 4)) ≠ {0} by decide,
      show ({3} : Finset (Fin 4)) ≠ {1} by decide,
      show ({3} : Finset (Fin 4)) ≠ {2} by decide]

private theorem diamond_boundaryUp0_linearComb (x : diamondComplex.HilbertChain 1) :
    boundaryUp diamondComplex 0 x =
      (-x diamondE1 - x diamondE3 - x diamondE4) •
        diamondComplex.hilbertBasis 0 (diamondVertex 0) +
      (x diamondE1 - x diamondE2) •
        diamondComplex.hilbertBasis 0 (diamondVertex 1) +
      (x diamondE2 + x diamondE3 - x diamondE5) •
        diamondComplex.hilbertBasis 0 (diamondVertex 2) +
      (x diamondE4 + x diamondE5) •
        diamondComplex.hilbertBasis 0 (diamondVertex 3) := by
  conv_lhs => rw [diamond_chain1_expand x]
  simp only [map_add, map_smul, boundaryUp_diamondE1, boundaryUp_diamondE2,
    boundaryUp_diamondE3, boundaryUp_diamondE4, boundaryUp_diamondE5]
  module

private theorem adjoint_boundaryUp0_edge_of_sub {e : diamondComplex.RealizationCell 1}
    {i j : Fin 4}
    (hb : boundaryUp diamondComplex 0 (diamondComplex.hilbertBasis 1 e) =
      diamondComplex.hilbertBasis 0 (diamondVertex j) -
        diamondComplex.hilbertBasis 0 (diamondVertex i))
    (y : diamondComplex.HilbertChain 0) :
    ContinuousLinearMap.adjoint (boundaryUp diamondComplex 0) y e =
      y (diamondVertex j) - y (diamondVertex i) := by
  rw [← diamondComplex.inner_hilbertBasis_left 1 e, ContinuousLinearMap.adjoint_inner_right,
    hb, inner_sub_left, inner_hilbertBasis_left, inner_hilbertBasis_left]

/-- Explicit coordinate formulas for `downCoupling diamondComplex 1` on `diamondComplex` edges for
a uniform odd coupling `φ`. -/
theorem downCoupling_diamond_edges_coords (φ : ℝ → ℝ) (hφ : Function.Odd φ)
    (x : diamondComplex.HilbertChain 1) :
    let fDown : diamondComplex.HilbertChain 0 → diamondComplex.HilbertChain 0 :=
      fun y ↦ ⟨fun v ↦ φ (y v), Memℓp.all _⟩
    downCoupling diamondComplex 1 fDown x diamondE1 =
      φ (x diamondE1 + x diamondE3 + x diamondE4) + φ (x diamondE1 - x diamondE2) ∧
    downCoupling diamondComplex 1 fDown x diamondE2 =
      φ (x diamondE2 + x diamondE3 - x diamondE5) + φ (x diamondE2 - x diamondE1) ∧
    downCoupling diamondComplex 1 fDown x diamondE3 =
      φ (x diamondE3 + x diamondE1 + x diamondE4) + φ (x diamondE3 + x diamondE2 - x diamondE5) ∧
    downCoupling diamondComplex 1 fDown x diamondE4 =
      φ (x diamondE4 + x diamondE1 + x diamondE3) + φ (x diamondE4 + x diamondE5) ∧
    downCoupling diamondComplex 1 fDown x diamondE5 =
      φ (x diamondE5 - x diamondE2 - x diamondE3) + φ (x diamondE5 + x diamondE4) := by
  intro fDown
  have hcB : boundaryUp diamondComplex 0 x (diamondVertex 0) =
        -x diamondE1 - x diamondE3 - x diamondE4 ∧
      boundaryUp diamondComplex 0 x (diamondVertex 1) = x diamondE1 - x diamondE2 ∧
      boundaryUp diamondComplex 0 x (diamondVertex 2) =
        x diamondE2 + x diamondE3 - x diamondE5 ∧
      boundaryUp diamondComplex 0 x (diamondVertex 3) = x diamondE4 + x diamondE5 := by
    rw [diamond_boundaryUp0_linearComb x]
    exact diamondVertexLinearComb_coords _ _ _ _
  have hv0 : φ (-x diamondE1 - x diamondE3 - x diamondE4) =
      -φ (x diamondE1 + x diamondE3 + x diamondE4) := by
    have h := hφ (x diamondE1 + x diamondE3 + x diamondE4)
    have heq : -(x diamondE1 + x diamondE3 + x diamondE4) =
        -x diamondE1 - x diamondE3 - x diamondE4 := by ring
    rwa [heq] at h
  have hv1 : -φ (x diamondE1 - x diamondE2) = φ (x diamondE2 - x diamondE1) := by
    rw [← hφ (x diamondE1 - x diamondE2)]; congr 1; ring
  have hv2 : -φ (x diamondE2 + x diamondE3 - x diamondE5) =
      φ (x diamondE5 - x diamondE2 - x diamondE3) := by
    rw [← hφ (x diamondE2 + x diamondE3 - x diamondE5)]; congr 1; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [downCoupling_succ_apply, adjoint_boundaryUp0_edge_of_sub boundaryUp_diamondE1]
    change φ (boundaryUp diamondComplex 0 x (diamondVertex 1)) -
      φ (boundaryUp diamondComplex 0 x (diamondVertex 0)) = _
    rw [hcB.1, hcB.2.1, hv0]; ring
  · rw [downCoupling_succ_apply, adjoint_boundaryUp0_edge_of_sub boundaryUp_diamondE2]
    change φ (boundaryUp diamondComplex 0 x (diamondVertex 2)) -
      φ (boundaryUp diamondComplex 0 x (diamondVertex 1)) = _
    rw [hcB.2.1, hcB.2.2.1, sub_eq_add_neg, hv1]
  · rw [downCoupling_succ_apply, adjoint_boundaryUp0_edge_of_sub boundaryUp_diamondE3]
    change φ (boundaryUp diamondComplex 0 x (diamondVertex 2)) -
      φ (boundaryUp diamondComplex 0 x (diamondVertex 0)) = _
    rw [hcB.1, hcB.2.2.1, hv0]
    have h1 : x diamondE1 + x diamondE3 + x diamondE4 =
        x diamondE3 + x diamondE1 + x diamondE4 := by ring
    have h2 : x diamondE2 + x diamondE3 - x diamondE5 =
        x diamondE3 + x diamondE2 - x diamondE5 := by ring
    rw [h1, h2]; ring
  · rw [downCoupling_succ_apply, adjoint_boundaryUp0_edge_of_sub boundaryUp_diamondE4]
    change φ (boundaryUp diamondComplex 0 x (diamondVertex 3)) -
      φ (boundaryUp diamondComplex 0 x (diamondVertex 0)) = _
    rw [hcB.1, hcB.2.2.2, hv0]
    have h1 : x diamondE1 + x diamondE3 + x diamondE4 =
        x diamondE4 + x diamondE1 + x diamondE3 := by ring
    rw [h1]; ring
  · rw [downCoupling_succ_apply, adjoint_boundaryUp0_edge_of_sub boundaryUp_diamondE5]
    change φ (boundaryUp diamondComplex 0 x (diamondVertex 3)) -
      φ (boundaryUp diamondComplex 0 x (diamondVertex 2)) = _
    rw [hcB.2.2.1, hcB.2.2.2, sub_eq_add_neg, hv2, add_comm (x diamondE4) (x diamondE5)]; ring

/-- Unsigned symmetry representation of `swap 0 2` does not commute with lower coupling on
`diamondComplex`. -/
theorem unsignedSymmRep_diamond_not_commute_downCoupling :
    downCoupling diamondComplex 1 id ∘ unsignedSymmRep diamondComplex diamondSwap02Symm 1 ≠
      unsignedSymmRep diamondComplex diamondSwap02Symm 1 ∘ downCoupling diamondComplex 1 id := by
  intro hcomm
  let x := diamondComplex.hilbertBasis 1 diamondE4
  have h : (downCoupling diamondComplex 1 id ∘
      unsignedSymmRep diamondComplex diamondSwap02Symm 1) x diamondE3 =
      (unsignedSymmRep diamondComplex diamondSwap02Symm 1 ∘
        downCoupling diamondComplex 1 id) x diamondE3 := by rw [hcomm]
  rw [Function.comp_apply, Function.comp_apply] at h
  have hS := (unsignedSymmRep_diamondSwap02_hilbertBasis).2.2.2.1
  have hSg := (unsignedSymmRep_diamondSwap02_coords (downCoupling diamondComplex 1 id x)).2.2.1
  rw [hS, hSg] at h
  let fDown : diamondComplex.HilbertChain 0 → diamondComplex.HilbertChain 0 :=
    fun y ↦ ⟨fun v ↦ id (y v), Memℓp.all _⟩
  have hfDown :
      (id : diamondComplex.PrevHilbertChain 1 → diamondComplex.PrevHilbertChain 1) = fDown := by
    ext y v; rfl
  rw [hfDown] at h
  have hc1 := (downCoupling_diamond_edges_coords id (fun _ ↦ rfl)
    (diamondComplex.hilbertBasis 1 diamondE5)).2.2.1
  have hc2 := (downCoupling_diamond_edges_coords id (fun _ ↦ rfl) x).2.2.1
  change downCoupling diamondComplex 1 fDown _ _ = _ at hc1
  change downCoupling diamondComplex 1 fDown _ _ = _ at hc2
  rw [hc1, hc2] at h
  simp only [x, id_eq, diamondEdgeBasis_apply, diamondE1_val, diamondE2_val, diamondE3_val,
    diamondE4_val, diamondE5_val,
    show ({0, 2} : Finset (Fin 4)) ≠ {2, 3} by decide,
    show ({0, 1} : Finset (Fin 4)) ≠ {2, 3} by decide,
    show ({0, 3} : Finset (Fin 4)) ≠ {2, 3} by decide,
    show ({1, 2} : Finset (Fin 4)) ≠ {2, 3} by decide,
    show ({0, 2} : Finset (Fin 4)) ≠ {0, 3} by decide,
    show ({0, 1} : Finset (Fin 4)) ≠ {0, 3} by decide,
    show ({1, 2} : Finset (Fin 4)) ≠ {0, 3} by decide,
    show ({2, 3} : Finset (Fin 4)) ≠ {0, 3} by decide, ↓reduceIte] at h
  norm_num at h

/-- Signed symmetry representation of `swap 0 2` commutes with both upper and lower coupling on
`diamondComplex` for every uniformly odd componentwise map. -/
theorem signedSymmRep_diamond_commute_couplings
    {fUp : diamondComplex.HilbertChain 2 → diamondComplex.HilbertChain 2}
    (hfUp : IsUniformOddComponentwiseMap fUp)
    {fDown : diamondComplex.PrevHilbertChain 1 → diamondComplex.PrevHilbertChain 1}
    (hfDown : IsUniformOddComponentwiseMap fDown) :
    upCoupling diamondComplex 1 fUp ∘ signedSymmRep diamondComplex diamondSwap02Symm 1 =
      signedSymmRep diamondComplex diamondSwap02Symm 1 ∘ upCoupling diamondComplex 1 fUp ∧
    downCoupling diamondComplex 1 fDown ∘ signedSymmRep diamondComplex diamondSwap02Symm 1 =
      signedSymmRep diamondComplex diamondSwap02Symm 1 ∘ downCoupling diamondComplex 1 fDown :=
  ⟨upCoupling_comp_signedSymmRep diamondComplex diamondSwap02Symm 1 hfUp,
   downCoupling_comp_signedSymmRep diamondComplex diamondSwap02Symm 1 hfDown⟩

end DiamondSymmetryExamples

end Papers.arxiv_2204_08350
