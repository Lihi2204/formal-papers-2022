module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Tang, Yue Zhou, "Equivalence and
   automorphism groups of two families of maximum scattered linear sets", arXiv:2212.13037,
   https://arxiv.org/abs/2212.13037, DOI: https://doi.org/10.1360/SSM-2022-0073. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.GroupTheory.FiniteSimpleGroup.AschbacherSpaces
public import Papers.arxiv_2212_13037.Defs

/-!
# $\mathrm{GL}(2, E)$, $\Gamma\mathrm{L}(2, E)$, and $\mathrm{P\Gamma L}(2, E)$ Actions

Action of `Matrix.GammaLinearGroup 2 E` on $F$-subspaces of `Fin 2 → E` (`gammaLinearMapSubmoduleF`)
and canonical projective action `pglAct` of `Matrix.ProjectiveGammaLinearGroup 2 E` on
`ℙ E (Fin 2 → E)`, together with equivalence predicates, stabilizer automorphism groups, and the
fractional-linear characterization `pglAct_qLinearSet_eq_iff`.

## Main declarations

* `Papers.arxiv_2212_13037.gl2Of`, `Papers.arxiv_2212_13037.gl2_det_ne_zero`
* `Papers.arxiv_2212_13037.pglAct`, `Papers.arxiv_2212_13037.mkProjectiveGammaLinear_eq_iff`
* `Papers.arxiv_2212_13037.gammaLinearMapSubmoduleF`,
  `Papers.arxiv_2212_13037.gammaLinearMapSubmoduleF_graphSubmodule_eq_iff`,
  `Papers.arxiv_2212_13037.pglAct_qLinearSet_eq_iff`
* `Papers.arxiv_2212_13037.gammaEquiv`, `Papers.arxiv_2212_13037.galGammaEquiv`,
  `Papers.arxiv_2212_13037.pglEquiv`, `Papers.arxiv_2212_13037.galPglEquiv`,
  `Papers.arxiv_2212_13037.linearSetAutGroup`,
  `Papers.arxiv_2212_13037.galLinearSetAutGroup`,
  `Papers.arxiv_2212_13037.exists_normalized_pgl_rep`

## Source correspondence

Citing `main.tex` (Sections 1--4, `arXiv:2212.13037`):

* Lines 167--178, 289--317, 392--425: $\Gamma\mathrm{L}(2, q^n)$ and
  $\mathrm{P\Gamma L}(2, q^n)$ equivalences, fractional-linear slope action, and stabilizer groups
  $\mathrm{Aut}(L_f)$.

## Formalization Notes

None (definitions module).
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2212_13037

/-! ### 1. Matrix Helpers and Projective Action `pglAct` -/

section MatrixAndPGL

variable {E : Type*} [Field E]

/-- Construct an invertible $2 \times 2$ matrix in `GL (Fin 2) E` from entries `a, b, c, d : E`
satisfying `a * d - b * c ≠ 0`, avoiding nested `!![...]` literals under `module`. -/
@[expose]
noncomputable def gl2Of (a b c d : E) (hdet : a * d - b * c ≠ 0) : GL (Fin 2) E :=
  let M : Matrix (Fin 2) (Fin 2) E :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a
      | 0, 1 => b
      | 1, 0 => c
      | 1, 1 => d
  Matrix.nonsingInvUnit M (isUnit_iff_ne_zero.mpr (by
    rw [Matrix.det_fin_two]
    exact hdet))

/-- Entry evaluation of `gl2Of`. -/
@[simp]
theorem gl2Of_val_zero_zero (a b c d : E) (hdet : a * d - b * c ≠ 0) :
    (gl2Of a b c d hdet).val 0 0 = a := rfl

/-- Entry evaluation of `gl2Of`. -/
@[simp]
theorem gl2Of_val_zero_one (a b c d : E) (hdet : a * d - b * c ≠ 0) :
    (gl2Of a b c d hdet).val 0 1 = b := rfl

/-- Entry evaluation of `gl2Of`. -/
@[simp]
theorem gl2Of_val_one_zero (a b c d : E) (hdet : a * d - b * c ≠ 0) :
    (gl2Of a b c d hdet).val 1 0 = c := rfl

/-- Entry evaluation of `gl2Of`. -/
@[simp]
theorem gl2Of_val_one_one (a b c d : E) (hdet : a * d - b * c ≠ 0) :
    (gl2Of a b c d hdet).val 1 1 = d := rfl

/-- Determinant of any `M : GL (Fin 2) E` is nonzero:
`M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 ≠ 0`. -/
theorem gl2_det_ne_zero (M : GL (Fin 2) E) :
    M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 ≠ 0 := by
  rw [← Matrix.det_fin_two M.val]
  exact (Matrix.isUnit_det_of_left_inverse M.inv_mul).ne_zero

/-- Coordinate formula for `g • ![x, y]` with `g : Matrix.GammaLinearGroup 2 E`. -/
theorem gammaLinear_smul_vec2 (M : GL (Fin 2) E) (τ : RingAut E) (x y : E) :
    (⟨M, τ⟩ : Matrix.GammaLinearGroup 2 E) • ![x, y] =
      ![M.val 0 0 * τ x + M.val 0 1 * τ y, M.val 1 0 * τ x + M.val 1 1 * τ y] := by
  ext i
  fin_cases i <;>
    simp [Matrix.gammaLinearGroup_smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

local instance instRingHomInvPairRingAut (τ : RingAut E) :
    RingHomInvPair τ.toRingHom τ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv τ

local instance instRingHomInvPairRingAutSymm (τ : RingAut E) :
    RingHomInvPair τ.symm.toRingHom τ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm τ

private def gammaSemilinearEquiv (g : Matrix.GammaLinearGroup 2 E) :
    (Fin 2 → E) ≃ₛₗ[g.right.toRingHom] (Fin 2 → E) where
  toFun v := g • v
  invFun w := g⁻¹ • w
  map_add' := Matrix.gammaLinearGroup_smul_add g
  map_smul' c v := Matrix.gammaLinearGroup_smul_scalar g c v
  left_inv v := inv_smul_smul g v
  right_inv w := smul_inv_smul g w

/-- `g • v = 0 ↔ v = 0` for `g : Matrix.GammaLinearGroup 2 E`. -/
@[simp]
theorem gammaLinear_smul_eq_zero_iff (g : Matrix.GammaLinearGroup 2 E)
    (v : Fin 2 → E) : g • v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ map_zero (gammaSemilinearEquiv g)⟩
  have h1 := inv_smul_smul g v
  rw [h] at h1
  rw [← h1]
  exact map_zero (gammaSemilinearEquiv g⁻¹)

private def pglActFun (g : Matrix.GammaLinearGroup 2 E) : Equiv.Perm (ℙ E (Fin 2 → E)) :=
  Projectivization.semilinearMapEquiv (gammaSemilinearEquiv g)

private lemma pglActFun_one : pglActFun (1 : Matrix.GammaLinearGroup 2 E) = 1 := by
  ext p
  induction p using Projectivization.ind with | h v hv =>
  rw [pglActFun, Equiv.Perm.coe_one, id_eq, Projectivization.semilinearMapEquiv_mk]
  congr 1
  exact one_smul (Matrix.GammaLinearGroup 2 E) v

private lemma pglActFun_mul (g₁ g₂ : Matrix.GammaLinearGroup 2 E) :
    pglActFun (g₁ * g₂) = pglActFun g₁ * pglActFun g₂ := by
  ext p
  induction p using Projectivization.ind with | h v hv =>
  rw [Equiv.Perm.mul_apply]
  dsimp only [pglActFun]
  rw [Projectivization.semilinearMapEquiv_mk, Projectivization.semilinearMapEquiv_mk,
    Projectivization.semilinearMapEquiv_mk]
  congr 1
  exact mul_smul g₁ g₂ v

private def pglActHom : Matrix.GammaLinearGroup 2 E →* Equiv.Perm (ℙ E (Fin 2 → E)) where
  toFun := pglActFun
  map_one' := pglActFun_one
  map_mul' := pglActFun_mul

private lemma pglActHom_eq_one_of_mem_scalar :
    Matrix.gammaScalarSubgroup 2 E ≤ pglActHom.ker := by
  rintro g ⟨u, hu⟩
  rw [MonoidHom.mem_ker]
  ext p
  induction p using Projectivization.ind with | h v hv =>
  have hg : g = Matrix.scalarToGammaLinear 2 E u := hu.symm
  subst hg
  rw [Equiv.Perm.coe_one, id_eq]
  change Projectivization.semilinearMapEquiv
      (gammaSemilinearEquiv (Matrix.scalarToGammaLinear 2 E u))
    (Projectivization.mk E v hv) = Projectivization.mk E v hv
  rw [Projectivization.semilinearMapEquiv_mk, Projectivization.mk_eq_mk_iff']
  refine ⟨u, ?_⟩
  change (u : E) • v = (gammaSemilinearEquiv (Matrix.scalarToGammaLinear 2 E u)) v
  change (u : E) • v = (Matrix.scalarToGammaLinear 2 E u) • v
  simp [Matrix.scalarToGammaLinear_smul]

/-- Projective action $\mathrm{P\Gamma L}(2, E) \to^* \mathrm{Sym}(\mathbb{P}_E(E^2))$ induced by
`Matrix.GammaLinearGroup 2 E`. -/
noncomputable def pglAct :
    Matrix.ProjectiveGammaLinearGroup 2 E →* Equiv.Perm (ℙ E (Fin 2 → E)) where
  toFun g := Quotient.liftOn' g pglActHom (by
    intro g₁ g₂ hrel
    have hinv : g₁⁻¹ * g₂ ∈ Matrix.gammaScalarSubgroup 2 E := (QuotientGroup.leftRel_apply).mp hrel
    have hker := pglActHom_eq_one_of_mem_scalar hinv
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hker
    exact hker)
  map_one' := pglActHom.map_one
  map_mul' q₁ q₂ := by
    induction q₁ using QuotientGroup.induction_on with | H g₁ =>
    induction q₂ using QuotientGroup.induction_on with | H g₂ =>
    exact pglActHom.map_mul g₁ g₂

/-- Action of a lift `g : Matrix.GammaLinearGroup 2 E` on `Projectivization.mk E v hv`. -/
@[simp]
theorem pglAct_mk_pt (g : Matrix.GammaLinearGroup 2 E) (v : Fin 2 → E) (hv : v ≠ 0) :
    pglAct (Matrix.mkProjectiveGammaLinear 2 E g) (Projectivization.mk E v hv) =
      Projectivization.mk E (g • v) (mt (gammaLinear_smul_eq_zero_iff g v).mp hv) := by
  have hp : pglAct (Matrix.mkProjectiveGammaLinear 2 E g) = pglActHom g := rfl
  exact (congrFun (congrArg DFunLike.coe hp) (Projectivization.mk E v hv)).trans
    (Projectivization.semilinearMapEquiv_mk (gammaSemilinearEquiv g) v hv)

/-- Two elements `(M₁, τ₁)` and `(M₂, τ₂)` represent the same element of `PΓL(2, E)` iff
`τ₁ = τ₂` and `M₁ = u • M₂` for some `u : Eˣ`. -/
theorem mkProjectiveGammaLinear_eq_iff (M₁ M₂ : GL (Fin 2) E) (τ₁ τ₂ : RingAut E) :
    Matrix.mkProjectiveGammaLinear 2 E ⟨M₁, τ₁⟩ =
      Matrix.mkProjectiveGammaLinear 2 E ⟨M₂, τ₂⟩ ↔
      τ₁ = τ₂ ∧ ∃ u : Eˣ, M₁ = u • M₂ := by
  have heq :
      (Matrix.mkProjectiveGammaLinear 2 E ⟨M₁, τ₁⟩ =
        Matrix.mkProjectiveGammaLinear 2 E ⟨M₂, τ₂⟩) ↔
      (QuotientGroup.mk' (Matrix.gammaScalarSubgroup 2 E) ⟨M₁, τ₁⟩ =
        QuotientGroup.mk' (Matrix.gammaScalarSubgroup 2 E) ⟨M₂, τ₂⟩) := Iff.rfl
  rw [heq, QuotientGroup.mk'_eq_mk']
  constructor
  · rintro ⟨g₀, ⟨u, rfl⟩, hmul⟩
    have hr : (⟨M₁, τ₁⟩ * Matrix.scalarToGammaLinear 2 E u).right =
        (⟨M₂, τ₂⟩ : Matrix.GammaLinearGroup 2 E).right := by
      rw [hmul]
    simp only [SemidirectProduct.mul_right, Matrix.scalarToGammaLinear_right, mul_one] at hr
    let w : Eˣ := (Units.map τ₁.toRingHom.toMonoidHom u)⁻¹
    refine ⟨hr, w, ?_⟩
    have hl : (⟨M₁, τ₁⟩ * Matrix.scalarToGammaLinear 2 E u).left = M₂ := by
      have := congrArg SemidirectProduct.left hmul
      simpa using this
    rw [← hl]
    apply Units.ext
    ext i j
    have hsc : (Matrix.gammaLinearMulAut 2 E τ₁
        (Units.map (Matrix.scalar (Fin 2)).toMonoidHom u)).val =
        Matrix.diagonal (fun _ : Fin 2 ↦ τ₁ (u : E)) := by
      ext a b
      rw [Matrix.gammaLinearMulAut_val_apply]
      by_cases hab : a = b <;> simp [hab]
    have hl_val : ((⟨M₁, τ₁⟩ * Matrix.scalarToGammaLinear 2 E u).left : GL (Fin 2) E).val =
        M₁.val * Matrix.diagonal (fun _ : Fin 2 ↦ τ₁ (u : E)) := by
      change (M₁ * Matrix.gammaLinearMulAut 2 E τ₁
        (Units.map (Matrix.scalar (Fin 2)).toMonoidHom u)).val = _
      rw [Units.val_mul, hsc]
    have hw : (w : E) = (τ₁ (u : E))⁻¹ := by simp [w]
    simp only [Units.val_smul, Matrix.smul_apply, Units.smul_def, smul_eq_mul,
      hl_val, Matrix.mul_diagonal]
    rw [hw]
    symm
    calc
      (τ₁ ↑u)⁻¹ * (M₁.val i j * τ₁ ↑u) = ((τ₁ ↑u)⁻¹ * τ₁ ↑u) * M₁.val i j := by ring
      _ = M₁.val i j := by simp [(map_ne_zero τ₁).mpr u.ne_zero]
  · rintro ⟨rfl, u, rfl⟩
    let v : Eˣ := Units.map τ₁.symm.toRingHom.toMonoidHom u⁻¹
    refine ⟨Matrix.scalarToGammaLinear 2 E v, ⟨v, rfl⟩, ?_⟩
    apply SemidirectProduct.ext
    · apply Units.ext
      ext i j
      have hsc : (Matrix.gammaLinearMulAut 2 E τ₁
          (Units.map (Matrix.scalar (Fin 2)).toMonoidHom v)).val =
          Matrix.diagonal (fun _ : Fin 2 ↦ ((u⁻¹ : Eˣ) : E)) := by
        ext a b
        rw [Matrix.gammaLinearMulAut_val_apply]
        by_cases hab : a = b <;> simp [hab, v]
      change (((u • M₂).val *
        (Matrix.gammaLinearMulAut 2 E τ₁
          (Units.map (Matrix.scalar (Fin 2)).toMonoidHom v)).val) i j) = M₂.val i j
      simp only [hsc, Matrix.mul_diagonal, Units.val_smul, Matrix.smul_apply,
        Units.smul_def, smul_eq_mul]
      calc
        (u : E) * M₂.val i j * ((u⁻¹ : Eˣ) : E) = ((u : E) * (u⁻¹ : Eˣ)) * M₂.val i j := by ring
        _ = M₂.val i j := by simp
    · simp

/-- Scaling representative matrix `M` in `PΓL(2, E)` by `u : Eˣ`. -/
theorem mkProjectiveGammaLinear_smul (u : Eˣ) (M : GL (Fin 2) E) (τ : RingAut E) :
    Matrix.mkProjectiveGammaLinear 2 E ⟨u • M, τ⟩ =
      Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩ :=
  (mkProjectiveGammaLinear_eq_iff (u • M) M τ τ).mpr ⟨rfl, u, rfl⟩

/-- Entry-scaling identity for `GL (Fin 2) E`: `(u • M).val i j = (u : E) * M.val i j`. -/
@[simp]
theorem smul_gl2_val (u : Eˣ) (M : GL (Fin 2) E) (i j : Fin 2) :
    (u • M).val i j = (u : E) * M.val i j := rfl

/-- Every `g : Matrix.ProjectiveGammaLinearGroup 2 E` admits a normalized representative
`(M, τ)` with either `M = [[1, 0], [c, d]]` (`b = 0`) or `M = [[a, 1], [c, d]]` (`b = 1`). -/
theorem exists_normalized_pgl_rep (g : Matrix.ProjectiveGammaLinearGroup 2 E) :
    ∃ (M : GL (Fin 2) E) (τ : RingAut E),
      g = Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩ ∧
        ((M.val 0 0 = 1 ∧ M.val 0 1 = 0) ∨ M.val 0 1 = 1) := by
  induction g using QuotientGroup.induction_on with | H g₀ =>
  rcases g₀ with ⟨M₀, τ⟩
  by_cases hb : M₀.val 0 1 = 0
  · have ha : M₀.val 0 0 ≠ 0 := by
      intro ha0
      have hdet := gl2_det_ne_zero M₀
      rw [ha0, hb, zero_mul, zero_mul, sub_zero] at hdet
      exact hdet rfl
    let u : Eˣ := (Units.mk0 (M₀.val 0 0) ha)⁻¹
    refine ⟨u • M₀, τ, (mkProjectiveGammaLinear_smul u M₀ τ).symm, Or.inl ⟨?_, ?_⟩⟩
    · simp [u, inv_mul_cancel₀ ha]
    · simp [hb]
  · let u : Eˣ := (Units.mk0 (M₀.val 0 1) hb)⁻¹
    refine ⟨u • M₀, τ, (mkProjectiveGammaLinear_smul u M₀ τ).symm, Or.inr ?_⟩
    simp [u, inv_mul_cancel₀ hb]

private lemma mk_one_div_eq_mk_vec {x y : E} (hx0 : x ≠ 0) :
    Projectivization.mk E (![1, y / x] : Fin 2 → E) (by simp) =
      Projectivization.mk E (![x, y] : Fin 2 → E) (fun hv ↦ hx0 (congrFun hv 0)) := by
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨(Units.mk0 x hx0)⁻¹, ?_⟩
  ext i
  fin_cases i
  · simp [inv_mul_cancel₀ hx0]
  · simp [div_eq_inv_mul]

/-- Equivalence of linear sets $L_1, L_2 \subseteq \mathbb{P}_E(E^2)$ under
$\mathrm{P\Gamma L}(2, E)$. -/
@[expose]
def pglEquiv (L₁ L₂ : Set (ℙ E (Fin 2 → E))) : Prop :=
  ∃ g : Matrix.ProjectiveGammaLinearGroup 2 E, pglAct g '' L₁ = L₂

/-- Characterization of `pglEquiv`. -/
@[simp]
theorem pglEquiv_iff (L₁ L₂ : Set (ℙ E (Fin 2 → E))) :
    pglEquiv L₁ L₂ ↔ ∃ g : Matrix.ProjectiveGammaLinearGroup 2 E, pglAct g '' L₁ = L₂ := Iff.rfl

end MatrixAndPGL

/-! ### 2. Subspace Action, Equivalence Predicates, and Automorphism Groups -/

section SubspaceAndSetEquivalence

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

variable (F) in
/-- Equivalence of linear sets under the relative group
$\mathrm{PGL}(2, E) \rtimes \mathrm{Gal}(E / F) \le \mathrm{P\Gamma L}(2, E)$. -/
@[expose]
def galPglEquiv (L₁ L₂ : Set (ℙ E (Fin 2 → E))) : Prop :=
  ∃ g : Matrix.GammaLinearGroup 2 E,
    (∀ c : F, g.right (algebraMap F E c) = algebraMap F E c) ∧
      pglAct (Matrix.mkProjectiveGammaLinear 2 E g) '' L₁ = L₂

/-- Characterization of `galPglEquiv`. -/
@[simp]
theorem galPglEquiv_iff (L₁ L₂ : Set (ℙ E (Fin 2 → E))) :
    galPglEquiv F L₁ L₂ ↔
      ∃ g : Matrix.GammaLinearGroup 2 E,
        (∀ c : F, g.right (algebraMap F E c) = algebraMap F E c) ∧
          pglAct (Matrix.mkProjectiveGammaLinear 2 E g) '' L₁ = L₂ := Iff.rfl

variable (E) in
/-- The automorphism group $\mathrm{Aut}(L_f) \le \mathrm{P\Gamma L}(2, E)$ of a linear set
$L_f$. -/
def linearSetAutGroup (f : E →ₗ[F] E) : Subgroup (Matrix.ProjectiveGammaLinearGroup 2 E) where
  carrier := {g | pglAct g '' qLinearSet E f = qLinearSet E f}
  mul_mem' := by
    intro g₁ g₂ hg₁ hg₂
    change pglAct (g₁ * g₂) '' qLinearSet E f = qLinearSet E f
    rw [map_mul, Equiv.Perm.coe_mul, Set.image_comp, hg₂, hg₁]
  one_mem' := by simp
  inv_mem' := by
    intro g hg
    change pglAct g⁻¹ '' qLinearSet E f = qLinearSet E f
    have h1 : pglAct g⁻¹ '' (pglAct g '' qLinearSet E f) = qLinearSet E f := by
      rw [← Set.image_comp, ← Equiv.Perm.coe_mul, ← map_mul, inv_mul_cancel, map_one]
      simp
    rwa [hg] at h1

/-- Membership characterization of `linearSetAutGroup`. -/
@[simp]
theorem mem_linearSetAutGroup_iff (f : E →ₗ[F] E)
    (g : Matrix.ProjectiveGammaLinearGroup 2 E) :
    g ∈ linearSetAutGroup E f ↔ pglAct g '' qLinearSet E f = qLinearSet E f := Iff.rfl

section FiniteBaseActions

variable [Finite E]

variable (F) in
/-- Pushforward of an $F$-subspace `U : Submodule F (Fin 2 → E)` by `g : GammaLinearGroup 2 E`. -/
noncomputable def gammaLinearMapSubmoduleF
    (g : Matrix.GammaLinearGroup 2 E) (U : Submodule F (Fin 2 → E)) :
    Submodule F (Fin 2 → E) where
  carrier := (g • ·) '' (U : Set (Fin 2 → E))
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, U.add_mem hu hv, Matrix.gammaLinearGroup_smul_add g u v⟩
  zero_mem' := ⟨0, U.zero_mem, (gammaLinear_smul_eq_zero_iff g 0).mpr rfl⟩
  smul_mem' c _ := by
    rintro ⟨v, hv, rfl⟩
    refine ⟨((restrictBaseRingAut F E g.right).symm c) • v, U.smul_mem _ hv, ?_⟩
    dsimp only
    rw [← IsScalarTower.algebraMap_smul E ((restrictBaseRingAut F E g.right).symm c) v,
      ← IsScalarTower.algebraMap_smul E c (g • v),
      Matrix.gammaLinearGroup_smul_scalar, ← restrictBaseRingAut_symm,
      algebraMap_restrictBaseRingAut, RingEquiv.apply_symm_apply]

variable (F) in
/-- Membership characterization for `gammaLinearMapSubmoduleF`. -/
@[simp]
theorem mem_gammaLinearMapSubmoduleF_iff
    (g : Matrix.GammaLinearGroup 2 E) (U : Submodule F (Fin 2 → E)) (v : Fin 2 → E) :
    v ∈ gammaLinearMapSubmoduleF F g U ↔ ∃ u ∈ U, g • u = v := by
  rfl

variable (F) in
/-- `gammaLinearMapSubmoduleF` preserves `Module.finrank F`. -/
theorem finrank_gammaLinearMapSubmoduleF
    (g : Matrix.GammaLinearGroup 2 E) (U : Submodule F (Fin 2 → E)) :
    Module.finrank F (gammaLinearMapSubmoduleF F g U) = Module.finrank F U := by
  have heq : U ≃ gammaLinearMapSubmoduleF F g U :=
    { toFun := fun u ↦ ⟨g • u.1, ⟨u.1, u.2, rfl⟩⟩
      invFun := fun v ↦ ⟨g⁻¹ • v.1, by
        rcases v with ⟨_, ⟨u, hu, rfl⟩⟩
        simpa [inv_smul_smul] using hu⟩
      left_inv := fun u ↦ Subtype.ext (inv_smul_smul g u.1)
      right_inv := fun v ↦ Subtype.ext (smul_inv_smul g v.1) }
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have hcard := Nat.card_congr heq
  rw [Module.natCard_eq_pow_finrank (K := F) (V := U),
    Module.natCard_eq_pow_finrank (K := F) (V := gammaLinearMapSubmoduleF F g U)] at hcard
  exact (Nat.pow_right_injective Finite.one_lt_card hcard).symm

variable (F) in
/-- Linear sets transform equivariantly under `mkProjectiveGammaLinear 2 E g`. -/
theorem pglAct_image_linearSet
    (g : Matrix.GammaLinearGroup 2 E) (U : Submodule F (Fin 2 → E)) :
    pglAct (Matrix.mkProjectiveGammaLinear 2 E g) '' Projectivization.linearSet E U =
      Projectivization.linearSet E (gammaLinearMapSubmoduleF F g U) := by
  ext Q
  constructor
  · rintro ⟨P, ⟨u, huU, hu0, rfl⟩, rfl⟩
    rw [pglAct_mk_pt]
    exact ⟨g • u, ⟨u, huU, rfl⟩, _, rfl⟩
  · rintro ⟨v, ⟨u, huU, rfl⟩, hv0, rfl⟩
    have hu0 : u ≠ 0 := mt (gammaLinear_smul_eq_zero_iff g u).mpr hv0
    refine ⟨Projectivization.mk E u hu0, ⟨u, huU, hu0, rfl⟩, ?_⟩
    rw [pglAct_mk_pt]

/-- Polynomial/functional characterization of
`gammaLinearMapSubmoduleF F ⟨M, τ⟩ (graphSubmodule F f₁) = graphSubmodule F f₂`. -/
theorem gammaLinearMapSubmoduleF_graphSubmodule_eq_iff (M : GL (Fin 2) E) (τ : RingAut E)
    (f₁ f₂ : E →ₗ[F] E) :
    gammaLinearMapSubmoduleF F ⟨M, τ⟩ (graphSubmodule F f₁) = graphSubmodule F f₂ ↔
      ∀ y : E, M.val 1 0 * y + M.val 1 1 * conjRingAut F τ f₁ y =
        f₂ (M.val 0 0 * y + M.val 0 1 * conjRingAut F τ f₁ y) := by
  constructor
  · intro h y
    have hmem : (⟨M, τ⟩ : Matrix.GammaLinearGroup 2 E) • ![τ.symm y, f₁ (τ.symm y)] ∈
        graphSubmodule F f₂ := by
      rw [← h, mem_gammaLinearMapSubmoduleF_iff]
      exact ⟨![τ.symm y, f₁ (τ.symm y)], by simp, rfl⟩
    rw [mem_graphSubmodule_iff, gammaLinear_smul_vec2, τ.apply_symm_apply] at hmem
    rw [conjRingAut_apply]
    simpa using hmem
  · intro h
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, mem_graphSubmodule_iff] at hv
      rw [mem_graphSubmodule_iff]
      have hv' : v = ![v 0, f₁ (v 0)] := by
        ext i
        fin_cases i
        · rfl
        · exact hv
      dsimp only
      rw [hv', gammaLinear_smul_vec2]
      have hy := h (τ (v 0))
      rw [conjRingAut_apply, τ.symm_apply_apply] at hy
      simpa using hy
    · rw [finrank_gammaLinearMapSubmoduleF, finrank_graphSubmodule, finrank_graphSubmodule]

private lemma pglAct_mk_graph_pt (M : GL (Fin 2) E) (τ : RingAut E) (f₁ : E →ₗ[F] E)
    {y : E} (hy0 : y ≠ 0)
    (hden : M.val 0 0 * y + M.val 0 1 * conjRingAut F τ f₁ y ≠ 0) :
    let x := τ.symm y
    let hx0 : x ≠ 0 := fun hz ↦ hy0 (by simpa [x] using congrArg τ hz)
    let hv0 : (![x, f₁ x] : Fin 2 → E) ≠ 0 := fun hv ↦ hx0 (congrFun hv 0)
    pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩)
        (Projectivization.mk E (![x, f₁ x] : Fin 2 → E) hv0) =
      Projectivization.mk E (![1, (M.val 1 0 * y + M.val 1 1 * conjRingAut F τ f₁ y) /
        (M.val 0 0 * y + M.val 0 1 * conjRingAut F τ f₁ y)] : Fin 2 → E) (by simp) := by
  intro x hx0 hv0
  rw [pglAct_mk_pt]
  have hvec : (⟨M, τ⟩ : Matrix.GammaLinearGroup 2 E) • ![x, f₁ x] =
      ![M.val 0 0 * y + M.val 0 1 * conjRingAut F τ f₁ y,
        M.val 1 0 * y + M.val 1 1 * conjRingAut F τ f₁ y] := by
    rw [gammaLinear_smul_vec2, τ.apply_symm_apply]
    rfl
  have hmk : Projectivization.mk E ((⟨M, τ⟩ : Matrix.GammaLinearGroup 2 E) • ![x, f₁ x])
        (mt (gammaLinear_smul_eq_zero_iff ⟨M, τ⟩ ![x, f₁ x]).mp hv0) =
      Projectivization.mk E (![M.val 0 0 * y + M.val 0 1 * conjRingAut F τ f₁ y,
        M.val 1 0 * y + M.val 1 1 * conjRingAut F τ f₁ y] : Fin 2 → E)
        (fun hv ↦ hden (congrFun hv 0)) := by
    congr 1
  exact hmk.trans (mk_one_div_eq_mk_vec hden).symm

/-- Fractional-linear characterization of
`pglAct (mkProjectiveGammaLinear 2 E ⟨M, τ⟩) '' qLinearSet E f₁ = qLinearSet E f₂`. -/
theorem pglAct_qLinearSet_eq_iff (M : GL (Fin 2) E) (τ : RingAut E) (f₁ f₂ : E →ₗ[F] E) :
    pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩) '' qLinearSet E f₁ = qLinearSet E f₂ ↔
      (∀ y : E, y ≠ 0 → M.val 0 0 * y + M.val 0 1 * conjRingAut F τ f₁ y ≠ 0) ∧
        {z : E | ∃ y : E, y ≠ 0 ∧
          (M.val 1 0 * y + M.val 1 1 * conjRingAut F τ f₁ y) /
            (M.val 0 0 * y + M.val 0 1 * conjRingAut F τ f₁ y) = z} = slopeSet f₂ := by
  let g : Matrix.GammaLinearGroup 2 E := ⟨M, τ⟩
  constructor
  · intro h
    have hdenom : ∀ y : E, y ≠ 0 → M.val 0 0 * y + M.val 0 1 * conjRingAut F τ f₁ y ≠ 0 := by
      intro y hy0 hzero
      have hx0 : τ.symm y ≠ 0 := fun hz ↦ hy0 (by simpa using congrArg τ hz)
      have hv0 : (![τ.symm y, f₁ (τ.symm y)] : Fin 2 → E) ≠ 0 :=
        fun hv ↦ hx0 (congrFun hv 0)
      have hp : Projectivization.mk E (![τ.symm y, f₁ (τ.symm y)] : Fin 2 → E) hv0 ∈
          qLinearSet E f₁ := ⟨![τ.symm y, f₁ (τ.symm y)], by simp, hv0, rfl⟩
      have himg : pglAct (Matrix.mkProjectiveGammaLinear 2 E g)
          (Projectivization.mk E (![τ.symm y, f₁ (τ.symm y)] : Fin 2 → E) hv0) ∈
          qLinearSet E f₂ := h ▸ Set.mem_image_of_mem _ hp
      rw [pglAct_mk_pt] at himg
      have hvec : g • ![τ.symm y, f₁ (τ.symm y)] =
          ![0, M.val 1 0 * y + M.val 1 1 * conjRingAut F τ f₁ y] := by
        rw [gammaLinear_smul_vec2, τ.apply_symm_apply]
        ext i
        fin_cases i
        · exact hzero
        · rfl
      have hc0 : M.val 1 0 * y + M.val 1 1 * conjRingAut F τ f₁ y ≠ 0 := by
        intro hc
        have hvec0 : g • ![τ.symm y, f₁ (τ.symm y)] = 0 := by
          rw [hvec, hc]
          ext i
          fin_cases i <;> rfl
        exact hv0 ((gammaLinear_smul_eq_zero_iff g _).mp hvec0)
      have hmk_inf :
          Projectivization.mk E (g • ![τ.symm y, f₁ (τ.symm y)])
              (mt (gammaLinear_smul_eq_zero_iff g ![τ.symm y, f₁ (τ.symm y)]).mp hv0) =
            Projectivization.mk E (![0, 1] : Fin 2 → E) (by simp) := by
        rw [Projectivization.mk_eq_mk_iff']
        refine ⟨Units.mk0 (M.val 1 0 * y + M.val 1 1 * conjRingAut F τ f₁ y) hc0, ?_⟩
        rw [hvec]
        ext i
        fin_cases i <;> simp
      rw [hmk_inf] at himg
      exact mk_zero_one_notMem_qLinearSet f₂ himg
    refine ⟨hdenom, ?_⟩
    ext z
    constructor
    · rintro ⟨y, hy0, rfl⟩
      have hx0 : τ.symm y ≠ 0 := fun hz ↦ hy0 (by simpa using congrArg τ hz)
      have hv0 : (![τ.symm y, f₁ (τ.symm y)] : Fin 2 → E) ≠ 0 :=
        fun hv ↦ hx0 (congrFun hv 0)
      have hp : Projectivization.mk E (![τ.symm y, f₁ (τ.symm y)] : Fin 2 → E) hv0 ∈
          qLinearSet E f₁ := ⟨![τ.symm y, f₁ (τ.symm y)], by simp, hv0, rfl⟩
      have himg : pglAct (Matrix.mkProjectiveGammaLinear 2 E g)
          (Projectivization.mk E (![τ.symm y, f₁ (τ.symm y)] : Fin 2 → E) hv0) ∈
          qLinearSet E f₂ := h ▸ Set.mem_image_of_mem _ hp
      rw [pglAct_mk_graph_pt M τ f₁ hy0 (hdenom y hy0), mk_one_mem_qLinearSet_iff] at himg
      exact himg
    · intro hz
      have hQ : Projectivization.mk E (![1, z] : Fin 2 → E) (by simp) ∈ qLinearSet E f₂ :=
        (mk_one_mem_qLinearSet_iff f₂ z).mpr hz
      rw [← h] at hQ
      obtain ⟨P, hP, hPg⟩ := hQ
      obtain ⟨d, ⟨x, hx0, rfl⟩, rfl⟩ := eq_mk_one_of_mem_qLinearSet hP
      have hy0 : τ x ≠ 0 := fun hz0 ↦ hx0 (by simpa using congrArg τ.symm hz0)
      have hxs : τ.symm (τ x) = x := τ.symm_apply_apply x
      rw [mk_one_div_eq_mk_vec hx0] at hPg
      have hpt := pglAct_mk_graph_pt M τ f₁ hy0 (hdenom (τ x) hy0)
      have hmk_eq :
          Projectivization.mk E (![x, f₁ x] : Fin 2 → E) (fun hv ↦ hx0 (congrFun hv 0)) =
            Projectivization.mk E (![τ.symm (τ x), f₁ (τ.symm (τ x))] : Fin 2 → E)
              (fun hv ↦ (fun hz0 ↦ hy0 (by simpa using congrArg τ hz0)) (congrFun hv 0)) := by
        congr 1
        rw [hxs]
      have hPg1 := (congrArg (pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩)) hmk_eq).symm.trans
        hPg
      have hPg' :
          Projectivization.mk E (![1, (M.val 1 0 * τ x + M.val 1 1 * conjRingAut F τ f₁ (τ x)) /
            (M.val 0 0 * τ x + M.val 0 1 * conjRingAut F τ f₁ (τ x))] : Fin 2 → E) (by simp) =
            Projectivization.mk E (![1, z] : Fin 2 → E) (by simp) :=
        hpt.symm.trans hPg1
      obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff' E _ _ _ _).mp hPg'
      have hu1 : (u : E) = 1 := by
        have := congrFun hu 0
        simpa using this
      refine ⟨τ x, hy0, ?_⟩
      have := congrFun hu 1
      simpa [hu1] using this.symm
  · rintro ⟨hdenom, hslope⟩
    ext Q
    constructor
    · rintro ⟨P, hP, rfl⟩
      obtain ⟨d, ⟨x, hx0, rfl⟩, rfl⟩ := eq_mk_one_of_mem_qLinearSet hP
      have hy0 : τ x ≠ 0 := fun hz ↦ hx0 (by simpa using congrArg τ.symm hz)
      have hxs : τ.symm (τ x) = x := τ.symm_apply_apply x
      rw [mk_one_div_eq_mk_vec hx0]
      have hpt := pglAct_mk_graph_pt M τ f₁ hy0 (hdenom (τ x) hy0)
      have hmk_eq :
          Projectivization.mk E (![x, f₁ x] : Fin 2 → E) (fun hv ↦ hx0 (congrFun hv 0)) =
            Projectivization.mk E (![τ.symm (τ x), f₁ (τ.symm (τ x))] : Fin 2 → E)
              (fun hv ↦ (fun hz0 ↦ hy0 (by simpa using congrArg τ hz0)) (congrFun hv 0)) := by
        congr 1
        rw [hxs]
      rw [hmk_eq, hpt, mk_one_mem_qLinearSet_iff, ← hslope]
      exact ⟨τ x, hy0, rfl⟩
    · intro hQ
      obtain ⟨z, hz, rfl⟩ := eq_mk_one_of_mem_qLinearSet hQ
      rw [← hslope] at hz
      obtain ⟨y, hy0, rfl⟩ := hz
      have hx0 : τ.symm y ≠ 0 := fun hz ↦ hy0 (by simpa using congrArg τ hz)
      have hv0 : (![τ.symm y, f₁ (τ.symm y)] : Fin 2 → E) ≠ 0 :=
        fun hv ↦ hx0 (congrFun hv 0)
      refine ⟨Projectivization.mk E (![τ.symm y, f₁ (τ.symm y)] : Fin 2 → E) hv0,
        ⟨![τ.symm y, f₁ (τ.symm y)], by simp, hv0, rfl⟩, ?_⟩
      exact pglAct_mk_graph_pt M τ f₁ hy0 (hdenom y hy0)

variable (F) in
/-- Equivalence of $F$-subspaces $U_1, U_2 \le E^2$ under $\Gamma\mathrm{L}(2, E)$. -/
@[expose]
def gammaEquiv (U₁ U₂ : Submodule F (Fin 2 → E)) : Prop :=
  ∃ g : Matrix.GammaLinearGroup 2 E, gammaLinearMapSubmoduleF F g U₁ = U₂

/-- Characterization of `gammaEquiv`. -/
@[simp]
theorem gammaEquiv_iff (U₁ U₂ : Submodule F (Fin 2 → E)) :
    gammaEquiv F U₁ U₂ ↔ ∃ g : Matrix.GammaLinearGroup 2 E, gammaLinearMapSubmoduleF F g U₁ = U₂ :=
  Iff.rfl

variable (F) in
/-- Equivalence of $F$-subspaces $U_1, U_2 \le E^2$ under the relative subgroup
$\mathrm{GL}(2, E) \rtimes \mathrm{Gal}(E / F) \le \Gamma\mathrm{L}(2, E)$. -/
@[expose]
def galGammaEquiv (U₁ U₂ : Submodule F (Fin 2 → E)) : Prop :=
  ∃ g : Matrix.GammaLinearGroup 2 E,
    (∀ c : F, g.right (algebraMap F E c) = algebraMap F E c) ∧
      gammaLinearMapSubmoduleF F g U₁ = U₂

/-- Characterization of `galGammaEquiv`. -/
@[simp]
theorem galGammaEquiv_iff (U₁ U₂ : Submodule F (Fin 2 → E)) :
    galGammaEquiv F U₁ U₂ ↔
      ∃ g : Matrix.GammaLinearGroup 2 E,
        (∀ c : F, g.right (algebraMap F E c) = algebraMap F E c) ∧
          gammaLinearMapSubmoduleF F g U₁ = U₂ := Iff.rfl

end FiniteBaseActions

variable (F E) in
/-- Relative automorphism subgroup inside $\mathrm{PGL}(2, E) \rtimes \mathrm{Gal}(E / F)$. -/
@[expose]
def galLinearSetAutGroup
    (f : E →ₗ[F] E) : Set (Matrix.ProjectiveGammaLinearGroup 2 E) :=
  {g | g ∈ linearSetAutGroup E f ∧
    ∃ M : GL (Fin 2) E, ∃ τ : E ≃ₐ[F] E,
      g = Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ.toRingEquiv⟩}

/-- Membership characterization of `galLinearSetAutGroup`. -/
@[simp]
theorem mem_galLinearSetAutGroup_iff (f : E →ₗ[F] E)
    (g : Matrix.ProjectiveGammaLinearGroup 2 E) :
    g ∈ galLinearSetAutGroup F E f ↔
      pglAct g '' qLinearSet E f = qLinearSet E f ∧
        ∃ M : GL (Fin 2) E, ∃ τ : E ≃ₐ[F] E,
          g = Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ.toRingEquiv⟩ := Iff.rfl

end SubspaceAndSetEquivalence

end Papers.arxiv_2212_13037
