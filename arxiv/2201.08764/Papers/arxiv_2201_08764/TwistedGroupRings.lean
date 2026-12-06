module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Romeo, Alanka Thomas, "Group lattices
   over division rings A tribute to the renowned Indian Mathematician K.S.S.Nambooripad",
   arXiv:2201.08764 (v1), https://arxiv.org/abs/2201.08764. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Algebra.CrossedProduct.Basic
public import Papers.arxiv_2201_08764.DivisionRingLattices
public import Papers.arxiv_2201_08764.SchreierExtensions
public import TauCeti.Algebra.CrossedProduct.Noncommutative.Basic
public import TauCeti.Algebra.CrossedProduct.Noncommutative.Gauge
public import TauCeti.Algebra.CrossedProduct.Noncommutative.Module
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Twisted Group Rings, Regular Projective Representations, and Modules

This module formalizes the twisted group ring $K(G; H)$, its regular semilinear projective
representations, the factor-system central $K$-algebra criterion, and the equivalence between
associated representations and modules over $K(G; H)$ from Section 3 of P. G. Romeo and Alanka
Thomas, *Group lattices over division rings* (`arXiv:2201.08764v1`), under standard Lean axioms,
building directly on `TauCeti.CrossedSystem` and `PaperLib.Algebra.CrossedProduct.Basic`.

## Main declarations

- `RingFactorSet.toCrossedSystem`, `TwistedGroupRing`, `TwistedGroupRing.basis`,
  `TwistedGroupRing.inc`, `TwistedGroupRing.basisUnit`: realization of the twisted group ring
  $K(G; H)$ as the noncommutative crossed product
  `TauCeti.CrossedSystem.Algebra F.toCrossedSystem` with its free left $K$-basis
  $\{\overline{g} \mid g \in G\}$, coefficient inclusion, and basis units.
- `TwistedGroupRing.repr_mul_apply_inv_mul`, `TwistedGroupRing.repr_mul_apply`,
  `TwistedGroupRing.extToUnits`: explicit convolution coordinate formulas and faithful group
  embedding $H(\chi, [-,-]) \hookrightarrow K(G; H)^\times$.
- `RingFactorSet.EquivWitness.toTwistedGroupRingAlgEquiv`,
  `RingFactorSet.EquivWitness.toTwistedGroupRingEquiv`,
  `RingFactorSet.Equiv.nonempty_twistedGroupRing_ringEquiv`: $K$-linear ring isomorphisms
  $K(G; H) \simeq K(G; H')$ induced by equivalent factor systems via
  `TauCeti.CrossedSystem.Algebra.gaugeEquiv`.
- `TwistedGroupRing.leftRegRep`, `TwistedGroupRing.leftRegRep_isAssociatedWith`,
  `TwistedGroupRing.rank_eq_card`, `three_le_rank_twistedGroupRing`,
  `TwistedGroupRing.diagLeftRegRep`, `TwistedGroupRing.diagLeftRegRep_isAssociatedWith`,
  `three_le_rank_fin_three_twistedGroupRing`: left regular and rank-$\ge 3$ amplified regular
  semilinear projective representations associated with any division-ring factor system.
- `TwistedGroupRing.IsCentralKAlgebra`, `TwistedGroupRing.isCentralKAlgebra_iff`,
  `RingFactorSet.IsProjectiveExt.twistedGroupRingAlgebra`: characterization of when $K(G; H)$ is a
  central $K$-algebra ($K$ commutative and $H$ projective) and resulting `Algebra K` instance.
- `SemilinearProjectiveRep.IsAssociatedWith.toSemilinearAction`,
  `SemilinearProjectiveRep.IsAssociatedWith.twistedGroupRingModule`,
  `SemilinearProjectiveRep.IsAssociatedWith.twistedSmul`, `TwistedGroupRing.restrictModule`,
  `TwistedGroupRing.semilinearActionOfModule`, `TwistedGroupRing.repOfModule`,
  `TwistedGroupRing.repOfModule_isAssociatedWith`,
  `SemilinearProjectiveRep.IsAssociatedWith.twistedSmul_toTwistedGroupRingEquiv`,
  `SemilinearProjectiveRep.IsAssociatedWith.compHom_toTwistedGroupRingEquiv`: mutual
  correspondence between representations associated with $H$ and left $K(G; H)$-modules via
  `TauCeti.CrossedSystem.SemilinearAction`, together with invariance under factor-system
  equivalence.

## Source correspondence

- Definition 6 & ring/isomorphism properties (lines 222–230): `RingFactorSet.toCrossedSystem`,
  `TwistedGroupRing`, `TwistedGroupRing.basis`, `TwistedGroupRing.repr_mul_apply`,
  `TwistedGroupRing.extToUnits`, `RingFactorSet.EquivWitness.toTwistedGroupRingEquiv`,
  `RingFactorSet.Equiv.nonempty_twistedGroupRing_ringEquiv`.
- Regular representation in Theorem 4 (lines 235–237): `TwistedGroupRing.leftRegRep`,
  `TwistedGroupRing.leftRegRep_isAssociatedWith`, `TwistedGroupRing.rank_eq_card`,
  `three_le_rank_twistedGroupRing`, `TwistedGroupRing.diagLeftRegRep`,
  `three_le_rank_fin_three_twistedGroupRing`.
- Algebra criterion in Theorem 6 (lines 273–279): `TwistedGroupRing.IsCentralKAlgebra`,
  `TwistedGroupRing.isCentralKAlgebra_iff`,
  `RingFactorSet.IsProjectiveExt.twistedGroupRingAlgebra`.
- Proposition 3 & summary (lines 282–298):
  `SemilinearProjectiveRep.IsAssociatedWith.toSemilinearAction`,
  `SemilinearProjectiveRep.IsAssociatedWith.twistedGroupRingModule`,
  `SemilinearProjectiveRep.IsAssociatedWith.twistedSmul`, `TwistedGroupRing.restrictModule`,
  `TwistedGroupRing.repOfModule`, `TwistedGroupRing.repOfModule_isAssociatedWith`,
  `TwistedGroupRing.repOfModule_toRingFactorSet`,
  `SemilinearProjectiveRep.IsAssociatedWith.twistedSmul_toTwistedGroupRingEquiv`,
  `SemilinearProjectiveRep.IsAssociatedWith.compHom_toTwistedGroupRingEquiv`.

## Formalization Notes

- In Theorem 4 (lines 235–237), $K(G; H)$ has left $K$-rank $|G|$, which satisfies
  $\mathrm{rank}_K\, K(G; H) \ge 3$ (the Section 2 standing condition for a $G$-lattice over $K$)
  precisely when $|G| \ge 3$ (`three_le_rank_twistedGroupRing`); for arbitrary groups $G$
  (including $|G| < 3$), the three-fold free sum $K(G; H)^3$ (`diagLeftRegRep`,
  `three_le_rank_fin_three_twistedGroupRing`) unconditionally has rank $\ge 3$ and realizes $H$.
- In the proof of Theorem 6 (line 278), specializing $\overline{g}(a\overline{h}) =
  a(\overline{g}\overline{h})$ at $h = 1$ yields $\chi(g)(a)\overline{g} =
  \overline{g}(a\overline{1}) = a\overline{g}$ (written with factors transposed as
  $(a\overline{1})\overline{g}$ in the middle step); the theorem statement itself holds as stated.
-/

public section

namespace Papers.arxiv_2201_08764

/-! ### Realization of $K(G; H)$ via `TauCeti.CrossedSystem` -/

/-- Normalized noncommutative crossed system `TauCeti.CrossedSystem ℤ K G` attached to a
division-ring factor system `F : RingFactorSet K G`. -/
def RingFactorSet.toCrossedSystem {K G : Type*} [DivisionRing K] [Group G]
    (F : RingFactorSet K G) : TauCeti.CrossedSystem ℤ K G where
  action g := (F.ringAut g).toIntAlgEquiv
  factor := F.cocycle
  factor_one_left := F.cocycle_one_left
  action_mul g h d := by
    change F.ringAut g (F.ringAut h d) * (F.cocycle g h : K) =
      (F.cocycle g h : K) * F.ringAut (g * h) d
    rw [F.ringAut_mul g h d, mul_assoc, Units.inv_mul, mul_one]
  factor_assoc g h j := by
    simpa using congrArg (Units.val : Kˣ → K) (F.cocycle_assoc g h j)

@[simp, grind =] theorem RingFactorSet.toCrossedSystem_action_apply {K G : Type*}
    [DivisionRing K] [Group G] (F : RingFactorSet K G) (g : G) (a : K) :
    F.toCrossedSystem.action g a = F.ringAut g a := by rfl

@[simp, grind =] theorem RingFactorSet.toCrossedSystem_factor {K G : Type*}
    [DivisionRing K] [Group G] (F : RingFactorSet K G) (g h : G) :
    F.toCrossedSystem.factor g h = F.cocycle g h := by rfl

/-- The twisted group ring $K(G; H)$ associated with a division-ring factor system
`F : RingFactorSet K G`, realized as the noncommutative crossed-product ring
`TauCeti.CrossedSystem.Algebra F.toCrossedSystem`. -/
abbrev TwistedGroupRing {K G : Type*} [DivisionRing K] [Group G] (F : RingFactorSet K G) :
    Type _ :=
  TauCeti.CrossedSystem.Algebra F.toCrossedSystem

namespace TwistedGroupRing

private lemma val_monomialUnit {K G : Type*} [DivisionRing K] [Group G]
    (c : TauCeti.CrossedSystem ℤ K G) (u : Kˣ) (g : G) :
    (PaperLib.CrossedSystem.Algebra.monomialUnit c u g : TauCeti.CrossedSystem.Algebra c) =
      (u : K) • TauCeti.CrossedSystem.Algebra.basis c g := by
  rw [PaperLib.CrossedSystem.Algebra.monomialUnit_def, Units.val_mul, Units.coe_map,
    PaperLib.CrossedSystem.Algebra.basisUnit_def]
  exact (TauCeti.CrossedSystem.Algebra.smul_def (u : K)
    (TauCeti.CrossedSystem.Algebra.basis c g)).symm

section RingAndBasis
variable {K G : Type*} [DivisionRing K] [Group G] {F : RingFactorSet K G}

/-- Canonical free left `K`-basis `g ↦ \overline{g}` of `TwistedGroupRing F`. -/
noncomputable abbrev basis (F : RingFactorSet K G) : Module.Basis G K (TwistedGroupRing F) :=
  TauCeti.CrossedSystem.Algebra.basis F.toCrossedSystem

/-- Canonical `ℤ`-algebra inclusion $K \hookrightarrow K(G; H)$ sending $a \mapsto a\overline{1}$.
-/
noncomputable abbrev inc (F : RingFactorSet K G) : K →ₐ[ℤ] TwistedGroupRing F :=
  TauCeti.CrossedSystem.Algebra.inc F.toCrossedSystem

/-- Each basis element $\overline{g}$ packaged as a unit in `(TwistedGroupRing F)ˣ` via
`TauCeti.CrossedSystem.Algebra.basisUnit`. -/
noncomputable abbrev basisUnit (F : RingFactorSet K G) (g : G) : (TwistedGroupRing F)ˣ :=
  PaperLib.CrossedSystem.Algebra.basisUnit F.toCrossedSystem g

/-- Coordinate of a scaled basis element `c • basis F g` in `(basis F).repr`. -/
@[grind =] theorem repr_smul_basis (c : K) (g : G) :
    (basis F).repr (c • basis F g) = Finsupp.single g c := by
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Product of `a • basis F g` and `basis F h`. -/
@[grind =] theorem smul_basis_mul_basis (g h : G) (a : K) :
    (a • basis F g) * basis F h = (a * (F.cocycle g h : K)) • basis F (g * h) := by
  rw [← one_smul K (basis F h), TauCeti.CrossedSystem.Algebra.smul_basis_mul_smul_basis]
  simp

/-- Product of `basis F g` and `b • basis F h`. -/
@[grind =] theorem basis_mul_smul_basis (g h : G) (b : K) :
    basis F g * (b • basis F h) =
      (F.ringAut g b * (F.cocycle g h : K)) • basis F (g * h) := by
  rw [← one_smul K (basis F g), TauCeti.CrossedSystem.Algebra.smul_basis_mul_smul_basis, one_mul]
  rfl

/-- Semilinear commutation of `basis F g` past left `K`-scalars:
`basis F g * (a • u) = F.ringAut g a • (basis F g * u)`. -/
@[simp, grind =] theorem basis_mul_smul (g : G) (a : K) (u : TwistedGroupRing F) :
    basis F g * (a • u) = F.ringAut g a • (basis F g * u) := by
  rw [TauCeti.CrossedSystem.Algebra.smul_def, ← mul_assoc,
    TauCeti.CrossedSystem.Algebra.basis_mul_inc, mul_assoc,
    ← TauCeti.CrossedSystem.Algebra.smul_def]
  rfl

/-- Explicit `Finsupp.sum` convolution formula for the `k`-th basis coordinate of `u * v` over any
(possibly infinite) group `G`:
$(uv)_k = \sum_{g \in G} a_g \chi(g)(b_{g^{-1}k})[g, g^{-1}k]$. -/
theorem repr_mul_apply_inv_mul (u v : TwistedGroupRing F) (k : G) :
    (basis F).repr (u * v) k =
      ((basis F).repr u).sum fun g a ↦
        a * F.ringAut g ((basis F).repr v (g⁻¹ * k)) * (F.cocycle g (g⁻¹ * k) : K) := by
  classical
  let evalK : TwistedGroupRing F →+ K :=
    ((Finsupp.lapply k : (G →₀ K) →ₗ[K] K).comp (basis F).repr.toLinearMap).toAddMonoidHom
  change evalK (u * v) = _
  rw [TauCeti.CrossedSystem.Algebra.mul_def, map_finsuppSum]
  refine Finsupp.sum_congr fun g _ ↦ ?_
  rw [map_finsuppSum]
  have hsingle : ∀ (h : G) (b : K),
      evalK (((basis F).repr u g * F.toCrossedSystem.action g b *
          (F.toCrossedSystem.factor g h : K)) • basis F (g * h)) =
        if h = g⁻¹ * k then
          (basis F).repr u g * F.ringAut g b * (F.cocycle g h : K)
        else 0 := by
    intro h b
    change (basis F).repr (((basis F).repr u g * F.ringAut g b *
      (F.cocycle g h : K)) • basis F (g * h)) k = _
    rw [repr_smul_basis, Finsupp.single_apply]
    have heq : (g * h = k) ↔ (h = g⁻¹ * k) :=
      ⟨fun hgh ↦ eq_inv_mul_of_mul_eq hgh, fun hh ↦ by rw [hh, mul_inv_cancel_left]⟩
    simp only [heq]
  simp_rw [hsingle]
  rw [Finsupp.sum, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [Finsupp.notMem_support_iff.mp hmem, map_zero, mul_zero, zero_mul]

/-- Explicit convolution coefficient formula for finite groups `G`:
$c_k = \sum_{gh = k} a_g \chi(g)(b_h)[g, h]$. -/
theorem repr_mul_apply [Fintype G] [DecidableEq G] (u v : TwistedGroupRing F) (k : G) :
    (basis F).repr (u * v) k =
      ∑ p : G × G with p.1 * p.2 = k,
        (basis F).repr u p.1 * F.ringAut p.1 ((basis F).repr v p.2) *
          (F.cocycle p.1 p.2 : K) := by
  rw [repr_mul_apply_inv_mul, Finsupp.sum_fintype _ _ (fun g ↦ by simp)]
  symm
  refine Finset.sum_nbij (fun p ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
    (fun p₁ hp₁ p₂ hp₂ hp ↦ ?_) (fun g _ ↦ ⟨(g, g⁻¹ * k), ?_, rfl⟩) (fun p hp ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    dsimp only at hp
    ext
    · exact hp
    · rw [eq_inv_mul_of_mul_eq hp₁, eq_inv_mul_of_mul_eq hp₂, hp]
  · simp [mul_inv_cancel_left]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [← eq_inv_mul_of_mul_eq hp]

/-- Multiplicative group embedding $H(\chi, [-,-]) \hookrightarrow K(G; H)^\times$ sending
`⟨u, g⟩` to `PaperLib.CrossedSystem.Algebra.monomialUnit F.toCrossedSystem u g`. -/
noncomputable def extToUnits (F : RingFactorSet K G) :
    RingSchreierExt F →* (TwistedGroupRing F)ˣ where
  toFun x := PaperLib.CrossedSystem.Algebra.monomialUnit F.toCrossedSystem x.coeff x.base
  map_one' := Units.ext <| by simp
  map_mul' x y := Units.ext <| by
    simp only [Units.val_mul, val_monomialUnit,
      TauCeti.CrossedSystem.Algebra.smul_basis_mul_smul_basis, SchreierExt.mul_coeff,
      SchreierExt.mul_base, RingFactorSet.coe_toSchreierFactorSet_aut_apply,
      RingFactorSet.toSchreierFactorSet_cocycle, RingFactorSet.toCrossedSystem_action_apply,
      RingFactorSet.toCrossedSystem_factor]

@[simp, grind =] theorem coe_extToUnits_apply (F : RingFactorSet K G) (x : RingSchreierExt F) :
    (extToUnits F x : TwistedGroupRing F) = (x.coeff : K) • basis F x.base :=
  val_monomialUnit F.toCrossedSystem x.coeff x.base

/-- `extToUnits F` embeds `RingSchreierExt F` faithfully into `(TwistedGroupRing F)ˣ`. -/
theorem extToUnits_injective (F : RingFactorSet K G) : Function.Injective (extToUnits F) := by
  intro x y hxy
  have hval : (x.coeff : K) • basis F x.base = (y.coeff : K) • basis F y.base := by
    simpa only [coe_extToUnits_apply] using congrArg Units.val hxy
  have hrepr := congrArg (basis F).repr hval
  rw [repr_smul_basis, repr_smul_basis] at hrepr
  have hbase : x.base = y.base := by
    by_contra hne
    have hx := congrArg (fun f : G →₀ K ↦ f x.base) hrepr
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hx
    exact Units.ne_zero x.coeff hx
  rw [hbase] at hrepr
  have hcoeff := congrArg (fun f : G →₀ K ↦ f y.base) hrepr
  rw [Finsupp.single_eq_same, Finsupp.single_eq_same] at hcoeff
  exact SchreierExt.ext (Units.ext hcoeff) hbase

end RingAndBasis

end TwistedGroupRing

/-! ### Isomorphism of twisted group rings for equivalent factor systems -/

namespace RingFactorSet

section TwistedGroupRingIso
variable {K G : Type*} [DivisionRing K] [Group G] {F F' : RingFactorSet K G}

/-- Symmetry of `RingFactorSet.EquivWitness`: if `μ` witnesses `F ~ F'`, then `g ↦ (μ g)⁻¹`
witnesses `F' ~ F`. -/
theorem EquivWitness.symm {μ : G → Kˣ} (hμ : F.EquivWitness F' μ) :
    F'.EquivWitness F (fun g ↦ (μ g)⁻¹) :=
  equivWitness_iff_toSchreierFactorSet.mpr (equivWitness_iff_toSchreierFactorSet.mp hμ).symm

/-- `ℤ`-algebra isomorphism `TwistedGroupRing F ≃ₐ[ℤ] TwistedGroupRing F'` induced by
`hμ : F.EquivWitness F' μ` via `TauCeti.CrossedSystem.Algebra.gaugeEquiv`, sending
`basis F g ↦ (μ g : K) • basis F' g` and fixing `K`. -/
noncomputable def EquivWitness.toTwistedGroupRingAlgEquiv {μ : G → Kˣ}
    (hμ : F.EquivWitness F' μ) : TwistedGroupRing F ≃ₐ[ℤ] TwistedGroupRing F' :=
  TauCeti.CrossedSystem.Algebra.gaugeEquiv F'.toCrossedSystem F.toCrossedSystem μ
    (equivWitness_iff.mp hμ).2.2
    (fun g d ↦ by
      change F.ringAut g d = (μ g : K) * F'.ringAut g d * (↑(μ g)⁻¹ : K)
      rw [(equivWitness_iff.mp hμ).1 g d]; simp [mul_assoc])
    (fun g h ↦ by
      have hc : (F.cocycle g h : K) * (μ (g * h) : K) =
          (μ g : K) * F'.ringAut g (μ h : K) * (F'.cocycle g h : K) := by
        simpa [Units.val_mul] using
          congrArg (Units.val : Kˣ → K) ((equivWitness_iff.mp hμ).2.1 g h)
      change (F.cocycle g h : K) =
        (μ g : K) * F'.ringAut g (μ h : K) * (F'.cocycle g h : K) * (↑(μ (g * h))⁻¹ : K)
      calc (F.cocycle g h : K)
          = (F.cocycle g h : K) * (μ (g * h) : K) * (↑(μ (g * h))⁻¹ : K) := by
            rw [mul_assoc, Units.mul_inv, mul_one]
        _ = (μ g : K) * F'.ringAut g (μ h : K) * (F'.cocycle g h : K) *
              (↑(μ (g * h))⁻¹ : K) := by
            rw [hc])

/-- Ring isomorphism `TwistedGroupRing F ≃+* TwistedGroupRing F'` induced by
`hμ : F.EquivWitness F' μ`, sending `a • basis F g ↦ (a * (μ g : K)) • basis F' g`. -/
noncomputable def EquivWitness.toTwistedGroupRingEquiv {μ : G → Kˣ}
    (hμ : F.EquivWitness F' μ) : TwistedGroupRing F ≃+* TwistedGroupRing F' :=
  hμ.toTwistedGroupRingAlgEquiv.toRingEquiv

@[simp, grind =] theorem EquivWitness.toTwistedGroupRingEquiv_basis {μ : G → Kˣ}
    (hμ : F.EquivWitness F' μ) (g : G) :
    hμ.toTwistedGroupRingEquiv (TwistedGroupRing.basis F g) =
      (μ g : K) • TwistedGroupRing.basis F' g :=
  TauCeti.CrossedSystem.Algebra.gaugeEquiv_basis _ _ _ _ _ _ g

/-- `hμ.toTwistedGroupRingEquiv` commutes with the canonical inclusion `TwistedGroupRing.inc`. -/
@[simp, grind =] theorem EquivWitness.toTwistedGroupRingEquiv_inc {μ : G → Kˣ}
    (hμ : F.EquivWitness F' μ) (a : K) :
    hμ.toTwistedGroupRingEquiv (TwistedGroupRing.inc F a) = TwistedGroupRing.inc F' a :=
  TauCeti.CrossedSystem.Algebra.gaugeEquiv_inc _ _ _ _ _ _ a

/-- `hμ.toTwistedGroupRingEquiv` is left `K`-linear. -/
@[simp, grind =] theorem EquivWitness.toTwistedGroupRingEquiv_smul {μ : G → Kˣ}
    (hμ : F.EquivWitness F' μ) (c : K) (u : TwistedGroupRing F) :
    hμ.toTwistedGroupRingEquiv (c • u) = c • hμ.toTwistedGroupRingEquiv u := by
  rw [TauCeti.CrossedSystem.Algebra.smul_def, map_mul, hμ.toTwistedGroupRingEquiv_inc,
    ← TauCeti.CrossedSystem.Algebra.smul_def]

@[grind =] theorem EquivWitness.toTwistedGroupRingEquiv_smul_basis {μ : G → Kˣ}
    (hμ : F.EquivWitness F' μ) (a : K) (g : G) :
    hμ.toTwistedGroupRingEquiv (a • TwistedGroupRing.basis F g) =
      (a * (μ g : K)) • TwistedGroupRing.basis F' g := by
  rw [hμ.toTwistedGroupRingEquiv_smul, hμ.toTwistedGroupRingEquiv_basis, smul_smul]

/-- Equivalent division-ring factor systems define isomorphic twisted group rings. -/
theorem Equiv.nonempty_twistedGroupRing_ringEquiv (h : F.Equiv F') :
    Nonempty (TwistedGroupRing F ≃+* TwistedGroupRing F') := by
  rw [equiv_iff] at h
  exact let ⟨_, hμ⟩ := h; ⟨hμ.toTwistedGroupRingEquiv⟩

end TwistedGroupRingIso

end RingFactorSet

/-! ### Left regular and amplified regular semilinear projective representations -/

namespace TwistedGroupRing

section RegularRepresentations
universe u

/-- Left regular semilinear projective representation `ρ(g)(v) = \overline{g} v` of `G` on
`TwistedGroupRing F`. -/
noncomputable def leftRegRep {K G : Type*} [DivisionRing K] [Group G] (F : RingFactorSet K G) :
    SemilinearProjectiveRep G K (TwistedGroupRing F) where
  toFun g := SemilinearAut.mk'
    { toFun := fun v ↦ basis F g * v
      invFun := fun v ↦ (↑(extToUnits F ⟨1, g⟩)⁻¹ : TwistedGroupRing F) * v
      left_inv := fun v ↦ by
        have hval : (extToUnits F ⟨1, g⟩ : TwistedGroupRing F) = basis F g := by
          rw [coe_extToUnits_apply, Units.val_one, one_smul]
        dsimp only
        rw [← mul_assoc, ← hval, Units.inv_mul, one_mul]
      right_inv := fun v ↦ by
        have hval : (extToUnits F ⟨1, g⟩ : TwistedGroupRing F) = basis F g := by
          rw [coe_extToUnits_apply, Units.val_one, one_smul]
        dsimp only
        rw [← mul_assoc, ← hval, Units.mul_inv, one_mul]
      map_add' := fun v₁ v₂ ↦ mul_add (basis F g) v₁ v₂ }
    (F.ringAut g) (fun a v ↦ basis_mul_smul g a v)
  exists_factor g h := ⟨F.cocycle g h, SemilinearAut.ext fun v ↦ by
    change basis F g * (basis F h * v) = (F.cocycle g h : K) • (basis F (g * h) * v)
    rw [← mul_assoc, TauCeti.CrossedSystem.Algebra.basis_mul_basis,
      ← TauCeti.CrossedSystem.Algebra.smul_def, smul_mul_assoc]
    rfl⟩

@[simp, grind =] theorem leftRegRep_apply {K G : Type*} [DivisionRing K] [Group G]
    (F : RingFactorSet K G) (g : G) (v : TwistedGroupRing F) :
    leftRegRep F g v = basis F g * v := by rfl

/-- `leftRegRep F` is associated with the given factor system `F`. -/
theorem leftRegRep_isAssociatedWith {K G : Type*} [DivisionRing K] [Group G]
    (F : RingFactorSet K G) : (leftRegRep F).IsAssociatedWith F := by
  rw [SemilinearProjectiveRep.isAssociatedWith_iff]
  exact ⟨fun g a v ↦ basis_mul_smul g a v, fun g h ↦ SemilinearAut.ext fun v ↦ by
    change basis F g * (basis F h * v) = (F.cocycle g h : K) • (basis F (g * h) * v)
    rw [← mul_assoc, TauCeti.CrossedSystem.Algebra.basis_mul_basis,
      ← TauCeti.CrossedSystem.Algebra.smul_def, smul_mul_assoc]
    rfl⟩

/-- `leftRegRep F` is normalized (`leftRegRep F 1 = 1`). -/
theorem leftRegRep_isNormalized {K G : Type*} [DivisionRing K] [Group G] (F : RingFactorSet K G) :
    (leftRegRep F).IsNormalized := (leftRegRep_isAssociatedWith F).isNormalized
/-- The factor system extracted from `leftRegRep F` recovers `F` identically. -/
@[simp, grind =] theorem leftRegRep_toRingFactorSet {K G : Type*} [DivisionRing K] [Group G]
    (F : RingFactorSet K G) :
    (leftRegRep F).toRingFactorSet (leftRegRep_isNormalized F) = F :=
  (leftRegRep_isAssociatedWith F).toRingFactorSet_eq
/-- The normalized factor system extracted from `leftRegRep F` recovers `F` identically. -/
@[simp, grind =] theorem leftRegRep_normalizedRingFactorSet {K G : Type*} [DivisionRing K]
    [Group G] (F : RingFactorSet K G) : (leftRegRep F).normalizedRingFactorSet = F :=
  (leftRegRep_isAssociatedWith F).normalizedRingFactorSet_eq

/-- Left `K`-rank of `TwistedGroupRing F` equals `Cardinal.mk G`. -/
theorem rank_eq_card {K G : Type u} [DivisionRing K] [Group G] (F : RingFactorSet K G) :
    Module.rank K (TwistedGroupRing F) = Cardinal.mk G := (basis F).mk_eq_rank''.symm

/-- Three-fold diagonal left regular representation `diagLeftRegRep F g v i = basis F g * v i` on
`Fin 3 → TwistedGroupRing F`, providing a rank-$\ge 3$ carrier realizing `F` for arbitrary `G`. -/
noncomputable def diagLeftRegRep {K G : Type*} [DivisionRing K] [Group G] (F : RingFactorSet K G) :
    SemilinearProjectiveRep G K (Fin 3 → TwistedGroupRing F) where
  toFun g := SemilinearAut.mk'
    { toFun := fun v i ↦ basis F g * v i
      invFun := fun v i ↦ (↑(extToUnits F ⟨1, g⟩)⁻¹ : TwistedGroupRing F) * v i
      left_inv := fun v ↦ funext fun i ↦ by
        have hval : (extToUnits F ⟨1, g⟩ : TwistedGroupRing F) = basis F g := by
          rw [coe_extToUnits_apply, Units.val_one, one_smul]
        dsimp only
        rw [← mul_assoc, ← hval, Units.inv_mul, one_mul]
      right_inv := fun v ↦ funext fun i ↦ by
        have hval : (extToUnits F ⟨1, g⟩ : TwistedGroupRing F) = basis F g := by
          rw [coe_extToUnits_apply, Units.val_one, one_smul]
        dsimp only
        rw [← mul_assoc, ← hval, Units.mul_inv, one_mul]
      map_add' := fun v₁ v₂ ↦ funext fun i ↦ mul_add (basis F g) (v₁ i) (v₂ i) }
    (F.ringAut g) (fun a v ↦ funext fun i ↦ basis_mul_smul g a (v i))
  exists_factor g h := ⟨F.cocycle g h, SemilinearAut.ext fun v ↦ funext fun i ↦ by
    change basis F g * (basis F h * v i) = (F.cocycle g h : K) • (basis F (g * h) * v i)
    rw [← mul_assoc, TauCeti.CrossedSystem.Algebra.basis_mul_basis,
      ← TauCeti.CrossedSystem.Algebra.smul_def, smul_mul_assoc]
    rfl⟩

@[simp, grind =] theorem diagLeftRegRep_apply {K G : Type*} [DivisionRing K] [Group G]
    (F : RingFactorSet K G) (g : G) (v : Fin 3 → TwistedGroupRing F) (i : Fin 3) :
    diagLeftRegRep F g v i = basis F g * v i := by rfl

/-- `diagLeftRegRep F` is associated with the factor system `F`. -/
theorem diagLeftRegRep_isAssociatedWith {K G : Type*} [DivisionRing K] [Group G]
    (F : RingFactorSet K G) : (diagLeftRegRep F).IsAssociatedWith F := by
  rw [SemilinearProjectiveRep.isAssociatedWith_iff]
  exact ⟨fun g a v ↦ funext fun i ↦ basis_mul_smul g a (v i),
    fun g h ↦ SemilinearAut.ext fun v ↦ funext fun i ↦ by
      change basis F g * (basis F h * v i) = (F.cocycle g h : K) • (basis F (g * h) * v i)
      rw [← mul_assoc, TauCeti.CrossedSystem.Algebra.basis_mul_basis,
        ← TauCeti.CrossedSystem.Algebra.smul_def, smul_mul_assoc]
      rfl⟩

/-- `diagLeftRegRep F` is normalized (`diagLeftRegRep F 1 = 1`). -/
theorem diagLeftRegRep_isNormalized {K G : Type*} [DivisionRing K] [Group G]
    (F : RingFactorSet K G) : (diagLeftRegRep F).IsNormalized :=
  (diagLeftRegRep_isAssociatedWith F).isNormalized
/-- The factor system extracted from `diagLeftRegRep F` recovers `F` identically. -/
@[simp, grind =] theorem diagLeftRegRep_toRingFactorSet {K G : Type*} [DivisionRing K] [Group G]
    (F : RingFactorSet K G) :
    (diagLeftRegRep F).toRingFactorSet (diagLeftRegRep_isNormalized F) = F :=
  (diagLeftRegRep_isAssociatedWith F).toRingFactorSet_eq
/-- The normalized factor system extracted from `diagLeftRegRep F` recovers `F` identically. -/
@[simp, grind =] theorem diagLeftRegRep_normalizedRingFactorSet {K G : Type*} [DivisionRing K]
    [Group G] (F : RingFactorSet K G) : (diagLeftRegRep F).normalizedRingFactorSet = F :=
  (diagLeftRegRep_isAssociatedWith F).normalizedRingFactorSet_eq

end RegularRepresentations

end TwistedGroupRing

/-- Whenever `3 ≤ Cardinal.mk G`, the twisted group ring `TwistedGroupRing F` satisfies
`3 ≤ Module.rank K (TwistedGroupRing F)`. -/
theorem three_le_rank_twistedGroupRing {K G : Type*} [DivisionRing K] [Group G]
    (F : RingFactorSet K G) (hG : 3 ≤ Cardinal.mk G) :
    3 ≤ Module.rank K (TwistedGroupRing F) := by
  have hfin : Cardinal.lift (Cardinal.mk (Fin 3)) ≤ Cardinal.lift.{0} (Cardinal.mk G) := by
    simpa using hG
  obtain ⟨emb⟩ := Cardinal.lift_mk_le'.mp hfin
  change ((3 : ℕ) : Cardinal) ≤ Module.rank K (TwistedGroupRing F)
  exact Module.le_rank_iff.mpr ⟨fun i ↦ TwistedGroupRing.basis F (emb i),
    (TwistedGroupRing.basis F).linearIndependent.comp emb emb.injective⟩

/-- For every division ring `K`, group `G`, and factor system `F : RingFactorSet K G` (even when
`|G| < 3`), the three-fold free module `Fin 3 → TwistedGroupRing F` has left `K`-rank at least `3`.
-/
theorem three_le_rank_fin_three_twistedGroupRing {K G : Type*} [DivisionRing K] [Group G]
    (F : RingFactorSet K G) : 3 ≤ Module.rank K (Fin 3 → TwistedGroupRing F) := by
  change ((3 : ℕ) : Cardinal) ≤ Module.rank K (Fin 3 → TwistedGroupRing F)
  refine Module.le_rank_iff.mpr ⟨fun j ↦ Pi.single j (1 : TwistedGroupRing F), ?_⟩
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hi : (∑ x : Fin 3, c x • Pi.single x (1 : TwistedGroupRing F)) i = 0 := by rw [hc]; rfl
  rw [Finset.sum_apply, Finset.sum_eq_single i
    (fun j _ hji ↦ by rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hji), smul_zero])
    (fun hi' ↦ absurd (Finset.mem_univ i) hi'), Pi.smul_apply, Pi.single_eq_same] at hi
  apply TauCeti.CrossedSystem.Algebra.inc_injective (c := F.toCrossedSystem)
  rw [TauCeti.CrossedSystem.Algebra.inc_apply, TauCeti.CrossedSystem.Algebra.basis_one, hi,
    map_zero]

/-! ### Central $K$-algebra criterion at the factor-system level -/

namespace TwistedGroupRing

section CentralKAlgebra
variable {K G : Type*} [DivisionRing K] [Group G]

/-- Predicate asserting that `TwistedGroupRing F` satisfies the $K$-algebra bilinearity law
`(a • u) * v = a • (u * v) ∧ u * (a • v) = a • (u * v)` for all `a : K` and
`u, v : TwistedGroupRing F`. -/
def IsCentralKAlgebra (F : RingFactorSet K G) : Prop :=
  ∀ (a : K) (u v : TwistedGroupRing F), (a • u) * v = a • (u * v) ∧ u * (a • v) = a • (u * v)

/-- Definitional unfolding of `TwistedGroupRing.IsCentralKAlgebra`. -/
theorem isCentralKAlgebra_def (F : RingFactorSet K G) :
    IsCentralKAlgebra F =
      ∀ (a : K) (u v : TwistedGroupRing F),
        (a • u) * v = a • (u * v) ∧ u * (a • v) = a • (u * v) := by rfl
/-- Unfolded equivalence form of `TwistedGroupRing.IsCentralKAlgebra`. -/
theorem isCentralKAlgebra_iff_forall {F : RingFactorSet K G} :
    IsCentralKAlgebra F ↔
      ∀ (a : K) (u v : TwistedGroupRing F),
        (a • u) * v = a • (u * v) ∧ u * (a • v) = a • (u * v) := (Iff.rfl)

/-- Factor-system characterization of when $K(G; H)$ is a central $K$-algebra:
`TwistedGroupRing.IsCentralKAlgebra F` holds if and only if `F` is a projective extension
(`∀ g, F.ringAut g = RingEquiv.refl K`) and `K` is commutative (`∀ a b : K, a * b = b * a`). -/
@[simp, grind =] theorem isCentralKAlgebra_iff {F : RingFactorSet K G} :
    IsCentralKAlgebra F ↔ F.IsProjectiveExt ∧ ∀ a b : K, a * b = b * a := by
  refine ⟨fun h ↦ ⟨RingFactorSet.isProjectiveExt_iff.mpr fun g ↦ RingEquiv.ext fun a ↦ ?_,
      fun a b ↦ ?_⟩, fun ⟨hp, hcomm⟩ a u v ↦ ⟨smul_mul_assoc a u v, ?_⟩⟩
  · have hg := (h a (basis F g) (basis F 1)).2
    rw [← TauCeti.CrossedSystem.Algebra.inc_apply, TauCeti.CrossedSystem.Algebra.basis_mul_inc,
      ← TauCeti.CrossedSystem.Algebra.smul_def, TauCeti.CrossedSystem.Algebra.basis_one,
      mul_one] at hg
    have hrepr := congrArg (fun w ↦ (basis F).repr w g) hg
    simpa only [RingFactorSet.toCrossedSystem_action_apply, repr_smul_basis,
      Finsupp.single_eq_same, RingEquiv.refl_apply] using hrepr
  · have hab := (h a (b • basis F 1) (basis F 1)).2
    simp only [TauCeti.CrossedSystem.Algebra.smul_basis_mul_smul_basis, smul_basis_mul_basis,
      RingFactorSet.toCrossedSystem_action_apply, RingFactorSet.toCrossedSystem_factor,
      RingFactorSet.ringAut_one, RingEquiv.refl_apply, RingFactorSet.cocycle_one_one,
      Units.val_one, mul_one, smul_smul] at hab
    have hrepr := (congrArg (fun w ↦ (basis F).repr w 1) hab).symm
    simpa only [repr_smul_basis, Finsupp.single_eq_same] using hrepr
  · rw [RingFactorSet.isProjectiveExt_iff] at hp
    induction u using TauCeti.CrossedSystem.Algebra.induction_on with
    | zero => simp
    | add u₁ u₂ hu₁ hu₂ => rw [add_mul, add_mul, smul_add, hu₁, hu₂]
    | smul_basis g b =>
      induction v using TauCeti.CrossedSystem.Algebra.induction_on with
      | zero => simp
      | add v₁ v₂ hv₁ hv₂ => rw [smul_add, mul_add, mul_add, smul_add, hv₁, hv₂]
      | smul_basis k c =>
        rw [smul_smul, TauCeti.CrossedSystem.Algebra.smul_basis_mul_smul_basis,
          TauCeti.CrossedSystem.Algebra.smul_basis_mul_smul_basis, smul_smul]
        simp only [RingFactorSet.toCrossedSystem_action_apply, hp g, RingEquiv.refl_apply,
          ← mul_assoc b a c, hcomm b a, mul_assoc]

end CentralKAlgebra

end TwistedGroupRing

namespace RingFactorSet

section FieldAlgebra
variable {K G : Type*} [Field K] [Group G] {F : RingFactorSet K G}

/-- Over a field `K`, any projective factor system `h : F.IsProjectiveExt` equips
`TwistedGroupRing F` with a canonical `Algebra K (TwistedGroupRing F)` structure compatible with
its left `K`-module scalar multiplication. -/
@[expose, instance_reducible]
noncomputable def IsProjectiveExt.twistedGroupRingAlgebra (h : F.IsProjectiveExt) :
    Algebra K (TwistedGroupRing F) :=
  Algebra.ofModule (fun a u v ↦ smul_mul_assoc a u v)
    (fun a u v ↦ ((TwistedGroupRing.isCentralKAlgebra_iff_forall.mp
      (TwistedGroupRing.isCentralKAlgebra_iff.mpr ⟨h, mul_comm⟩)) a u v).2)

/-- Scalar multiplication in `h.twistedGroupRingAlgebra` agrees definitionally with `•`. -/
@[simp, grind =] theorem IsProjectiveExt.twistedGroupRingAlgebra_smul (h : F.IsProjectiveExt)
    (a : K) (u : TwistedGroupRing F) :
    @SMul.smul K (TwistedGroupRing F) h.twistedGroupRingAlgebra.toSMul a u = a • u := by rfl
/-- The `algebraMap` of `h.twistedGroupRingAlgebra` equals `(TwistedGroupRing.inc F).toRingHom`. -/
@[simp] theorem IsProjectiveExt.twistedGroupRingAlgebra_algebraMap
    (h : F.IsProjectiveExt) :
    @algebraMap K (TwistedGroupRing F) _ _ h.twistedGroupRingAlgebra =
      (TwistedGroupRing.inc F).toRingHom :=
  RingHom.ext fun a ↦ by
    change a • (1 : TwistedGroupRing F) = TwistedGroupRing.inc F a
    rw [TauCeti.CrossedSystem.Algebra.inc_apply, TauCeti.CrossedSystem.Algebra.basis_one]

end FieldAlgebra

end RingFactorSet

/-! ### Correspondence between associated representations and $K(G; H)$-modules -/

namespace SemilinearProjectiveRep

section ModuleFromAssociated
variable {G K V : Type*} [Group G] [DivisionRing K] [AddCommGroup V] [Module K V]
  {ρ : SemilinearProjectiveRep G K V} {F : RingFactorSet K G}

/-- Packages an associated semilinear projective representation `hρ : ρ.IsAssociatedWith F` as a
`TauCeti.CrossedSystem.SemilinearAction F.toCrossedSystem V`. -/
noncomputable def IsAssociatedWith.toSemilinearAction (hρ : ρ.IsAssociatedWith F) :
    TauCeti.CrossedSystem.SemilinearAction F.toCrossedSystem V where
  operator g := (ρ g).toAddEquiv.toAddMonoidHom.toIntLinearMap
  operator_one := by
    ext v
    change ρ 1 v = v
    rw [isNormalized_iff.mp hρ.isNormalized, SemilinearAut.one_apply]
  operator_smul g d v := (SemilinearProjectiveRep.isAssociatedWith_iff.mp hρ).1 g d v
  operator_mul g h v := by
    change (ρ g * ρ h) v = (F.cocycle g h : K) • ρ (g * h) v
    rw [(SemilinearProjectiveRep.isAssociatedWith_iff.mp hρ).2 g h, SemilinearAut.units_smul_apply]

@[simp, grind =] theorem IsAssociatedWith.toSemilinearAction_operator_apply
    (hρ : ρ.IsAssociatedWith F) (g : G) (v : V) :
    hρ.toSemilinearAction.operator g v = ρ g v := by rfl

/-- Left `Module (TwistedGroupRing F) V` induced by `hρ : ρ.IsAssociatedWith F` via
`TauCeti.CrossedSystem.SemilinearAction.module`. -/
@[instance_reducible]
noncomputable def IsAssociatedWith.twistedGroupRingModule (hρ : ρ.IsAssociatedWith F) :
    Module (TwistedGroupRing F) V :=
  hρ.toSemilinearAction.module

/-- Explicit action `hρ.twistedSmul s v` of `s : TwistedGroupRing F` on `v : V`, definitionally
equal to `@SMul.smul _ _ hρ.twistedGroupRingModule.toSMul s v`. -/
noncomputable def IsAssociatedWith.twistedSmul (hρ : ρ.IsAssociatedWith F)
    (s : TwistedGroupRing F) (v : V) : V :=
  hρ.toSemilinearAction.toAlgHom s v

/-- Definitional unfolding of `hρ.twistedSmul`. -/
theorem IsAssociatedWith.twistedSmul_def (hρ : ρ.IsAssociatedWith F)
    (s : TwistedGroupRing F) (v : V) :
    hρ.twistedSmul s v = hρ.toSemilinearAction.toAlgHom s v := by rfl

/-- Definitional agreement between `hρ.twistedSmul` and `hρ.twistedGroupRingModule.toSMul`. -/
theorem IsAssociatedWith.twistedSmul_eq_smul (hρ : ρ.IsAssociatedWith F)
    (s : TwistedGroupRing F) (v : V) :
    hρ.twistedSmul s v = @SMul.smul _ _ hρ.twistedGroupRingModule.toSMul s v := by rfl

@[grind =] theorem IsAssociatedWith.twistedSmul_smul_basis (hρ : ρ.IsAssociatedWith F)
    (a : K) (g : G) (v : V) :
    hρ.twistedSmul (a • TwistedGroupRing.basis F g) v = a • ρ g v :=
  hρ.toSemilinearAction.toAlgHom_smul_basis g a v

@[simp, grind =] theorem IsAssociatedWith.twistedSmul_basis (hρ : ρ.IsAssociatedWith F)
    (g : G) (v : V) : hρ.twistedSmul (TwistedGroupRing.basis F g) v = ρ g v := by
  rw [IsAssociatedWith.twistedSmul_def,
    DFunLike.congr_fun (hρ.toSemilinearAction.toAlgHom_basis g) v,
    IsAssociatedWith.toSemilinearAction_operator_apply]

@[simp, grind =] theorem IsAssociatedWith.twistedSmul_inc (hρ : ρ.IsAssociatedWith F)
    (a : K) (v : V) : hρ.twistedSmul (TwistedGroupRing.inc F a) v = a • v :=
  hρ.toSemilinearAction.module_inc_smul a v

@[simp, grind =] theorem IsAssociatedWith.twistedSmul_zero_left (hρ : ρ.IsAssociatedWith F)
    (v : V) : hρ.twistedSmul 0 v = 0 := hρ.twistedGroupRingModule.zero_smul v
@[simp, grind =] theorem IsAssociatedWith.twistedSmul_zero_right (hρ : ρ.IsAssociatedWith F)
    (s : TwistedGroupRing F) : hρ.twistedSmul s 0 = 0 := hρ.twistedGroupRingModule.smul_zero s
@[simp, grind =] theorem IsAssociatedWith.twistedSmul_one (hρ : ρ.IsAssociatedWith F)
    (v : V) : hρ.twistedSmul 1 v = v := hρ.twistedGroupRingModule.one_smul v
@[simp, grind =] theorem IsAssociatedWith.twistedSmul_add_left (hρ : ρ.IsAssociatedWith F)
    (s t : TwistedGroupRing F) (v : V) :
    hρ.twistedSmul (s + t) v = hρ.twistedSmul s v + hρ.twistedSmul t v :=
  hρ.twistedGroupRingModule.add_smul s t v
@[simp, grind =] theorem IsAssociatedWith.twistedSmul_add_right (hρ : ρ.IsAssociatedWith F)
    (s : TwistedGroupRing F) (u v : V) :
    hρ.twistedSmul s (u + v) = hρ.twistedSmul s u + hρ.twistedSmul s v :=
  hρ.twistedGroupRingModule.smul_add s u v
@[simp, grind =] theorem IsAssociatedWith.twistedSmul_mul (hρ : ρ.IsAssociatedWith F)
    (s t : TwistedGroupRing F) (v : V) :
    hρ.twistedSmul (s * t) v = hρ.twistedSmul s (hρ.twistedSmul t v) :=
  hρ.twistedGroupRingModule.mul_smul s t v
/-- Left `K`-scalar compatibility `(a • s) • v = a • (s • v)` of `hρ.twistedSmul`. -/
@[simp, grind =] theorem IsAssociatedWith.twistedSmul_smul (hρ : ρ.IsAssociatedWith F)
    (a : K) (s : TwistedGroupRing F) (v : V) :
    hρ.twistedSmul (a • s) v = a • hρ.twistedSmul s v :=
  (hρ.toSemilinearAction.coefficientIsScalarTower).smul_assoc a s v

/-! ### Equivalence compatibility of induced $K(G; H)$-module actions -/

/-- When `hμ : F.EquivWitness F' μ` and `ρ`, `ρ'` are associated with `F`, `F'` via
`∀ g, ρ g = μ g • ρ' g`, pulling back `hρ'.twistedSmul` along `hμ.toTwistedGroupRingEquiv`
coincides pointwise with `hρ.twistedSmul`. -/
theorem IsAssociatedWith.twistedSmul_toTwistedGroupRingEquiv
    {ρ' : SemilinearProjectiveRep G K V} {F' : RingFactorSet K G} {μ : G → Kˣ}
    (hμ : F.EquivWitness F' μ) (hρ : ρ.IsAssociatedWith F) (hρ' : ρ'.IsAssociatedWith F')
    (hρμ : ∀ g : G, ρ g = μ g • ρ' g) (s : TwistedGroupRing F) (v : V) :
    hρ'.twistedSmul (hμ.toTwistedGroupRingEquiv s) v = hρ.twistedSmul s v := by
  induction s using TauCeti.CrossedSystem.Algebra.induction_on with
  | zero => simp
  | add s₁ s₂ hs₁ hs₂ =>
    rw [map_add, hρ'.twistedSmul_add_left, hρ.twistedSmul_add_left, hs₁, hs₂]
  | smul_basis g a =>
    rw [hμ.toTwistedGroupRingEquiv_smul_basis, hρ'.twistedSmul_smul_basis,
      hρ.twistedSmul_smul_basis, hρμ g, SemilinearAut.units_smul_apply, smul_smul]

/-- Pulling back `hρ'.twistedGroupRingModule` along `hμ.toTwistedGroupRingEquiv.toRingHom`
recovers `hρ.twistedGroupRingModule` identically. -/
theorem IsAssociatedWith.compHom_toTwistedGroupRingEquiv
    {ρ' : SemilinearProjectiveRep G K V} {F' : RingFactorSet K G} {μ : G → Kˣ}
    (hμ : F.EquivWitness F' μ) (hρ : ρ.IsAssociatedWith F) (hρ' : ρ'.IsAssociatedWith F')
    (hρμ : ∀ g : G, ρ g = μ g • ρ' g) :
    @Module.compHom (TwistedGroupRing F') (TwistedGroupRing F) V _ _
      hρ'.twistedGroupRingModule _ hμ.toTwistedGroupRingEquiv.toRingHom =
      hρ.twistedGroupRingModule :=
  Module.ext (funext fun s ↦ funext fun v ↦
    hρ.twistedSmul_toTwistedGroupRingEquiv hμ hρ' hρμ s v)

end ModuleFromAssociated

end SemilinearProjectiveRep

/-! ### Converse direction: representation induced by any left $K(G; H)$-module -/

namespace TwistedGroupRing

section RepOfModule
variable {K G : Type*} [DivisionRing K] [Group G]

/-- Restricted left `K`-module structure on any `TwistedGroupRing F`-module `M` obtained by pulling
back scalars along `(TwistedGroupRing.inc F).toRingHom`. -/
@[instance_reducible]
noncomputable def restrictModule (F : RingFactorSet K G) (M : Type*) [AddCommGroup M]
    [Module (TwistedGroupRing F) M] : Module K M :=
  Module.compHom M (inc F).toRingHom

/-- Definitional action `(inc F a) • m` of `a : K` in `restrictModule F M`. -/
theorem restrictModule_smul (F : RingFactorSet K G) {M : Type*} [AddCommGroup M]
    [Module (TwistedGroupRing F) M] (a : K) (m : M) :
    @SMul.smul K M (restrictModule F M).toSMul a m = inc F a • m := by rfl

/-- `ℤ`-algebra homomorphism `TwistedGroupRing F →ₐ[ℤ] Module.End ℤ M` encoding scalar
multiplication on any left `TwistedGroupRing F`-module `M`. -/
noncomputable def algHomOfModule (F : RingFactorSet K G) (M : Type*) [AddCommGroup M]
    [Module (TwistedGroupRing F) M] : TwistedGroupRing F →ₐ[ℤ] Module.End ℤ M where
  toFun s := (AddMonoidHom.mk' (s • ·) (smul_add s)).toIntLinearMap
  map_one' := LinearMap.ext (one_smul _)
  map_mul' s t := LinearMap.ext (mul_smul s t)
  map_zero' := LinearMap.ext (zero_smul _)
  map_add' s t := LinearMap.ext (fun m ↦ add_smul s t m)
  commutes' n := LinearMap.ext fun m ↦ by
    have hinc : algebraMap ℤ (TwistedGroupRing F) n = inc F (n : K) := by
      rw [← (inc F).commutes n]; rfl
    change algebraMap ℤ (TwistedGroupRing F) n • m = n • m
    rw [hinc]
    let _ : Module K M := restrictModule F M
    change (n : K) • m = n • m
    exact Int.cast_smul_eq_zsmul K n m

@[simp, grind =] theorem algHomOfModule_apply (F : RingFactorSet K G) (M : Type*)
    [AddCommGroup M] [Module (TwistedGroupRing F) M] (s : TwistedGroupRing F) (m : M) :
    algHomOfModule F M s m = s • m := by rfl

/-- Canonical `TauCeti.CrossedSystem.SemilinearAction` extracted from any left
`TwistedGroupRing F`-module `M` via `TauCeti.CrossedSystem.SemilinearAction.ofAlgHom`. -/
noncomputable def semilinearActionOfModule (F : RingFactorSet K G) (M : Type*) [AddCommGroup M]
    [Module (TwistedGroupRing F) M] :
    @TauCeti.CrossedSystem.SemilinearAction ℤ K G _ _ _ _ F.toCrossedSystem M _ _
      (restrictModule F M) :=
  let _ : Module K M := restrictModule F M
  TauCeti.CrossedSystem.SemilinearAction.ofAlgHom (algHomOfModule F M)
    (fun _ ↦ LinearMap.ext fun _ ↦ rfl)

/-- Operator evaluation `(semilinearActionOfModule F M).operator g m = basis F g • m`. -/
@[simp] theorem semilinearActionOfModule_operator_apply (F : RingFactorSet K G)
    (M : Type*) [AddCommGroup M] [Module (TwistedGroupRing F) M] (g : G) (m : M) :
    @TauCeti.CrossedSystem.SemilinearAction.operator ℤ K G _ _ _ _ F.toCrossedSystem M _ _
      (restrictModule F M) (semilinearActionOfModule F M) g m = basis F g • m := by
  let _ : Module K M := restrictModule F M
  exact DFunLike.congr_fun
    (TauCeti.CrossedSystem.SemilinearAction.ofAlgHom_operator (algHomOfModule F M) _ g) m

/-- Semilinear automorphism `m ↦ basis F g • m` on `M` (over `restrictModule F M`) induced by
`g : G`. -/
noncomputable def repOfModuleAut (F : RingFactorSet K G) (M : Type*) [AddCommGroup M]
    [Module (TwistedGroupRing F) M] (g : G) : @SemilinearAut K M _ _ (restrictModule F M) :=
  @SemilinearAut.mk' K M _ _ (restrictModule F M)
    { toFun := fun m ↦ basis F g • m
      invFun := fun m ↦ (↑(extToUnits F ⟨1, g⟩)⁻¹ : TwistedGroupRing F) • m
      left_inv := fun m ↦ by
        have hval : (extToUnits F ⟨1, g⟩ : TwistedGroupRing F) = basis F g := by
          rw [coe_extToUnits_apply, Units.val_one, one_smul]
        dsimp only
        rw [← mul_smul, ← hval, Units.inv_mul, one_smul]
      right_inv := fun m ↦ by
        have hval : (extToUnits F ⟨1, g⟩ : TwistedGroupRing F) = basis F g := by
          rw [coe_extToUnits_apply, Units.val_one, one_smul]
        dsimp only
        rw [← mul_smul, ← hval, Units.mul_inv, one_smul]
      map_add' := fun m₁ m₂ ↦ smul_add (basis F g) m₁ m₂ }
    (F.ringAut g) (fun a m ↦ by
      let _ : Module K M := restrictModule F M
      have h := (semilinearActionOfModule F M).operator_smul g a m
      rwa [semilinearActionOfModule_operator_apply, semilinearActionOfModule_operator_apply] at h)

/-- Semilinear projective representation of `G` on `M` (over `restrictModule F M`) extracted from a
left `TwistedGroupRing F`-module `M` via `g ↦ (m ↦ basis F g • m)`. -/
noncomputable def repOfModule (F : RingFactorSet K G) (M : Type*) [AddCommGroup M]
    [Module (TwistedGroupRing F) M] :
    @SemilinearProjectiveRep G K M _ _ _ (restrictModule F M) :=
  @SemilinearProjectiveRep.mk G K M _ _ _ (restrictModule F M) (repOfModuleAut F M)
    (fun g h ↦ ⟨F.cocycle g h, @SemilinearAut.ext K M _ _ (restrictModule F M) _ _ fun m ↦ by
      let _ : Module K M := restrictModule F M
      have hm := (semilinearActionOfModule F M).operator_mul g h m
      rw [semilinearActionOfModule_operator_apply, semilinearActionOfModule_operator_apply,
        semilinearActionOfModule_operator_apply] at hm
      exact hm⟩)

@[simp] theorem repOfModule_apply (F : RingFactorSet K G) (M : Type*) [AddCommGroup M]
    [Module (TwistedGroupRing F) M] (g : G) (m : M) :
    @DFunLike.coe (@SemilinearAut K M _ _ (restrictModule F M)) _ _
      (@EquivLike.toFunLike _ _ _ (@SemilinearAut.instEquivLike K M _ _ (restrictModule F M)))
      (@DFunLike.coe (@SemilinearProjectiveRep G K M _ _ _ (restrictModule F M)) _ _
        (@SemilinearProjectiveRep.instFunLike G K M _ _ _ (restrictModule F M))
        (repOfModule F M) g) m = basis F g • m := by rfl

/-- The representation `repOfModule F M` extracted from any `TwistedGroupRing F`-module `M` is
associated with `F`. -/
theorem repOfModule_isAssociatedWith (F : RingFactorSet K G) (M : Type*) [AddCommGroup M]
    [Module (TwistedGroupRing F) M] :
    @SemilinearProjectiveRep.IsAssociatedWith G K M _ _ _ (restrictModule F M)
      (repOfModule F M) F := by
  rw [@SemilinearProjectiveRep.isAssociatedWith_iff G K M _ _ _ (restrictModule F M)]
  exact ⟨fun g a m ↦ by
      let _ : Module K M := restrictModule F M
      have h := (semilinearActionOfModule F M).operator_smul g a m
      rwa [semilinearActionOfModule_operator_apply, semilinearActionOfModule_operator_apply] at h,
    fun g h ↦ @SemilinearAut.ext K M _ _ (restrictModule F M) _ _ fun m ↦ by
      let _ : Module K M := restrictModule F M
      have hm := (semilinearActionOfModule F M).operator_mul g h m
      rw [semilinearActionOfModule_operator_apply, semilinearActionOfModule_operator_apply,
        semilinearActionOfModule_operator_apply] at hm
      exact hm⟩

/-- `repOfModule F M` is normalized (`repOfModule F M 1 = 1`). -/
theorem repOfModule_isNormalized (F : RingFactorSet K G) (M : Type*) [AddCommGroup M]
    [Module (TwistedGroupRing F) M] :
    @SemilinearProjectiveRep.IsNormalized G K M _ _ _ (restrictModule F M) (repOfModule F M) :=
  @SemilinearProjectiveRep.IsAssociatedWith.isNormalized G K M _ _ _ (restrictModule F M)
    (repOfModule F M) F (repOfModule_isAssociatedWith F M)

/-- On any nontrivial `TwistedGroupRing F`-module `M`, the factor system extracted from
`repOfModule F M` equals `F`. -/
@[simp] theorem repOfModule_toRingFactorSet (F : RingFactorSet K G) (M : Type*)
    [AddCommGroup M] [Module (TwistedGroupRing F) M] [Nontrivial M] :
    @SemilinearProjectiveRep.toRingFactorSet G K M _ _ _ (restrictModule F M) _
      (repOfModule F M) (repOfModule_isNormalized F M) = F :=
  @SemilinearProjectiveRep.IsAssociatedWith.toRingFactorSet_eq G K M _ _ _ (restrictModule F M) _
    (repOfModule F M) F (repOfModule_isAssociatedWith F M)

/-- On any nontrivial `TwistedGroupRing F`-module `M`, the normalized factor system extracted from
`repOfModule F M` equals `F`. -/
@[simp] theorem repOfModule_normalizedRingFactorSet (F : RingFactorSet K G) (M : Type*)
    [AddCommGroup M] [Module (TwistedGroupRing F) M] [Nontrivial M] :
    @SemilinearProjectiveRep.normalizedRingFactorSet G K M _ _ _ (restrictModule F M) _
      (repOfModule F M) = F :=
  @SemilinearProjectiveRep.IsAssociatedWith.normalizedRingFactorSet_eq G K M _ _ _
    (restrictModule F M) _ (repOfModule F M) F (repOfModule_isAssociatedWith F M)

/-- Restricting `hρ.twistedGroupRingModule` along `inc F` recovers the original `Module K V`. -/
theorem restrictModule_twistedGroupRingModule {V : Type*} [AddCommGroup V]
    [Module K V] {ρ : SemilinearProjectiveRep G K V} {F : RingFactorSet K G}
    (hρ : ρ.IsAssociatedWith F) :
    @restrictModule K G _ _ F V _ hρ.twistedGroupRingModule = (inferInstance : Module K V) :=
  Module.ext (funext fun a ↦ funext fun v ↦ hρ.twistedSmul_inc a v)

/-- Rebuilding the `TwistedGroupRing F`-module from `repOfModule F M` recovers the original
`Module (TwistedGroupRing F) M` structure via `TauCeti.CrossedSystem.Algebra.algHom_ext`. -/
@[simp] theorem twistedGroupRingModule_repOfModule (F : RingFactorSet K G) (M : Type*)
    [AddCommGroup M] [Module (TwistedGroupRing F) M] :
    @SemilinearProjectiveRep.IsAssociatedWith.twistedGroupRingModule G K M _ _ _
      (restrictModule F M) (repOfModule F M) F (repOfModule_isAssociatedWith F M) =
      (inferInstance : Module (TwistedGroupRing F) M) := by
  let _ : Module K M := restrictModule F M
  let hρ := repOfModule_isAssociatedWith F M
  have hsa : hρ.toSemilinearAction = semilinearActionOfModule F M := by
    ext g m
    exact (semilinearActionOfModule_operator_apply F M g m).symm
  have halg : (semilinearActionOfModule F M).toAlgHom = algHomOfModule F M :=
    TauCeti.CrossedSystem.Algebra.algHom_ext
      (fun d ↦ by
        rw [TauCeti.CrossedSystem.SemilinearAction.toAlgHom_inc]
        ext m; rfl)
      (fun g ↦ by
        rw [TauCeti.CrossedSystem.SemilinearAction.toAlgHom_basis]
        ext m; exact semilinearActionOfModule_operator_apply F M g m)
  refine Module.ext (funext fun s ↦ funext fun m ↦ ?_)
  rw [← hρ.twistedSmul_eq_smul, SemilinearProjectiveRep.IsAssociatedWith.twistedSmul_def,
    hsa, halg]
  rfl

end RepOfModule

end TwistedGroupRing

end Papers.arxiv_2201_08764
