module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Beard, A. Stefan, R. Viator, A. Welters,
   "Effective operators and their variational principles for discrete electrical network
   problems", arXiv:2210.05761, https://arxiv.org/abs/2210.05761, DOI:
   https://doi.org/10.1063/5.0130429. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_05761.PeriodicLattice

/-!
# Periodic Lattice Gradient, Divergence, Edge Cell Average, and Hodge Decomposition

Formalization of the full and periodic discrete gradient and divergence operators, adjointness,
edge cell average projection, and orthogonal triple Hodge decomposition for periodic Cartesian
lattice networks in Section VI.D of Beard, Stefan, Viator Jr., and Welters (2023),
*Effective operators and their variational principles for discrete electrical network problems*
(`arXiv:2210.05761`), under standard Lean axioms.

## Main declarations

* `latticeGrad`, `latticeDiv`, `latticeGrad_mem_periodicEdgeSubmodule`,
  `latticeDiv_mem_periodicNodeSubmodule`, `perGrad`, `perDiv`, `adjoint_perGrad`,
  `adjoint_perDiv`: full and periodic lattice gradient and divergence and adjoint relations
  $D_\#^* = -(D^\bullet)_\#$ and $(-(D^\bullet)_\#)^* = D_\#$.
* `PeriodicEdgeSpace.constOne`, `perEdgeAvg`, `isSelfAdjoint_perEdgeAvg`,
  `perEdgeAvg_comp_perEdgeAvg`: constant-one periodic edge function and self-adjoint idempotent
  edge cell average operator $\langle \cdot \rangle_{\mathcal{F}_\#(E, \mathbb{K})}$.
* `latU`, `latE`, `latJ`, `starProjection_latU`, `isOrtho_latU_latE`, `isOrtho_latU_latJ`,
  `isOrtho_latE_latJ`, `latU_sup_latE_sup_latJ_eq_top`, `latU_sup_latJ_eq_ker_perDiv`,
  `latU_eq_range_perEdgeAvg`, `latU_eq_span_constOne`, `latE_eq_range_perGrad`,
  `lattice_hodge_decomposition`: lattice Hodge subspaces $\mathcal{U}, \mathcal{E}, \mathcal{J}$
  and orthogonal triple decomposition.
* `twoByTwoPeriod`, `latU_twoByTwo_ne_bot`, `latE_twoByTwo_ne_bot`, `latJ_twoByTwo_ne_bot`:
  non-degeneracy benchmark witness on $\mathbb{Z}^2$ with $\tau = (2, 2)$.

## Source correspondence

* `aipsamp.tex` (`arXiv:2210.05761`), Section VI.D
  (`\label{SectCondInf}`, lines 2626--2736):
  * `\label{DefAnalGradDivLattice}`,
    `\label{LemDBulletWellDefLinearOp}`: `latticeGrad`, `latticeDiv`,
    `latticeGrad_mem_periodicEdgeSubmodule`, `latticeDiv_mem_periodicNodeSubmodule`,
    `perGradLinearMap`, `perDivLinearMap`, `perGrad`, `perDiv`.
  * `\label{ThmLatAdj}`: `adjoint_perGrad`, `adjoint_perDiv`.
  * `\label{DefAvgEdgeUnitCell}`:
    `PeriodicEdgeSpace.constOne`, `perEdgeAvg`.
  * `\label{ThmLatDecomp}`: `latU`, `latE`, `latJ`,
    `lattice_hodge_decomposition`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_05761

open scoped BigOperators InnerProductSpace

/-! ### 3. Lattice Gradient, Divergence, Adjointness, Edge Cell Average, and Hodge Decomposition -/

/-- Discrete gradient $D : \mathcal{F}(\mathbb{Z}^d, \mathbb{K}) \to \mathcal{F}(E, \mathbb{K})$ on
the full infinite Cartesian lattice, defined by $(D f)(e) = f(e_+) - f(e_-)$. -/
def latticeGrad (𝕜 : Type*) [Ring 𝕜] (d : ℕ) : ((Fin d → ℤ) → 𝕜) →ₗ[𝕜] (LatticeEdge d → 𝕜) where
  toFun f e := f e.head - f e.tail
  map_add' f₁ f₂ := funext fun e ↦ add_sub_add_comm (f₁ e.head) (f₂ e.head) (f₁ e.tail) (f₂ e.tail)
  map_smul' c f := funext fun e ↦ (mul_sub c (f e.head) (f e.tail)).symm

/-- Discrete divergence on the full infinite Cartesian lattice, mapping each edge function to
outgoing edge sum minus incoming edge sum at each node. -/
def latticeDiv (𝕜 : Type*) [Ring 𝕜] (d : ℕ) : (LatticeEdge d → 𝕜) →ₗ[𝕜] ((Fin d → ℤ) → 𝕜) where
  toFun g p := ∑ i : Fin d, g (p, i) - ∑ i : Fin d, g (p - (Pi.single i 1 : Fin d → ℤ), i)
  map_add' g₁ g₂ := funext fun p ↦ by
    simp only [Pi.add_apply, Finset.sum_add_distrib, add_sub_add_comm]
  map_smul' c g := funext fun p ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, ← Finset.smul_sum, smul_sub]

section FullLatticeOperatorsAPI
variable {𝕜 : Type*} [Ring 𝕜] {d : ℕ}

theorem latticeGrad_def (f : (Fin d → ℤ) → 𝕜) :
    latticeGrad 𝕜 d f = fun e ↦ f e.head - f e.tail := rfl
@[simp, grind =] theorem latticeGrad_apply (f : (Fin d → ℤ) → 𝕜) (e : LatticeEdge d) :
    latticeGrad 𝕜 d f e = f e.head - f e.tail := rfl
theorem latticeDiv_def (g : LatticeEdge d → 𝕜) :
    latticeDiv 𝕜 d g =
      fun p ↦ ∑ i : Fin d, g (p, i) - ∑ i : Fin d, g (p - (Pi.single i 1 : Fin d → ℤ), i) := rfl
@[simp, grind =] theorem latticeDiv_apply (g : LatticeEdge d → 𝕜) (p : Fin d → ℤ) :
    latticeDiv 𝕜 d g p =
      ∑ i : Fin d, g (p, i) - ∑ i : Fin d, g (p - (Pi.single i 1 : Fin d → ℤ), i) := rfl

/-- `latticeDiv` equals outgoing edge sum minus incoming edge sum at $p$. -/
theorem latticeDiv_apply_eq_sum_outEdges_sub_inEdges (g : LatticeEdge d → 𝕜) (p : Fin d → ℤ) :
    latticeDiv 𝕜 d g p =
      ∑ e ∈ LatticeEdge.outEdges p, g e - ∑ e ∈ LatticeEdge.inEdges p, g e := by
  rw [LatticeEdge.outEdges_def, LatticeEdge.inEdges_def, Finset.sum_map, Finset.sum_map]; rfl

/-- `latticeGrad` maps `periodicNodeSubmodule 𝕜 τ` into `periodicEdgeSubmodule 𝕜 τ`. -/
theorem latticeGrad_mem_periodicEdgeSubmodule {τ : Fin d → ℕ+} {f : (Fin d → ℤ) → 𝕜}
    (hf : f ∈ periodicNodeSubmodule 𝕜 τ) :
    latticeGrad 𝕜 d f ∈ periodicEdgeSubmodule 𝕜 τ := by
  rw [mem_periodicNodeSubmodule_iff_add] at hf
  exact fun e R hR ↦ by simp [hf e.head R hR, hf e.tail R hR]

/-- `latticeDiv` maps `periodicEdgeSubmodule 𝕜 τ` into `periodicNodeSubmodule 𝕜 τ`. -/
theorem latticeDiv_mem_periodicNodeSubmodule {τ : Fin d → ℕ+} {g : LatticeEdge d → 𝕜}
    (hg : g ∈ periodicEdgeSubmodule 𝕜 τ) :
    latticeDiv 𝕜 d g ∈ periodicNodeSubmodule 𝕜 τ := by
  intro p R hR; simp only [latticeDiv_apply]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : ((R +ᵥ p, i) : LatticeEdge d) = R +ᵥ ((p, i) : LatticeEdge d) :=
      Prod.ext (add_comm R p) rfl
    rw [heq, hg (p, i) R hR]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : (((R +ᵥ p) - (Pi.single i 1 : Fin d → ℤ), i) : LatticeEdge d) =
        R +ᵥ ((p - (Pi.single i 1 : Fin d → ℤ), i) : LatticeEdge d) :=
      Prod.ext (by ext j; change (R j + p j) - _ = (p j - _) + R j; omega) rfl
    rw [heq, hg (p - (Pi.single i 1 : Fin d → ℤ), i) R hR]

end FullLatticeOperatorsAPI

/-- Underlying linear operator of the periodic discrete gradient $D_\#$. -/
def perGradLinearMap (𝕜 : Type*) [Ring 𝕜] {d : ℕ} (τ : Fin d → ℕ+) :
    PeriodicNodeSpace 𝕜 τ →ₗ[𝕜] PeriodicEdgeSpace 𝕜 τ where
  toFun f := ⟨latticeGrad 𝕜 d ⇑f, latticeGrad_mem_periodicEdgeSubmodule f.periodic'⟩
  map_add' f₁ f₂ := PeriodicEdgeSpace.ext fun e ↦ congrFun (map_add (latticeGrad 𝕜 d) ⇑f₁ ⇑f₂) e
  map_smul' c f := PeriodicEdgeSpace.ext fun e ↦ congrFun (map_smul (latticeGrad 𝕜 d) c ⇑f) e
/-- Underlying linear operator of the periodic discrete divergence $(D^\bullet)_\#$. -/
def perDivLinearMap (𝕜 : Type*) [Ring 𝕜] {d : ℕ} (τ : Fin d → ℕ+) :
    PeriodicEdgeSpace 𝕜 τ →ₗ[𝕜] PeriodicNodeSpace 𝕜 τ where
  toFun g := ⟨latticeDiv 𝕜 d ⇑g, latticeDiv_mem_periodicNodeSubmodule g.periodic'⟩
  map_add' g₁ g₂ := PeriodicNodeSpace.ext fun p ↦ congrFun (map_add (latticeDiv 𝕜 d) ⇑g₁ ⇑g₂) p
  map_smul' c g := PeriodicNodeSpace.ext fun p ↦ congrFun (map_smul (latticeDiv 𝕜 d) c ⇑g) p
/-- Periodic discrete gradient $D_\#$ as a bounded linear operator. -/
noncomputable def perGrad (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (τ : Fin d → ℕ+) :
    PeriodicNodeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ :=
  (perGradLinearMap 𝕜 τ).toContinuousLinearMap
/-- Periodic discrete divergence $(D^\bullet)_\#$ as a bounded linear operator. -/
noncomputable def perDiv (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (τ : Fin d → ℕ+) :
    PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicNodeSpace 𝕜 τ :=
  (perDivLinearMap 𝕜 τ).toContinuousLinearMap
section PeriodicOperatorsImplicit
variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {τ : Fin d → ℕ+}

@[simp, grind =] theorem perGrad_apply (f : PeriodicNodeSpace 𝕜 τ) (e : LatticeEdge d) :
    perGrad 𝕜 τ f e = f e.head - f e.tail := rfl
theorem coe_perGrad (f : PeriodicNodeSpace 𝕜 τ) : ⇑(perGrad 𝕜 τ f) = latticeGrad 𝕜 d ⇑f := rfl
@[simp, grind =] theorem perDiv_apply (g : PeriodicEdgeSpace 𝕜 τ) (p : Fin d → ℤ) :
    perDiv 𝕜 τ g p =
      ∑ i : Fin d, g (p, i) - ∑ i : Fin d, g (p - (Pi.single i 1 : Fin d → ℤ), i) := rfl
theorem coe_perDiv (g : PeriodicEdgeSpace 𝕜 τ) : ⇑(perDiv 𝕜 τ g) = latticeDiv 𝕜 d ⇑g := rfl
theorem perDiv_apply_eq_sum_outEdges_sub_inEdges (g : PeriodicEdgeSpace 𝕜 τ) (p : Fin d → ℤ) :
    perDiv 𝕜 τ g p =
      ∑ e ∈ LatticeEdge.outEdges p, g e - ∑ e ∈ LatticeEdge.inEdges p, g e :=
  latticeDiv_apply_eq_sum_outEdges_sub_inEdges (⇑g) p

/-- Fundamental summation-by-parts identity on the periodic unit cell:
$\langle D_\# u, g \rangle = \langle u, -(D^\bullet)_\# g \rangle$. -/
theorem inner_perGrad_left (u : PeriodicNodeSpace 𝕜 τ) (g : PeriodicEdgeSpace 𝕜 τ) :
    ⟪perGrad 𝕜 τ u, g⟫_𝕜 = ⟪u, -(perDiv 𝕜 τ g)⟫_𝕜 := by
  rw [PeriodicEdgeSpace.inner_def, PeriodicNodeSpace.inner_def, edgeUnitCell_def,
    Finset.sum_product, Finset.sum_comm]
  have hshift : ∀ i : Fin d,
      ∑ p ∈ nodeUnitCell τ, starRingEnd 𝕜 (u (p + (Pi.single i 1 : Fin d → ℤ))) * g (p, i) =
        ∑ q ∈ nodeUnitCell τ, starRingEnd 𝕜 (u q) * g (q - (Pi.single i 1 : Fin d → ℤ), i) := by
    intro i; let eᵢ : Fin d → ℤ := Pi.single i 1
    refine Finset.sum_nbij (fun p ↦ nodeMod τ (p + eᵢ))
      (fun _ _ ↦ nodeMod_mem_nodeUnitCell τ _) ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ hmod
      have hp_diff : p₁ - p₂ ∈ periodLattice τ := by
        simpa [add_sub_add_right_eq_sub] using nodeMod_eq_iff.mp hmod
      have hmod_p := nodeMod_eq_iff.mpr hp_diff
      rwa [nodeMod_eq_self hp₁, nodeMod_eq_self hp₂] at hmod_p
    · intro q hq
      refine ⟨nodeMod τ (q - eᵢ), Finset.mem_coe.mpr (nodeMod_mem_nodeUnitCell τ _), ?_⟩
      dsimp only
      have hmem : (nodeMod τ (q - eᵢ) + eᵢ) - q ∈ periodLattice τ := by
        have hneg := neg_mem (sub_nodeMod_mem_periodLattice τ (q - eᵢ))
        convert hneg using 1; abel
      rw [nodeMod_eq_iff.mpr hmem, nodeMod_eq_self hq]
    · intro p _; set q := nodeMod τ (p + eᵢ)
      have hR : p - (q - eᵢ) ∈ periodLattice τ := by
        convert sub_nodeMod_mem_periodLattice τ (p + eᵢ) using 1; abel
      have hvadd : (p - (q - eᵢ)) +ᵥ ((q - eᵢ, i) : LatticeEdge d) = (p, i) :=
        Prod.ext (by change (q - eᵢ) + (p - (q - eᵢ)) = p; abel) rfl
      rw [(u.apply_nodeMod (p + eᵢ)).symm, ← hvadd, g.periodic _ hR]
  have hstep :
      ∑ x : Fin d, ∑ p ∈ nodeUnitCell τ, starRingEnd 𝕜 (perGrad 𝕜 τ u (p, x)) * g (p, x) =
        ∑ x : Fin d,
          (∑ q ∈ nodeUnitCell τ, starRingEnd 𝕜 (u q) * g (q - (Pi.single x 1 : Fin d → ℤ), x) -
            ∑ q ∈ nodeUnitCell τ, starRingEnd 𝕜 (u q) * g (q, x)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [perGrad_apply, LatticeEdge.head_mk, LatticeEdge.tail_mk, map_sub, sub_mul,
        Finset.sum_sub_distrib, hshift i]
  rw [hstep, Finset.sum_sub_distrib, Finset.sum_comm,
    Finset.sum_comm (s := Finset.univ) (t := nodeUnitCell τ), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [← Finset.mul_sum, ← mul_sub, PeriodicNodeSpace.neg_apply, perDiv_apply, neg_sub]

end PeriodicOperatorsImplicit

section AdjointTheorems
variable (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (τ : Fin d → ℕ+)

/-- Hilbert space adjoint relation $(D_\#)^* = -(D^\bullet)_\#$. -/
@[simp] theorem adjoint_perGrad : ContinuousLinearMap.adjoint (perGrad 𝕜 τ) = -perDiv 𝕜 τ := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro g u
  rw [show (-perDiv 𝕜 τ) g = -(perDiv 𝕜 τ g) from rfl, ← inner_conj_symm, ← inner_perGrad_left,
    inner_conj_symm]

/-- Hilbert space adjoint relation $((D^\bullet)_\#)^* = -D_\#$. -/
@[simp] theorem adjoint_perDiv : ContinuousLinearMap.adjoint (perDiv 𝕜 τ) = -perGrad 𝕜 τ := by
  have h := congrArg ContinuousLinearMap.adjoint (adjoint_perGrad 𝕜 τ)
  rw [ContinuousLinearMap.adjoint_adjoint, map_neg] at h
  exact neg_eq_iff_eq_neg.mp h.symm

end AdjointTheorems

/-! ### 4. Constant Edge Function, Edge Cell Average, and Lattice Hodge Decomposition -/

/-- The constant-one periodic edge function $1_E \in \mathcal{F}_\#(E, \mathbb{K})$. -/
def PeriodicEdgeSpace.constOne (𝕜 : Type*) [One 𝕜] {d : ℕ} (τ : Fin d → ℕ+) :
    PeriodicEdgeSpace 𝕜 τ := ⟨fun _ ↦ 1, fun _ _ _ ↦ rfl⟩
theorem PeriodicEdgeSpace.constOne_def (𝕜 : Type*) [One 𝕜] {d : ℕ} (τ : Fin d → ℕ+) :
    ⇑(PeriodicEdgeSpace.constOne 𝕜 τ) = fun _ ↦ (1 : 𝕜) := rfl
@[simp, grind =] theorem PeriodicEdgeSpace.constOne_apply {𝕜 : Type*} [One 𝕜] {d : ℕ}
    {τ : Fin d → ℕ+} (e : LatticeEdge d) : PeriodicEdgeSpace.constOne 𝕜 τ e = 1 := rfl
@[simp] theorem PeriodicEdgeSpace.constOne_ne_zero {𝕜 : Type*} [Zero 𝕜] [One 𝕜] [NeZero (1 : 𝕜)]
    {d : ℕ} [NeZero d] {τ : Fin d → ℕ+} : PeriodicEdgeSpace.constOne 𝕜 τ ≠ 0 := by
  intro h; obtain ⟨e, _⟩ := edgeUnitCell_nonempty τ
  exact one_ne_zero (by simpa using DFunLike.congr_fun h e : (1 : 𝕜) = 0)

section ConstOneHilbert
variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {τ : Fin d → ℕ+}

@[simp] theorem PeriodicEdgeSpace.inner_constOne_left (f : PeriodicEdgeSpace 𝕜 τ) :
    ⟪PeriodicEdgeSpace.constOne 𝕜 τ, f⟫_𝕜 = ∑ e ∈ edgeUnitCell τ, f e := by
  simp [PeriodicEdgeSpace.inner_def]
@[simp] theorem PeriodicEdgeSpace.inner_constOne_right (f : PeriodicEdgeSpace 𝕜 τ) :
    ⟪f, PeriodicEdgeSpace.constOne 𝕜 τ⟫_𝕜 = ∑ e ∈ edgeUnitCell τ, starRingEnd 𝕜 (f e) := by
  simp [PeriodicEdgeSpace.inner_def]
theorem PeriodicEdgeSpace.inner_constOne_self :
    ⟪PeriodicEdgeSpace.constOne 𝕜 τ, PeriodicEdgeSpace.constOne 𝕜 τ⟫_𝕜 =
      ((edgeUnitCell τ).card : 𝕜) := by
  rw [PeriodicEdgeSpace.inner_constOne_left]
  simp_rw [PeriodicEdgeSpace.constOne_apply]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
/-- Every constant periodic edge function is divergence-free. -/
@[simp] theorem perDiv_constOne : perDiv 𝕜 τ (PeriodicEdgeSpace.constOne 𝕜 τ) = 0 := by
  ext p; simp

end ConstOneHilbert

/-- Underlying linear map of the edge cell average operator $\Gamma_0$, guarded by `[NeZero d]` so
$|E_P^-| > 0$. -/
def perEdgeAvgLinearMap (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} [NeZero d] (τ : Fin d → ℕ+) :
    PeriodicEdgeSpace 𝕜 τ →ₗ[𝕜] PeriodicEdgeSpace 𝕜 τ where
  toFun f :=
    (((Units.mk0 ((edgeUnitCell τ).card : 𝕜)
        (Nat.cast_ne_zero.mpr (card_edgeUnitCell_pos τ).ne'))⁻¹ : 𝕜) *
      ∑ e ∈ edgeUnitCell τ, f e) • PeriodicEdgeSpace.constOne 𝕜 τ
  map_add' f g := by
    simp only [PeriodicEdgeSpace.add_apply, Finset.sum_add_distrib, mul_add, add_smul]
  map_smul' c f := by
    simp only [PeriodicEdgeSpace.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply,
      Units.val_mk0]
    rw [← mul_assoc, mul_comm (((edgeUnitCell τ).card : 𝕜)⁻¹) c, mul_assoc, mul_smul]

/-- The edge cell average operator $\Gamma_0 \in \mathcal{L}(\mathcal{F}_\#(E, \mathbb{K}))$,
sending $f$ to $(|E_P^-|^{-1} \sum_{e \in E_P^-} f(e))\,1_E$. -/
noncomputable def perEdgeAvg (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} [NeZero d] (τ : Fin d → ℕ+) :
    PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ :=
  (perEdgeAvgLinearMap 𝕜 τ).toContinuousLinearMap

/-- The uniform (constant) periodic edge subspace
$\mathcal{U} = \{U : U = \langle U \rangle_{\mathcal{F}_\#(E, \mathbb{K})}\}$. -/
noncomputable def latU (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} [NeZero d] (τ : Fin d → ℕ+) :
    Submodule 𝕜 (PeriodicEdgeSpace 𝕜 τ) where
  carrier := {U | U = perEdgeAvg 𝕜 τ U}
  zero_mem' := (map_zero (perEdgeAvg 𝕜 τ)).symm
  add_mem' {U₁ U₂} h₁ h₂ := by
    change U₁ + U₂ = perEdgeAvg 𝕜 τ (U₁ + U₂); rw [map_add, ← h₁, ← h₂]
  smul_mem' c {U} h := by
    change c • U = perEdgeAvg 𝕜 τ (c • U); rw [ContinuousLinearMap.map_smul, ← h]

/-- The mean-zero periodic gradient subspace
$\mathcal{E} = \{D_\# u : u \in \mathcal{F}_\#(\mathbb{Z}^d, \mathbb{K}),
\langle D_\# u \rangle_{\mathcal{F}_\#(E, \mathbb{K})} = 0\}$. -/
noncomputable def latE (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} [NeZero d] (τ : Fin d → ℕ+) :
    Submodule 𝕜 (PeriodicEdgeSpace 𝕜 τ) where
  carrier := {V | ∃ u : PeriodicNodeSpace 𝕜 τ,
    perEdgeAvg 𝕜 τ (perGrad 𝕜 τ u) = 0 ∧ perGrad 𝕜 τ u = V}
  zero_mem' := ⟨0, by rw [map_zero, map_zero], map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩
    exact ⟨u₁ + u₂, by rw [map_add, map_add, hu₁, hu₂, add_zero], map_add (perGrad 𝕜 τ) u₁ u₂⟩
  smul_mem' := by
    rintro c _ ⟨u, hu, rfl⟩
    refine ⟨c • u, ?_, ContinuousLinearMap.map_smul (perGrad 𝕜 τ) c u⟩
    rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, hu, smul_zero]

/-- The mean-zero divergence-free periodic edge subspace
$\mathcal{J} = \{J \in \mathcal{F}_\#(E, \mathbb{K}) :
(D^\bullet)_\# J = 0 \land \langle J \rangle_{\mathcal{F}_\#(E, \mathbb{K})} = 0\}$. -/
noncomputable def latJ (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} [NeZero d] (τ : Fin d → ℕ+) :
    Submodule 𝕜 (PeriodicEdgeSpace 𝕜 τ) where
  carrier := {J | perDiv 𝕜 τ J = 0 ∧ perEdgeAvg 𝕜 τ J = 0}
  zero_mem' := ⟨map_zero _, map_zero _⟩
  add_mem' {J₁ J₂} h₁ h₂ :=
    ⟨by rw [map_add, h₁.1, h₂.1, add_zero], by rw [map_add, h₁.2, h₂.2, add_zero]⟩
  smul_mem' c {J} h :=
    ⟨by rw [ContinuousLinearMap.map_smul, h.1, smul_zero],
      by rw [ContinuousLinearMap.map_smul, h.2, smul_zero]⟩

section EdgeCellAverageImplicit
variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} [NeZero d] {τ : Fin d → ℕ+}

theorem perEdgeAvg_def (f : PeriodicEdgeSpace 𝕜 τ) :
    perEdgeAvg 𝕜 τ f =
      (((edgeUnitCell τ).card : 𝕜)⁻¹ * ∑ e ∈ edgeUnitCell τ, f e) •
        PeriodicEdgeSpace.constOne 𝕜 τ := rfl
@[simp, grind =] theorem perEdgeAvg_apply (f : PeriodicEdgeSpace 𝕜 τ) (e : LatticeEdge d) :
    perEdgeAvg 𝕜 τ f e = ((edgeUnitCell τ).card : 𝕜)⁻¹ * ∑ e' ∈ edgeUnitCell τ, f e' := by
  simp [perEdgeAvg_def]
@[simp] theorem perEdgeAvg_constOne :
    perEdgeAvg 𝕜 τ (PeriodicEdgeSpace.constOne 𝕜 τ) = PeriodicEdgeSpace.constOne 𝕜 τ := by
  have hcard : ((edgeUnitCell τ).card : 𝕜) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_edgeUnitCell_pos τ).ne'
  rw [perEdgeAvg_def]
  simp only [PeriodicEdgeSpace.constOne_apply, Finset.sum_const, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ hcard, one_smul]
theorem inner_perEdgeAvg_left (f g : PeriodicEdgeSpace 𝕜 τ) :
    ⟪perEdgeAvg 𝕜 τ f, g⟫_𝕜 = ⟪f, perEdgeAvg 𝕜 τ g⟫_𝕜 := by
  rw [perEdgeAvg_def, perEdgeAvg_def, inner_smul_left, inner_smul_right,
    PeriodicEdgeSpace.inner_constOne_left, PeriodicEdgeSpace.inner_constOne_right,
    map_mul, map_inv₀, RCLike.conj_natCast, map_sum]; ring

@[simp, grind =] theorem mem_latU {U : PeriodicEdgeSpace 𝕜 τ} :
    U ∈ latU 𝕜 τ ↔ U = perEdgeAvg 𝕜 τ U := Iff.rfl
@[simp, grind =] theorem mem_latE {V : PeriodicEdgeSpace 𝕜 τ} :
    V ∈ latE 𝕜 τ ↔
      ∃ u : PeriodicNodeSpace 𝕜 τ, perEdgeAvg 𝕜 τ (perGrad 𝕜 τ u) = 0 ∧ perGrad 𝕜 τ u = V :=
  Iff.rfl
@[simp, grind =] theorem mem_latJ {J : PeriodicEdgeSpace 𝕜 τ} :
    J ∈ latJ 𝕜 τ ↔ perDiv 𝕜 τ J = 0 ∧ perEdgeAvg 𝕜 τ J = 0 := Iff.rfl

theorem perEdgeAvg_eq_self_of_mem_latU {U : PeriodicEdgeSpace 𝕜 τ} (hU : U ∈ latU 𝕜 τ) :
    perEdgeAvg 𝕜 τ U = U := hU.symm
theorem constOne_mem_latU : PeriodicEdgeSpace.constOne 𝕜 τ ∈ latU 𝕜 τ := perEdgeAvg_constOne.symm
theorem perEdgeAvg_eq_zero_of_mem_latE {V : PeriodicEdgeSpace 𝕜 τ} (hV : V ∈ latE 𝕜 τ) :
    perEdgeAvg 𝕜 τ V = 0 := by rcases hV with ⟨u, hu, rfl⟩; exact hu
theorem perEdgeAvg_eq_zero_of_mem_latJ {J : PeriodicEdgeSpace 𝕜 τ} (hJ : J ∈ latJ 𝕜 τ) :
    perEdgeAvg 𝕜 τ J = 0 := hJ.2
theorem perDiv_eq_zero_of_mem_latJ {J : PeriodicEdgeSpace 𝕜 τ} (hJ : J ∈ latJ 𝕜 τ) :
    perDiv 𝕜 τ J = 0 := hJ.1

end EdgeCellAverageImplicit

section HodgeTheoremsExplicit
variable (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} [NeZero d] (τ : Fin d → ℕ+)

/-- The edge cell average operator $\Gamma_0$ equals its Hilbert space adjoint. -/
@[simp] theorem adjoint_perEdgeAvg :
    ContinuousLinearMap.adjoint (perEdgeAvg 𝕜 τ) = perEdgeAvg 𝕜 τ := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; exact inner_perEdgeAvg_left
/-- The edge cell average operator $\Gamma_0$ is self-adjoint. -/
theorem isSelfAdjoint_perEdgeAvg : IsSelfAdjoint (perEdgeAvg 𝕜 τ) :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mpr (adjoint_perEdgeAvg 𝕜 τ)
/-- The edge cell average operator $\Gamma_0$ is idempotent. -/
@[simp] theorem perEdgeAvg_comp_perEdgeAvg :
    perEdgeAvg 𝕜 τ ∘L perEdgeAvg 𝕜 τ = perEdgeAvg 𝕜 τ := by
  ext f e
  rw [ContinuousLinearMap.comp_apply, perEdgeAvg_def f, ContinuousLinearMap.map_smul,
    perEdgeAvg_constOne]
/-- Constant cell averages have zero divergence: $(D^\bullet)_\# \Gamma_0 = 0$. -/
@[simp] theorem perDiv_comp_perEdgeAvg : perDiv 𝕜 τ ∘L perEdgeAvg 𝕜 τ = 0 := by
  ext f p
  rw [ContinuousLinearMap.comp_apply, perEdgeAvg_def f, ContinuousLinearMap.map_smul,
    perDiv_constOne, smul_zero]; rfl
/-- Every periodic discrete gradient has zero cell average: $\Gamma_0 D_\# = 0$. -/
@[simp] theorem perEdgeAvg_comp_perGrad : perEdgeAvg 𝕜 τ ∘L perGrad 𝕜 τ = 0 := by
  have h := congrArg ContinuousLinearMap.adjoint (perDiv_comp_perEdgeAvg 𝕜 τ)
  rw [ContinuousLinearMap.adjoint_comp, adjoint_perEdgeAvg, adjoint_perDiv, map_zero,
    ContinuousLinearMap.comp_neg, neg_eq_zero] at h
  exact h

end HodgeTheoremsExplicit

section HodgeCorollariesImplicit
variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} [NeZero d] {τ : Fin d → ℕ+}

@[simp] theorem perEdgeAvg_idem (f : PeriodicEdgeSpace 𝕜 τ) :
    perEdgeAvg 𝕜 τ (perEdgeAvg 𝕜 τ f) = perEdgeAvg 𝕜 τ f :=
  DFunLike.congr_fun (perEdgeAvg_comp_perEdgeAvg 𝕜 τ) f
theorem perEdgeAvg_mem_latU (f : PeriodicEdgeSpace 𝕜 τ) : perEdgeAvg 𝕜 τ f ∈ latU 𝕜 τ :=
  (perEdgeAvg_idem f).symm
@[simp] theorem perDiv_perEdgeAvg (f : PeriodicEdgeSpace 𝕜 τ) : perDiv 𝕜 τ (perEdgeAvg 𝕜 τ f) = 0 :=
  DFunLike.congr_fun (perDiv_comp_perEdgeAvg 𝕜 τ) f
@[simp] theorem perEdgeAvg_perGrad (u : PeriodicNodeSpace 𝕜 τ) :
    perEdgeAvg 𝕜 τ (perGrad 𝕜 τ u) = 0 := DFunLike.congr_fun (perEdgeAvg_comp_perGrad 𝕜 τ) u
theorem perDiv_eq_zero_of_mem_latU {U : PeriodicEdgeSpace 𝕜 τ} (hU : U ∈ latU 𝕜 τ) :
    perDiv 𝕜 τ U = 0 := hU ▸ perDiv_perEdgeAvg U

end HodgeCorollariesImplicit

section HodgeDecomposition
variable (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} [NeZero d] (τ : Fin d → ℕ+)

/-- The uniform subspace $\mathcal{U}$ equals the range of the edge cell average $\Gamma_0$. -/
theorem latU_eq_range_perEdgeAvg : latU 𝕜 τ = LinearMap.range (perEdgeAvg 𝕜 τ).toLinearMap := by
  ext U; simp only [mem_latU, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  exact ⟨fun hU ↦ ⟨U, hU.symm⟩, by rintro ⟨f, rfl⟩; exact (perEdgeAvg_idem f).symm⟩
/-- The uniform subspace $\mathcal{U}$ equals the one-dimensional span of `constOne`. -/
theorem latU_eq_span_constOne : latU 𝕜 τ = 𝕜 ∙ PeriodicEdgeSpace.constOne 𝕜 τ := by
  ext U; rw [mem_latU, Submodule.mem_span_singleton]
  exact ⟨fun hU ↦ ⟨((edgeUnitCell τ).card : 𝕜)⁻¹ * ∑ e ∈ edgeUnitCell τ, U e,
    (hU.trans (perEdgeAvg_def U)).symm⟩,
    by rintro ⟨c, rfl⟩; rw [ContinuousLinearMap.map_smul, perEdgeAvg_constOne]⟩
/-- The orthogonal projection `(latU 𝕜 τ).starProjection` equals `perEdgeAvg 𝕜 τ`. -/
@[simp] theorem starProjection_latU : (latU 𝕜 τ).starProjection = perEdgeAvg 𝕜 τ := by
  ext f e
  have hproj : (latU 𝕜 τ).starProjection f = perEdgeAvg 𝕜 τ f :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (perEdgeAvg_mem_latU f) fun w hw ↦ by
      rw [inner_sub_left, inner_perEdgeAvg_left, ← hw, sub_self]
  rw [hproj]
/-- The periodic gradient subspace $\mathcal{E}$ equals $\mathrm{ran}\,D_\#$. -/
theorem latE_eq_range_perGrad : latE 𝕜 τ = LinearMap.range (perGrad 𝕜 τ).toLinearMap := by
  ext V
  simp only [mem_latE, perEdgeAvg_perGrad, true_and, LinearMap.mem_range,
    ContinuousLinearMap.coe_coe]
/-- The subspace $\mathcal{J}$ equals $\ker (D^\bullet)_\# \cap \ker \Gamma_0$. -/
theorem latJ_eq_ker_perDiv_inf_ker_perEdgeAvg :
    latJ 𝕜 τ =
      LinearMap.ker (perDiv 𝕜 τ).toLinearMap ⊓ LinearMap.ker (perEdgeAvg 𝕜 τ).toLinearMap := rfl
/-- Orthogonality $\mathcal{U} \perp \mathcal{E}$ in $\mathcal{F}_\#(E, \mathbb{K})$. -/
theorem isOrtho_latU_latE : latU 𝕜 τ ⟂ latE 𝕜 τ := by
  rw [Submodule.isOrtho_iff_inner_eq]; intro U hU V hV
  rw [mem_latU.mp hU, inner_perEdgeAvg_left, perEdgeAvg_eq_zero_of_mem_latE hV, inner_zero_right]
/-- Orthogonality $\mathcal{U} \perp \mathcal{J}$ in $\mathcal{F}_\#(E, \mathbb{K})$. -/
theorem isOrtho_latU_latJ : latU 𝕜 τ ⟂ latJ 𝕜 τ := by
  rw [Submodule.isOrtho_iff_inner_eq]; intro U hU J hJ
  rw [mem_latU.mp hU, inner_perEdgeAvg_left, hJ.2, inner_zero_right]
/-- Orthogonality $\mathcal{E} \perp \mathcal{J}$ in $\mathcal{F}_\#(E, \mathbb{K})$. -/
theorem isOrtho_latE_latJ : latE 𝕜 τ ⟂ latJ 𝕜 τ := by
  rw [Submodule.isOrtho_iff_inner_eq]; rintro V ⟨u, -, rfl⟩ J ⟨hJdiv, -⟩
  rw [inner_perGrad_left, hJdiv, neg_zero, inner_zero_right]
/-- Orthogonal complement identity $\mathcal{E}^\perp = \ker (D^\bullet)_\#$. -/
theorem latE_orthogonal_eq_ker_perDiv :
    (latE 𝕜 τ)ᗮ = LinearMap.ker (perDiv 𝕜 τ).toLinearMap := by
  have hrange : latE 𝕜 τ = (perGrad 𝕜 τ).range := latE_eq_range_perGrad 𝕜 τ
  rw [hrange, ContinuousLinearMap.orthogonal_range, adjoint_perGrad]; ext g; simp

/-- Kernel decomposition $\mathcal{U} \oplus^\perp \mathcal{J} = \ker (D^\bullet)_\#$. -/
theorem latU_sup_latJ_eq_ker_perDiv :
    latU 𝕜 τ ⊔ latJ 𝕜 τ = LinearMap.ker (perDiv 𝕜 τ).toLinearMap := by
  refine le_antisymm (sup_le (fun U hU ↦ perDiv_eq_zero_of_mem_latU hU) fun J hJ ↦ hJ.1) ?_
  intro g hg; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hg
  have hU : perEdgeAvg 𝕜 τ g ∈ latU 𝕜 τ := perEdgeAvg_mem_latU g
  have hJ : g - perEdgeAvg 𝕜 τ g ∈ latJ 𝕜 τ :=
    ⟨by rw [map_sub, hg, perDiv_perEdgeAvg, sub_zero], by rw [map_sub, perEdgeAvg_idem, sub_self]⟩
  exact add_sub_cancel (perEdgeAvg 𝕜 τ g) g ▸ Submodule.add_mem_sup hU hJ
/-- Full Hilbert space orthogonal Hodge decomposition
$\mathcal{F}_\#(E, \mathbb{K}) = \mathcal{U} \oplus^\perp \mathcal{E} \oplus^\perp \mathcal{J}$. -/
theorem latU_sup_latE_sup_latJ_eq_top : latU 𝕜 τ ⊔ latE 𝕜 τ ⊔ latJ 𝕜 τ = ⊤ := by
  rw [sup_right_comm, sup_comm, latU_sup_latJ_eq_ker_perDiv, ← latE_orthogonal_eq_ker_perDiv]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
/-- Orthogonal Hodge decomposition of `PeriodicEdgeSpace 𝕜 τ` into `latU`, `latE`, and `latJ`,
with `latU ⊔ latJ = ker perDiv`, `latU = range perEdgeAvg`, and `latE = range perGrad`. -/
theorem lattice_hodge_decomposition :
    (latU 𝕜 τ ⟂ latE 𝕜 τ) ∧ (latU 𝕜 τ ⟂ latJ 𝕜 τ) ∧ (latE 𝕜 τ ⟂ latJ 𝕜 τ) ∧
      latU 𝕜 τ ⊔ latE 𝕜 τ ⊔ latJ 𝕜 τ = ⊤ ∧
      latU 𝕜 τ ⊔ latJ 𝕜 τ = LinearMap.ker (perDiv 𝕜 τ).toLinearMap ∧
      latU 𝕜 τ = LinearMap.range (perEdgeAvg 𝕜 τ).toLinearMap ∧
      latE 𝕜 τ = LinearMap.range (perGrad 𝕜 τ).toLinearMap :=
  ⟨isOrtho_latU_latE 𝕜 τ, isOrtho_latU_latJ 𝕜 τ, isOrtho_latE_latJ 𝕜 τ,
    latU_sup_latE_sup_latJ_eq_top 𝕜 τ, latU_sup_latJ_eq_ker_perDiv 𝕜 τ,
    latU_eq_range_perEdgeAvg 𝕜 τ, latE_eq_range_perGrad 𝕜 τ⟩
end HodgeDecomposition

/-! ### 5. Joint Non-Degeneracy Benchmark Witness ($d = 2$, $\tau = (2, 2)$) -/

/-- The $2 \times 2$ period vector $\tau = (2, 2)$ on $\mathbb{Z}^2$. -/
def twoByTwoPeriod : Fin 2 → ℕ+ := fun _ ↦ ⟨2, by omega⟩
/-- On the $2 \times 2$ periodic square lattice, $\mathcal{U}$ is nontrivial. -/
theorem latU_twoByTwo_ne_bot (𝕜 : Type*) [RCLike 𝕜] : latU 𝕜 twoByTwoPeriod ≠ ⊥ := by
  intro h
  have hmem : PeriodicEdgeSpace.constOne 𝕜 twoByTwoPeriod ∈ latU 𝕜 twoByTwoPeriod :=
    constOne_mem_latU
  rw [h, Submodule.mem_bot] at hmem; exact PeriodicEdgeSpace.constOne_ne_zero hmem
/-- On the $2 \times 2$ periodic square lattice, $\mathcal{E}$ is nontrivial. -/
theorem latE_twoByTwo_ne_bot (𝕜 : Type*) [RCLike 𝕜] : latE 𝕜 twoByTwoPeriod ≠ ⊥ := by
  intro h
  let s₀ : ↥(nodeUnitCell twoByTwoPeriod) := ⟨0, zero_mem_nodeUnitCell twoByTwoPeriod⟩
  let u : PeriodicNodeSpace 𝕜 twoByTwoPeriod := nodeDelta 𝕜 twoByTwoPeriod s₀
  have hmem : perGrad 𝕜 twoByTwoPeriod u ∈ latE 𝕜 twoByTwoPeriod :=
    (latE_eq_range_perGrad 𝕜 twoByTwoPeriod).symm ▸ ⟨u, rfl⟩
  rw [h, Submodule.mem_bot] at hmem; have heval := DFunLike.congr_fun hmem (0, 0)
  have hhead : nodeMod twoByTwoPeriod (LatticeEdge.head ((0, 0) : LatticeEdge 2)) ≠ 0 := by
    intro hmod; have h0 := congrFun hmod 0
    simp [twoByTwoPeriod, nodeMod_apply, LatticeEdge.head_mk] at h0
  have htail : nodeMod twoByTwoPeriod (LatticeEdge.tail ((0, 0) : LatticeEdge 2)) = 0 := by
    simp [twoByTwoPeriod, LatticeEdge.tail_mk]
  simp only [perGrad_apply, u, nodeDelta_apply, s₀, hhead, ↓reduceIte, htail, zero_sub,
    PeriodicEdgeSpace.zero_apply, neg_eq_zero] at heval
  exact one_ne_zero heval
/-- On the $2 \times 2$ periodic square lattice, $\mathcal{J}$ is nontrivial. -/
theorem latJ_twoByTwo_ne_bot (𝕜 : Type*) [RCLike 𝕜] : latJ 𝕜 twoByTwoPeriod ≠ ⊥ := by
  intro h
  let J : PeriodicEdgeSpace 𝕜 twoByTwoPeriod :=
    ⟨fun e ↦ if e.2 = 0 then (1 : 𝕜) else -1, fun _ _ _ ↦ rfl⟩
  have hdiv : perDiv 𝕜 twoByTwoPeriod J = 0 := by ext p; simp [J, Fin.sum_univ_two]
  have havg : perEdgeAvg 𝕜 twoByTwoPeriod J = 0 := by
    ext e; rw [perEdgeAvg_apply, edgeUnitCell_def, Finset.sum_product]; simp [J, Fin.sum_univ_two]
  have hmem : J ∈ latJ 𝕜 twoByTwoPeriod := ⟨hdiv, havg⟩
  rw [h, Submodule.mem_bot] at hmem; have heval := DFunLike.congr_fun hmem (0, 0)
  simp only [J, PeriodicEdgeSpace.coe_mk, ↓reduceIte, PeriodicEdgeSpace.zero_apply] at heval
  exact one_ne_zero heval


end Papers.arxiv_2210_05761
