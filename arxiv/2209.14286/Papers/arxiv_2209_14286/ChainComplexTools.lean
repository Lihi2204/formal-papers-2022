module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Schmidhuber, Seth Lloyd,
   "Complexity-Theoretic Limitations on Quantum Algorithms for Topological Data Analysis",
   arXiv:2209.14286, https://arxiv.org/abs/2209.14286, DOI:
   https://doi.org/10.1103/PRXQuantum.4.040349. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Finite-Dimensional Chain Complexes, Snake Lemma, and Duality

Pure linear-algebraic homological machinery over a field `𝕜` used across the simplicial homology
and duality proofs for Schmidhuber and Lloyd, *Complexity-Theoretic Limitations on Quantum
Algorithms for Topological Data Analysis* (`arXiv:2209.14286`).

## Main definitions

* `Papers.arxiv_2209_14286.FiniteChainComplex`: finite-dimensional `ℕ`-indexed chain complexes
  over a field `𝕜`.
* `Papers.arxiv_2209_14286.FiniteChainComplex.ChainMap`: morphisms of finite chain complexes
  and their induced maps on homology (`mapH`).
* `Papers.arxiv_2209_14286.FiniteChainComplex.ShortExactChainSeq`: short exact sequences of
  chain complexes with the snake-lemma connecting homomorphism (`connecting`).

## Main results

* `Papers.arxiv_2209_14286.FiniteChainComplex.betti_prod`, `betti_eq_of_iso`,
  `betti_eq_of_dual_iso`: additivity, isomorphism invariance, and reversed dual-complex invariance
  of Betti numbers.
* `Papers.arxiv_2209_14286.FiniteChainComplex.ShortExactChainSeq.betti_succ_le_add`,
  `betti_succ_eq_of_acyclic_mid`, `betti_eq_zero_of_acyclic_ends`,
  `betti_succ_eq_add_of_zero_induced`: long-exact-sequence dimension formulas.
-/

public section

namespace Papers.arxiv_2209_14286

universe u v

/-- A finite-dimensional `ℕ`-indexed chain complex of vector spaces over a field `𝕜`. -/
structure FiniteChainComplex (𝕜 : Type v) [Field 𝕜] where
  /-- Chain space in degree `m`. -/
  X : ℕ → Type u
  /-- Additive group structure on `X m`. -/
  instAdd : ∀ m, AddCommGroup (X m)
  /-- Module structure on `X m`. -/
  instMod : ∀ m, Module 𝕜 (X m)
  /-- Finite-dimensionality of `X m`. -/
  instFin : ∀ m, Module.Finite 𝕜 (X m)
  /-- Differential `d_m : X (m + 1) →ₗ[𝕜] X m`. -/
  d : ∀ m, X (m + 1) →ₗ[𝕜] X m
  /-- Complex condition `d_m ∘ d_{m+1} = 0`. -/
  d_comp_d : ∀ m, (d m).comp (d (m + 1)) = 0

attribute [instance] FiniteChainComplex.instAdd FiniteChainComplex.instMod
  FiniteChainComplex.instFin

namespace FiniteChainComplex

variable {𝕜 : Type v} [Field 𝕜]

/-- Pointwise form of `d_m ∘ d_{m+1} = 0`. -/
theorem d_d (C : FiniteChainComplex.{u, v} 𝕜) (m : ℕ) (x : C.X (m + 2)) :
    C.d m (C.d (m + 1) x) = 0 :=
  LinearMap.congr_fun (C.d_comp_d m) x

/-- Linear equivalence transporting chain spaces along an index equality `a = b`. -/
def equivOfEq (C : FiniteChainComplex.{u, v} 𝕜) {a b : ℕ} (h : a = b) : C.X a ≃ₗ[𝕜] C.X b := by
  subst h
  exact LinearEquiv.refl 𝕜 _

/-- `equivOfEq` along `rfl` is the identity map. -/
theorem equivOfEq_rfl (C : FiniteChainComplex.{u, v} 𝕜) {a : ℕ} (x : C.X a) :
    C.equivOfEq rfl x = x := by
  rfl

/-- The cycle submodule in degree `m` (`⊤` at `m = 0`, `ker d_k` at `m = k + 1`). -/
@[expose] def cycles (C : FiniteChainComplex.{u, v} 𝕜) : (m : ℕ) → Submodule 𝕜 (C.X m)
  | 0 => ⊤
  | k + 1 => LinearMap.ker (C.d k)

/-- The boundary submodule `im d_m` in degree `m`. -/
@[expose] def boundaries (C : FiniteChainComplex.{u, v} 𝕜) (m : ℕ) : Submodule 𝕜 (C.X m) :=
  LinearMap.range (C.d m)

/-- Every boundary is a cycle. -/
theorem boundaries_le_cycles (C : FiniteChainComplex.{u, v} 𝕜) (m : ℕ) :
    C.boundaries m ≤ C.cycles m := by
  cases m with
  | zero => exact le_top
  | succ k =>
    rw [boundaries, cycles, LinearMap.range_le_ker_iff]
    exact C.d_comp_d k

/-- Boundaries viewed as a submodule of cycles in degree `m`. -/
@[expose] def boundariesInCycles (C : FiniteChainComplex.{u, v} 𝕜) (m : ℕ) :
    Submodule 𝕜 (C.cycles m) :=
  Submodule.comap (C.cycles m).subtype (C.boundaries m)

/-- Membership in `C.boundaries m`. -/
theorem mem_boundaries_iff (C : FiniteChainComplex.{u, v} 𝕜) (m : ℕ) (x : C.X m) :
    x ∈ C.boundaries m ↔ ∃ y, C.d m y = x :=
  Iff.rfl

/-- Membership in `C.boundariesInCycles m`. -/
theorem mem_boundariesInCycles_iff (C : FiniteChainComplex.{u, v} 𝕜) (m : ℕ) (z : C.cycles m) :
    z ∈ C.boundariesInCycles m ↔ ∃ y, C.d m y = z.1 :=
  Iff.rfl

/-- The `m`-th homology vector space `Z_m / B_m`. -/
abbrev H (C : FiniteChainComplex.{u, v} 𝕜) (m : ℕ) : Type u :=
  C.cycles m ⧸ C.boundariesInCycles m

/-- The `m`-th Betti number `dim H_m(C)`. -/
noncomputable def betti (C : FiniteChainComplex.{u, v} 𝕜) (m : ℕ) : ℕ :=
  Module.finrank 𝕜 (C.H m)

/-- Explicit rank-nullity formula `betti C m = dim Z_m - dim B_m`. -/
theorem betti_eq (C : FiniteChainComplex.{u, v} 𝕜) (m : ℕ) :
    C.betti m =
      Module.finrank 𝕜 (C.cycles m) - Module.finrank 𝕜 (C.boundaries m) := by
  have hadd :
      C.betti m + Module.finrank 𝕜 (C.boundariesInCycles m) =
        Module.finrank 𝕜 (C.cycles m) :=
    Submodule.finrank_quotient_add_finrank (C.boundariesInCycles m)
  have hmap : Submodule.map (C.cycles m).subtype (C.boundariesInCycles m) = C.boundaries m :=
    Submodule.map_comap_eq_of_le (by simpa using C.boundaries_le_cycles m)
  have hdim : Module.finrank 𝕜 (C.boundariesInCycles m) = Module.finrank 𝕜 (C.boundaries m) := by
    rw [← hmap, Submodule.finrank_map_subtype_eq]
  omega

/-- A homology space has dimension `0` iff every class is zero. -/
theorem betti_eq_zero_iff (C : FiniteChainComplex.{u, v} 𝕜) (m : ℕ) :
    C.betti m = 0 ↔ ∀ x : C.H m, x = 0 := by
  rw [betti, Module.finrank_zero_iff, subsingleton_iff_forall_eq 0]

/-- A morphism of finite-dimensional chain complexes. -/
structure ChainMap (A B : FiniteChainComplex.{u, v} 𝕜) where
  /-- Component linear maps. -/
  f : ∀ m, A.X m →ₗ[𝕜] B.X m
  /-- Commutation with differentials. -/
  comm : ∀ m, (B.d m).comp (f (m + 1)) = (f m).comp (A.d m)

/-- Apply `ChainMap.comm` pointwise. -/
theorem ChainMap.comm_apply {A B : FiniteChainComplex.{u, v} 𝕜} (φ : ChainMap A B) (m : ℕ)
    (x : A.X (m + 1)) : B.d m (φ.f (m + 1) x) = φ.f m (A.d m x) :=
  LinearMap.congr_fun (φ.comm m) x

/-- Composition of chain maps. -/
@[expose] def ChainMap.comp {A B C : FiniteChainComplex.{u, v} 𝕜}
    (ψ : ChainMap B C) (φ : ChainMap A B) : ChainMap A C where
  f m := (ψ.f m).comp (φ.f m)
  comm m := by
    ext x
    simp only [LinearMap.comp_apply, ψ.comm_apply, φ.comm_apply]

/-- A chain map sends cycles into cycles. -/
theorem ChainMap.mapsTo_cycles {A B : FiniteChainComplex.{u, v} 𝕜} (φ : ChainMap A B) (m : ℕ)
    {x : A.X m} (hx : x ∈ A.cycles m) : φ.f m x ∈ B.cycles m := by
  cases m with
  | zero => trivial
  | succ k =>
    simp only [cycles, LinearMap.mem_ker] at hx ⊢
    rw [φ.comm_apply, hx, map_zero]

/-- Induced linear map on homology `H_m(A) →ₗ[𝕜] H_m(B)`. -/
def ChainMap.mapH {A B : FiniteChainComplex.{u, v} 𝕜} (φ : ChainMap A B) (m : ℕ) :
    A.H m →ₗ[𝕜] B.H m :=
  Submodule.mapQ (A.boundariesInCycles m) (B.boundariesInCycles m)
    ((φ.f m).restrict fun _ hx => φ.mapsTo_cycles m hx)
    (by
      intro z hz
      simp only [Submodule.mem_comap, boundariesInCycles, boundaries, LinearMap.mem_range,
        Submodule.coe_subtype, LinearMap.restrict_apply] at hz ⊢
      obtain ⟨w, hw⟩ := hz
      exact ⟨φ.f (m + 1) w, by rw [φ.comm_apply, hw]⟩)

/-- Evaluation of `ChainMap.mapH` on a homology class. -/
@[simp]
theorem ChainMap.mapH_mk {A B : FiniteChainComplex.{u, v} 𝕜} (φ : ChainMap A B) (m : ℕ)
    (z : A.cycles m) :
    φ.mapH m (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨φ.f m z.1, φ.mapsTo_cycles m z.2⟩ := by
  exact Submodule.mapQ_apply _ _ _ z

/-- Functoriality of `ChainMap.mapH`. -/
theorem ChainMap.mapH_comp {A B C : FiniteChainComplex.{u, v} 𝕜}
    (ψ : ChainMap B C) (φ : ChainMap A B) (m : ℕ) :
    (ψ.comp φ).mapH m = (ψ.mapH m).comp (φ.mapH m) := by
  apply Submodule.linearMap_qext
  ext z
  rfl

/-- Direct product (biproduct) of two finite-dimensional chain complexes. -/
abbrev prod (A B : FiniteChainComplex.{u, v} 𝕜) : FiniteChainComplex.{u, v} 𝕜 where
  X m := A.X m × B.X m
  instAdd _ := inferInstance
  instMod _ := inferInstance
  instFin _ := inferInstance
  d m := LinearMap.prodMap (A.d m) (B.d m)
  d_comp_d m := LinearMap.ext fun p => Prod.ext (A.d_d m p.1) (B.d_d m p.2)

/-- Betti numbers of a product complex are additive. -/
theorem betti_prod (A B : FiniteChainComplex.{u, v} 𝕜) (m : ℕ) :
    (A.prod B).betti m = A.betti m + B.betti m := by
  have hker : Module.finrank 𝕜 ((A.prod B).cycles m) =
      Module.finrank 𝕜 (A.cycles m) + Module.finrank 𝕜 (B.cycles m) := by
    cases m with
    | zero =>
      rw [cycles, cycles, cycles, finrank_top, finrank_top, finrank_top]
      exact Module.finrank_prod
    | succ k =>
      let e : (A.prod B).cycles (k + 1) ≃ₗ[𝕜] A.cycles (k + 1) × B.cycles (k + 1) :=
        { toFun := fun z =>
            (⟨z.1.1, by
                have hz : (A.d k z.1.1, B.d k z.1.2) = (0, 0) := z.2
                exact congrArg Prod.fst hz⟩,
             ⟨z.1.2, by
                have hz : (A.d k z.1.1, B.d k z.1.2) = (0, 0) := z.2
                exact congrArg Prod.snd hz⟩)
          invFun := fun p =>
            ⟨(p.1.1, p.2.1), Prod.ext p.1.2 p.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [LinearEquiv.finrank_eq e, Module.finrank_prod]
  have hbdry : Module.finrank 𝕜 ((A.prod B).boundaries m) =
      Module.finrank 𝕜 (A.boundaries m) + Module.finrank 𝕜 (B.boundaries m) := by
    let e : (A.prod B).boundaries m ≃ₗ[𝕜] A.boundaries m × B.boundaries m :=
      { toFun := fun z =>
          (⟨z.1.1, by
              obtain ⟨⟨a, _⟩, h⟩ := z.2
              exact ⟨a, congrArg Prod.fst h⟩⟩,
           ⟨z.1.2, by
              obtain ⟨⟨_, b⟩, h⟩ := z.2
              exact ⟨b, congrArg Prod.snd h⟩⟩)
        invFun := fun p =>
          ⟨(p.1.1, p.2.1), by
            obtain ⟨a, ha⟩ := p.1.2
            obtain ⟨b, hb⟩ := p.2.2
            exact ⟨(a, b), Prod.ext ha hb⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [LinearEquiv.finrank_eq e, Module.finrank_prod]
  have hleA : Module.finrank 𝕜 (A.boundaries m) ≤ Module.finrank 𝕜 (A.cycles m) :=
    Submodule.finrank_mono (A.boundaries_le_cycles m)
  have hleB : Module.finrank 𝕜 (B.boundaries m) ≤ Module.finrank 𝕜 (B.cycles m) :=
    Submodule.finrank_mono (B.boundaries_le_cycles m)
  rw [betti_eq, betti_eq, betti_eq, hker, hbdry]
  omega

/-- Isomorphic chain complexes have identical Betti numbers. -/
theorem betti_eq_of_iso {A B : FiniteChainComplex.{u, v} 𝕜}
    (e : ∀ m, A.X m ≃ₗ[𝕜] B.X m)
    (hcomm : ∀ m x, B.d m (e (m + 1) x) = e m (A.d m x)) (m : ℕ) :
    A.betti m = B.betti m := by
  have hker : Module.finrank 𝕜 (A.cycles m) = Module.finrank 𝕜 (B.cycles m) := by
    cases m with
    | zero =>
      rw [cycles, cycles, finrank_top, finrank_top]
      exact LinearEquiv.finrank_eq (e 0)
    | succ k =>
      let ek : A.cycles (k + 1) ≃ₗ[𝕜] B.cycles (k + 1) :=
        { toFun := fun z => ⟨e (k + 1) z.1, by
            change B.d k (e (k + 1) z.1) = 0
            have hz : A.d k z.1 = 0 := z.2
            rw [hcomm, hz, map_zero]⟩
          invFun := fun z => ⟨(e (k + 1)).symm z.1, by
            change A.d k ((e (k + 1)).symm z.1) = 0
            apply (e k).injective
            have hz : B.d k z.1 = 0 := z.2
            rw [← hcomm, LinearEquiv.apply_symm_apply, hz, map_zero]⟩
          left_inv := fun z => Subtype.ext ((e (k + 1)).symm_apply_apply z.1)
          right_inv := fun z => Subtype.ext ((e (k + 1)).apply_symm_apply z.1)
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      exact LinearEquiv.finrank_eq ek
  have hbdry : Module.finrank 𝕜 (A.boundaries m) = Module.finrank 𝕜 (B.boundaries m) := by
    have hmap : Submodule.map (e m).toLinearMap (A.boundaries m) = B.boundaries m := by
      ext y
      simp only [Submodule.mem_map, boundaries, LinearMap.mem_range, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨e (m + 1) x, hcomm m x⟩
      · rintro ⟨x, rfl⟩
        exact ⟨A.d m ((e (m + 1)).symm x), ⟨(e (m + 1)).symm x, rfl⟩, by
          rw [← hcomm, LinearEquiv.apply_symm_apply]⟩
    rw [← hmap, LinearEquiv.finrank_map_eq]
  rw [betti_eq, betti_eq, hker, hbdry]

/-- Reversed dual-complex Betti invariance: if `D_r ≃ₗ[𝕜] Dual 𝕜 (C_{N - r})` intertwines `D.d r`
with the transpose of `C.d (N - r - 1)` for `r < N`, and both complexes vanish above degree `N`,
then `D.betti r = C.betti (N - r)` for all `r ≤ N`. -/
theorem betti_eq_of_dual_iso {C D : FiniteChainComplex.{u, v} 𝕜} {N : ℕ}
    (hC_top : Subsingleton (C.X (N + 1)))
    (hD_top : Subsingleton (D.X (N + 1)))
    (e : ∀ r, r ≤ N → D.X r ≃ₗ[𝕜] Module.Dual 𝕜 (C.X (N - r)))
    (hadj : ∀ (r : ℕ) (hr : r < N) (y : D.X (r + 1)) (x : C.X (N - (r + 1) + 1)),
      e r (Nat.le_of_lt hr) (D.d r y) (C.equivOfEq (by omega) x) =
        e (r + 1) hr y (C.d (N - (r + 1)) x))
    {r : ℕ} (hr : r ≤ N) :
    D.betti r = C.betti (N - r) := by
  have hdim_X : ∀ j (hj : j ≤ N),
      Module.finrank 𝕜 (D.X j) = Module.finrank 𝕜 (C.X (N - j)) := fun j hj => by
    rw [LinearEquiv.finrank_eq (e j hj), Subspace.dual_finrank_eq]
  have hrank : ∀ j (hj : j < N),
      Module.finrank 𝕜 (D.boundaries j) = Module.finrank 𝕜 (C.boundaries (N - (j + 1))) := by
    intro j hj
    let eCast : C.X (N - (j + 1) + 1) ≃ₗ[𝕜] C.X (N - j) := C.equivOfEq (by omega)
    let eqv := (e j (Nat.le_of_lt hj)).trans eCast.dualMap
    have hcomp :
        eqv.toLinearMap.comp (D.d j) =
          (C.d (N - (j + 1))).dualMap.comp (e (j + 1) hj).toLinearMap := by
      ext y x
      exact hadj j hj y x
    have hD_map :
        Module.finrank 𝕜 (D.boundaries j) =
          Module.finrank 𝕜 (LinearMap.range (eqv.toLinearMap.comp (D.d j))) := by
      rw [boundaries, LinearMap.range_comp, LinearEquiv.finrank_map_eq]
    have hR_map :
        Module.finrank 𝕜
            (LinearMap.range
              ((C.d (N - (j + 1))).dualMap.comp (e (j + 1) hj).toLinearMap)) =
          Module.finrank 𝕜 (C.boundaries (N - (j + 1))) := by
      rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range (e (j + 1) hj)),
        LinearMap.finrank_range_dualMap_eq_finrank_range, boundaries]
    rw [hD_map, hcomp, hR_map]
  let prevRank : FiniteChainComplex.{u, v} 𝕜 → ℕ → ℤ := fun E m =>
    match m with
    | 0 => 0
    | k + 1 => (Module.finrank 𝕜 (E.boundaries k) : ℤ)
  have hbetti_formula : ∀ (E : FiniteChainComplex.{u, v} 𝕜) (m : ℕ),
      (E.betti m : ℤ) =
        (Module.finrank 𝕜 (E.X m) : ℤ) - prevRank E m -
          (Module.finrank 𝕜 (E.boundaries m) : ℤ) := by
    intro E m
    have hle : Module.finrank 𝕜 (E.boundaries m) ≤ Module.finrank 𝕜 (E.cycles m) :=
      Submodule.finrank_mono (E.boundaries_le_cycles m)
    rw [E.betti_eq]
    cases m with
    | zero =>
      have htop : Module.finrank 𝕜 (E.cycles 0) = Module.finrank 𝕜 (E.X 0) :=
        finrank_top 𝕜 (E.X 0)
      rw [htop] at hle ⊢
      simp only [prevRank]
      omega
    | succ k =>
      have hrn := LinearMap.finrank_range_add_finrank_ker (E.d k)
      change ((Module.finrank 𝕜 (LinearMap.ker (E.d k)) -
        Module.finrank 𝕜 (E.boundaries (k + 1)) : ℕ) : ℤ) =
        (Module.finrank 𝕜 (E.X (k + 1)) : ℤ) - (Module.finrank 𝕜 (E.boundaries k) : ℤ) -
          (Module.finrank 𝕜 (E.boundaries (k + 1)) : ℤ)
      have hbd : Module.finrank 𝕜 (LinearMap.range (E.d k)) =
          Module.finrank 𝕜 (E.boundaries k) := rfl
      have hle' : Module.finrank 𝕜 (E.boundaries (k + 1)) ≤
          Module.finrank 𝕜 (LinearMap.ker (E.d k)) := hle
      omega
  have hC_bdry_top : Module.finrank 𝕜 (C.boundaries N) = 0 := by
    have hle := LinearMap.finrank_range_le (C.d N)
    have h0 : Module.finrank 𝕜 (C.X (N + 1)) = 0 := Module.finrank_zero_of_subsingleton
    rw [boundaries]
    omega
  have hD_bdry_top : Module.finrank 𝕜 (D.boundaries N) = 0 := by
    have hle := LinearMap.finrank_range_le (D.d N)
    have h0 : Module.finrank 𝕜 (D.X (N + 1)) = 0 := Module.finrank_zero_of_subsingleton
    rw [boundaries]
    omega
  have hD := hbetti_formula D r
  have hC := hbetti_formula C (N - r)
  have hX := hdim_X r hr
  have hprev : prevRank D r = (Module.finrank 𝕜 (C.boundaries (N - r)) : ℤ) := by
    cases r with
    | zero => simp [prevRank, hC_bdry_top]
    | succ k =>
      have hk : k < N := by omega
      simp [prevRank, hrank k hk]
  have hnext : (Module.finrank 𝕜 (D.boundaries r) : ℤ) = prevRank C (N - r) := by
    by_cases hEq : r = N
    · subst hEq
      simp [prevRank, hD_bdry_top]
    · have hlt : r < N := by omega
      have hsub : N - r = (N - (r + 1)) + 1 := by omega
      rw [hsub, hrank r hlt]
  rw [hprev, hnext, hX] at hD
  omega

/-- A short exact sequence `0 → A → B → C → 0` of finite-dimensional chain complexes. -/
structure ShortExactChainSeq (A B C : FiniteChainComplex.{u, v} 𝕜) where
  /-- Injective chain map `A → B`. -/
  i : ChainMap A B
  /-- Surjective chain map `B → C`. -/
  p : ChainMap B C
  /-- Componentwise injectivity of `i`. -/
  hinj : ∀ m, Function.Injective (i.f m)
  /-- Componentwise surjectivity of `p`. -/
  hsurj : ∀ m, Function.Surjective (p.f m)
  /-- Componentwise exactness `range i = ker p`. -/
  hexact : ∀ m, LinearMap.range (i.f m) = LinearMap.ker (p.f m)

namespace ShortExactChainSeq

variable {A B C : FiniteChainComplex.{u, v} 𝕜}

/-- `p ∘ i = 0` in every degree. -/
theorem p_comp_i_apply (S : ShortExactChainSeq A B C) (m : ℕ) (a : A.X m) :
    S.p.f m (S.i.f m a) = 0 := by
  have h : S.i.f m a ∈ LinearMap.ker (S.p.f m) := by
    rw [← S.hexact m]; exact ⟨a, rfl⟩
  exact LinearMap.mem_ker.mp h

/-- Exactness in homology at `B.H m`: `range (i_*) = ker (p_*)`. -/
theorem range_mapH_i_eq_ker_mapH_p (S : ShortExactChainSeq A B C) (m : ℕ) :
    LinearMap.range (S.i.mapH m) = LinearMap.ker (S.p.mapH m) := by
  ext x
  refine Quotient.inductionOn' x fun z => ?_
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Submodule.Quotient.mk''_eq_mk,
    ChainMap.mapH_mk, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y, hy⟩
    refine Quotient.inductionOn' y (fun a ha => ?_) hy
    simp only [Submodule.Quotient.mk''_eq_mk, ChainMap.mapH_mk, Submodule.Quotient.eq] at ha
    simp only [boundariesInCycles, Submodule.mem_comap, Submodule.coe_subtype,
      boundaries, LinearMap.mem_range] at ha ⊢
    obtain ⟨w, hw⟩ := ha
    refine ⟨S.p.f (m + 1) (-w), ?_⟩
    rw [S.p.comm_apply, map_neg, map_neg, hw, Submodule.coe_sub, map_sub, S.p_comp_i_apply]
    abel
  · intro hz
    simp only [boundariesInCycles, Submodule.mem_comap, Submodule.coe_subtype,
      boundaries, LinearMap.mem_range] at hz
    obtain ⟨c, hc⟩ := hz
    obtain ⟨b, hb⟩ := S.hsurj (m + 1) c
    have hker : z.1 - B.d m b ∈ LinearMap.ker (S.p.f m) := by
      rw [LinearMap.mem_ker, map_sub, ← S.p.comm_apply, hb, hc, sub_self]
    rw [← S.hexact m] at hker
    obtain ⟨a, ha⟩ := hker
    have ha_cyc : a ∈ A.cycles m := by
      cases m with
      | zero => trivial
      | succ k =>
        simp only [cycles, LinearMap.mem_ker]
        apply S.hinj k
        have hz0 : B.d k z.1 = 0 := z.2
        rw [← S.i.comm_apply, ha, map_sub, hz0, B.d_d k b, sub_zero, map_zero]
    refine ⟨Submodule.Quotient.mk (p := A.boundariesInCycles m) ⟨a, ha_cyc⟩, ?_⟩
    rw [ChainMap.mapH_mk, Submodule.Quotient.eq]
    simp only [boundariesInCycles, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.coe_sub, boundaries, LinearMap.mem_range]
    exact ⟨-b, by rw [map_neg, ha]; abel⟩

/-- Existence of a snake-lemma preimage for any cycle `z ∈ C.cycles (m + 1)`. -/
private theorem exists_connecting_witness (S : ShortExactChainSeq A B C) (m : ℕ)
    (z : C.cycles (m + 1)) :
    ∃ (a : A.cycles m) (b : B.X (m + 1)), S.p.f (m + 1) b = z.1 ∧ S.i.f m a.1 = B.d m b := by
  obtain ⟨b, hb⟩ := S.hsurj (m + 1) z.1
  have hker : B.d m b ∈ LinearMap.ker (S.p.f m) := by
    rw [LinearMap.mem_ker, ← S.p.comm_apply, hb]
    exact z.2
  rw [← S.hexact m] at hker
  obtain ⟨a, ha⟩ := hker
  have ha_cyc : a ∈ A.cycles m := by
    cases m with
    | zero => trivial
    | succ k =>
      simp only [cycles, LinearMap.mem_ker]
      apply S.hinj k
      rw [← S.i.comm_apply, ha, B.d_d k b, map_zero]
  exact ⟨⟨a, ha_cyc⟩, b, hb, ha⟩

/-- Uniqueness in homology of the snake-lemma class. -/
private theorem connecting_well_defined (S : ShortExactChainSeq A B C) (m : ℕ)
    {z₁ z₂ : C.cycles (m + 1)} {a₁ a₂ : A.cycles m} {b₁ b₂ : B.X (m + 1)}
    (hb₁ : S.p.f (m + 1) b₁ = z₁.1) (ha₁ : S.i.f m a₁.1 = B.d m b₁)
    (hb₂ : S.p.f (m + 1) b₂ = z₂.1) (ha₂ : S.i.f m a₂.1 = B.d m b₂)
    (hrel : z₁.1 - z₂.1 ∈ C.boundaries (m + 1)) :
    (Submodule.Quotient.mk a₁ : A.H m) = Submodule.Quotient.mk a₂ := by
  obtain ⟨c, hc⟩ := hrel
  obtain ⟨b', hb'⟩ := S.hsurj (m + 2) c
  have hker : b₁ - b₂ - B.d (m + 1) b' ∈ LinearMap.ker (S.p.f (m + 1)) := by
    rw [LinearMap.mem_ker, map_sub, map_sub, hb₁, hb₂, ← S.p.comm_apply, hb', hc, sub_self]
  rw [← S.hexact (m + 1)] at hker
  obtain ⟨a', ha'⟩ := hker
  rw [Submodule.Quotient.eq]
  simp only [boundariesInCycles, Submodule.mem_comap, Submodule.coe_subtype,
    boundaries, LinearMap.mem_range]
  refine ⟨a', ?_⟩
  apply S.hinj m
  rw [← S.i.comm_apply, ha', map_sub, map_sub, B.d_d m b', sub_zero, ← ha₁, ← ha₂, ← map_sub]
  rfl

/-- The snake-lemma connecting homomorphism `δ_m : H_{m+1}(C) →ₗ[𝕜] H_m(A)`. -/
noncomputable def connecting (S : ShortExactChainSeq A B C) (m : ℕ) :
    C.H (m + 1) →ₗ[𝕜] A.H m :=
  Submodule.liftQ (C.boundariesInCycles (m + 1))
    { toFun := fun z => Submodule.Quotient.mk (S.exists_connecting_witness m z).choose
      map_add' := fun z₁ z₂ => by
        obtain ⟨b₁, hb₁, ha₁⟩ := (S.exists_connecting_witness m z₁).choose_spec
        obtain ⟨b₂, hb₂, ha₂⟩ := (S.exists_connecting_witness m z₂).choose_spec
        obtain ⟨b₁₂, hb₁₂, ha₁₂⟩ := (S.exists_connecting_witness m (z₁ + z₂)).choose_spec
        rw [← Submodule.Quotient.mk_add]
        exact S.connecting_well_defined m (z₁ := z₁ + z₂) (z₂ := z₁ + z₂)
          (b₁ := b₁₂) (b₂ := b₁ + b₂) hb₁₂ ha₁₂
          (by rw [map_add, hb₁, hb₂]; rfl)
          (by rw [map_add, ← ha₁, ← ha₂, ← map_add]; rfl)
          (by rw [sub_self]; exact Submodule.zero_mem _)
      map_smul' := fun c z => by
        obtain ⟨b₁, hb₁, ha₁⟩ := (S.exists_connecting_witness m z).choose_spec
        obtain ⟨b₂, hb₂, ha₂⟩ := (S.exists_connecting_witness m (c • z)).choose_spec
        simp only [RingHom.id_apply]
        rw [← Submodule.Quotient.mk_smul]
        exact S.connecting_well_defined m (z₁ := c • z) (z₂ := c • z)
          (b₁ := b₂) (b₂ := c • b₁) hb₂ ha₂
          (by rw [map_smul, hb₁]; rfl)
          (by rw [map_smul, ← ha₁, ← map_smul]; rfl)
          (by rw [sub_self]; exact Submodule.zero_mem _) }
    (by
      intro z hz
      simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
      obtain ⟨b₁, hb₁, ha₁⟩ := (S.exists_connecting_witness m z).choose_spec
      have hzero : (0 : A.H m) = Submodule.Quotient.mk 0 := rfl
      rw [hzero]
      exact S.connecting_well_defined m (z₁ := z) (z₂ := 0) (b₁ := b₁) (b₂ := 0) hb₁ ha₁
        (by rw [map_zero]; rfl) (by simp [map_zero])
        (by simpa [boundariesInCycles] using hz))

/-- Characterization of `connecting` via any lifting witness. -/
theorem connecting_mk_eq (S : ShortExactChainSeq A B C) (m : ℕ)
    {z : C.cycles (m + 1)} {a : A.cycles m} {b : B.X (m + 1)}
    (hb : S.p.f (m + 1) b = z.1) (ha : S.i.f m a.1 = B.d m b) :
    S.connecting m (Submodule.Quotient.mk z) = Submodule.Quotient.mk a := by
  obtain ⟨b₀, hb₀, ha₀⟩ := (S.exists_connecting_witness m z).choose_spec
  exact S.connecting_well_defined m (z₁ := z) (z₂ := z) hb₀ ha₀ hb ha
    (by rw [sub_self]; exact Submodule.zero_mem _)

/-- Exactness in homology at `C.H (m + 1)`: `range (p_*) = ker δ`. -/
theorem range_mapH_p_eq_ker_connecting (S : ShortExactChainSeq A B C) (m : ℕ) :
    LinearMap.range (S.p.mapH (m + 1)) = LinearMap.ker (S.connecting m) := by
  ext x
  refine Quotient.inductionOn' x fun z => ?_
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Submodule.Quotient.mk''_eq_mk]
  constructor
  · rintro ⟨y, hy⟩
    refine Quotient.inductionOn' y (fun b hb => ?_) hy
    rw [Submodule.Quotient.mk''_eq_mk, ChainMap.mapH_mk] at hb
    rw [← hb]
    have hb0 : B.d m b.1 = 0 := b.2
    exact S.connecting_mk_eq m (a := 0) (b := b.1) rfl (by simp [hb0, map_zero])
  · intro hker
    obtain ⟨a, b, hb, ha⟩ := S.exists_connecting_witness m z
    rw [S.connecting_mk_eq m hb ha, Submodule.Quotient.mk_eq_zero] at hker
    simp only [boundariesInCycles, Submodule.mem_comap, Submodule.coe_subtype,
      boundaries, LinearMap.mem_range] at hker
    obtain ⟨a', ha'⟩ := hker
    have hb_cyc : b - S.i.f (m + 1) a' ∈ B.cycles (m + 1) := by
      simp only [cycles, LinearMap.mem_ker, map_sub, S.i.comm_apply, ha', ha, sub_self]
    refine ⟨Submodule.Quotient.mk (p := B.boundariesInCycles (m + 1))
        ⟨b - S.i.f (m + 1) a', hb_cyc⟩, ?_⟩
    rw [ChainMap.mapH_mk, Submodule.Quotient.eq]
    simp only [boundariesInCycles, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub]
    have heq : S.p.f (m + 1) (b - S.i.f (m + 1) a') - z.1 = 0 := by
      rw [map_sub, S.p_comp_i_apply, sub_zero, hb, sub_self]
    rw [heq]
    exact Submodule.zero_mem _

/-- Exactness in homology at `A.H m`: `range δ = ker (i_*)`. -/
theorem range_connecting_eq_ker_mapH_i (S : ShortExactChainSeq A B C) (m : ℕ) :
    LinearMap.range (S.connecting m) = LinearMap.ker (S.i.mapH m) := by
  ext x
  refine Quotient.inductionOn' x fun a => ?_
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Submodule.Quotient.mk''_eq_mk,
    ChainMap.mapH_mk, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y, hy⟩
    refine Quotient.inductionOn' y (fun z hz => ?_) hy
    obtain ⟨a₀, b, hb, ha₀⟩ := S.exists_connecting_witness m z
    rw [Submodule.Quotient.mk''_eq_mk, S.connecting_mk_eq m hb ha₀, Submodule.Quotient.eq] at hz
    simp only [boundariesInCycles, Submodule.mem_comap, Submodule.coe_subtype,
      boundaries, LinearMap.mem_range] at hz ⊢
    obtain ⟨a', ha'⟩ := hz
    refine ⟨b - S.i.f (m + 1) a', ?_⟩
    rw [map_sub, S.i.comm_apply, ha', ← ha₀, ← map_sub, Submodule.coe_sub]
    have hsub : a₀.1 - (a₀.1 - a.1) = a.1 := by abel
    rw [hsub]
  · intro hker
    simp only [boundariesInCycles, Submodule.mem_comap, Submodule.coe_subtype,
      boundaries, LinearMap.mem_range] at hker
    obtain ⟨b, hb⟩ := hker
    have hz_cyc : S.p.f (m + 1) b ∈ C.cycles (m + 1) := by
      simp only [cycles, LinearMap.mem_ker, S.p.comm_apply, hb, S.p_comp_i_apply]
    exact ⟨Submodule.Quotient.mk ⟨S.p.f (m + 1) b, hz_cyc⟩,
      S.connecting_mk_eq m rfl hb.symm⟩

/-- Subadditivity of Betti numbers across a short exact sequence:
`C.betti (m + 1) ≤ B.betti (m + 1) + A.betti m`. -/
theorem betti_succ_le_add (S : ShortExactChainSeq A B C) (m : ℕ) :
    C.betti (m + 1) ≤ B.betti (m + 1) + A.betti m := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (S.connecting m)
  rw [← S.range_mapH_p_eq_ker_connecting m] at hrn
  have h1 : Module.finrank 𝕜 (LinearMap.range (S.connecting m)) ≤ A.betti m :=
    Submodule.finrank_le _
  have h2 : Module.finrank 𝕜 (LinearMap.range (S.p.mapH (m + 1))) ≤ B.betti (m + 1) :=
    LinearMap.finrank_range_le _
  change Module.finrank 𝕜 (C.H (m + 1)) ≤ _
  omega

/-- If `B` is acyclic in degrees `m` and `m + 1`, then `C.betti (m + 1) = A.betti m`. -/
theorem betti_succ_eq_of_acyclic_mid (S : ShortExactChainSeq A B C) (m : ℕ)
    (hB₁ : B.betti (m + 1) = 0) (hB₀ : B.betti m = 0) :
    C.betti (m + 1) = A.betti m := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (S.connecting m)
  have hker0 : Module.finrank 𝕜 (LinearMap.ker (S.connecting m)) = 0 := by
    rw [← S.range_mapH_p_eq_ker_connecting m]
    have hle := LinearMap.finrank_range_le (S.p.mapH (m + 1))
    change Module.finrank 𝕜 _ ≤ B.betti (m + 1) at hle
    omega
  have hrange : LinearMap.range (S.connecting m) = ⊤ := by
    rw [S.range_connecting_eq_ker_mapH_i m]
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
    exact (B.betti_eq_zero_iff m).mp hB₀ _
  rw [hrange, finrank_top, hker0, add_zero] at hrn
  exact hrn.symm

/-- If `A` and `C` are acyclic in degree `m`, then `B` is acyclic in degree `m`. -/
theorem betti_eq_zero_of_acyclic_ends (S : ShortExactChainSeq A B C) (m : ℕ)
    (hA : A.betti m = 0) (hC : C.betti m = 0) :
    B.betti m = 0 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (S.p.mapH m)
  rw [← S.range_mapH_i_eq_ker_mapH_p m] at hrn
  have h1 : Module.finrank 𝕜 (LinearMap.range (S.p.mapH m)) ≤ C.betti m :=
    Submodule.finrank_le _
  have h2 : Module.finrank 𝕜 (LinearMap.range (S.i.mapH m)) ≤ A.betti m :=
    LinearMap.finrank_range_le _
  change Module.finrank 𝕜 (B.H m) = 0
  omega

/-- If `i_*` vanishes in degrees `m` and `m + 1`, then
`C.betti (m + 1) = B.betti (m + 1) + A.betti m`. -/
theorem betti_succ_eq_add_of_zero_induced (S : ShortExactChainSeq A B C) (m : ℕ)
    (hi₁ : S.i.mapH (m + 1) = 0) (hi₀ : S.i.mapH m = 0) :
    C.betti (m + 1) = B.betti (m + 1) + A.betti m := by
  have hrnδ := LinearMap.finrank_range_add_finrank_ker (S.connecting m)
  have hrnp := LinearMap.finrank_range_add_finrank_ker (S.p.mapH (m + 1))
  have hkerp : LinearMap.ker (S.p.mapH (m + 1)) = ⊥ := by
    rw [← S.range_mapH_i_eq_ker_mapH_p (m + 1), hi₁, LinearMap.range_zero]
  have hrangeδ : LinearMap.range (S.connecting m) = ⊤ := by
    rw [S.range_connecting_eq_ker_mapH_i m, hi₀, LinearMap.ker_zero]
  rw [hkerp, finrank_bot, add_zero] at hrnp
  rw [hrangeδ, finrank_top, ← S.range_mapH_p_eq_ker_connecting m, hrnp] at hrnδ
  change Module.finrank 𝕜 (C.H (m + 1)) = Module.finrank 𝕜 (B.H (m + 1)) + Module.finrank 𝕜 (A.H m)
  omega

end ShortExactChainSeq

end FiniteChainComplex

end Papers.arxiv_2209_14286
