module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Adriaensen, Simeon Ball, "On additive
   MDS codes with linear projections", arXiv:2209.09767, https://arxiv.org/abs/2209.09767, DOI:
   https://doi.org/10.1016/j.ffa.2023.102255. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Incidence.GeneralizedQuadrangle.Basic
public import PaperLib.LinearAlgebra.Projectivization.PseudoArc
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2209_09767.CodesAndProjSystems
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis

/-!
# Geometry of Additive Codes, Pseudo-Arcs, Spreads, and Generalized Quadrangles

Formalization of Sections 3–4 of Sam Adriaensen and Simeon Ball, *"On additive MDS codes with
linear projections"* (`arXiv:2209.09767`), under standard Lean axioms, building on the
preliminaries and projective `h`-system correspondence in `CodesAndProjSystems`:

1. **Pseudo-arcs, Desarguesian spreads, and projections**: matrix model of Desarguesian spreads,
   equivalence of additive MDS codes with pseudo-arcs, recalls of spread and projection theorems
   from `PaperLib.LinearAlgebra.Projectivization.PseudoArc`, characterization of codes
   equivalent to linear codes via Desarguesian spreads, and compatibility of code projection with
   geometric projection.
2. **Generalized quadrangles and projection bridges**: bridge to
   `Configuration.IsGeneralizedQuadrangle` and geometric-to-coding projection bridges
   (`exists_spread_projSystemProj_of_linear`, `exists_spread_projSystemProjSet_of_linear`).
-/

public section

noncomputable section

namespace Papers.arxiv_2209_09767

/-! ### 1. Pseudo-Arcs, Desarguesian Spreads, and Projections -/

section SpreadAndArcRecalls

/-- The standard Desarguesian spread is a spread of `Module.finrank F E`-dimensional subspaces.
Recalls `Projectivization.isSpread_stdDesarguesianSpread`. -/
theorem isSpread_stdDesarguesianSpread (F E : Type*) [Field F] [Field E] [Algebra F E] (k : ℕ) :
    Projectivization.IsSpread (Module.finrank F E) (stdDesarguesianSpread F E k) :=
  Projectivization.isSpread_stdDesarguesianSpread F E k

/-- Every Desarguesian spread is a spread. Recalls
`Projectivization.IsDesarguesianSpread.isSpread`. -/
theorem IsDesarguesianSpread.isSpread {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {E : Type*} [Field E] [Algebra F E] {k : ℕ} {S : Set (Submodule F V)}
    (hS : IsDesarguesianSpread E k S) :
    Projectivization.IsSpread (Module.finrank F E) S :=
  Projectivization.IsDesarguesianSpread.isSpread hS

/-- Projection of a pseudo-arc of parameter `k ≥ 3` from one of its elements is a pseudo-arc of
parameter `k - 1`. Recalls `Projectivization.IsPseudoArc.proj`. -/
theorem IsPseudoArc.proj {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Fintype ι] {h k : ℕ} {π : ι → Submodule F V}
    (hπ : IsPseudoArc h k π) (hk : 3 ≤ k) (hkn : k ≤ Fintype.card ι) (i : ι) :
    IsPseudoArc h (k - 1) (projSystemProj π i) :=
  Projectivization.IsPseudoArc.proj hπ hk hkn i

/-- Projection of a Desarguesian spread from one of its elements is a Desarguesian spread.
Recalls `Projectivization.IsDesarguesianSpread.proj`. -/
theorem IsDesarguesianSpread.proj {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {E : Type*} [Field E] [Algebra F E] {k : ℕ} {S : Set (Submodule F V)}
    (hS : IsDesarguesianSpread E k S) {U : Submodule F V} (hU : U ∈ S) :
    IsDesarguesianSpread E (k - 1) ((Submodule.map U.mkQ) '' (S \ {U})) :=
  Projectivization.IsDesarguesianSpread.proj hS hU

end SpreadAndArcRecalls

section PseudoArcsAndSpreads

variable {F E ι : Type*} [Field F] [Field E] [Algebra F E]

private def dotFunctional {m : ℕ} (a : Fin m → F) : Module.Dual F (Fin m → F) where
  toFun v := dotProduct a v
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

private theorem dual_eq_dotFunctional {m : ℕ} (f : Module.Dual F (Fin m → F)) :
    f = dotFunctional (fun r ↦ f (Pi.single r 1)) := LinearMap.ext fun v ↦ by
  have hv : v = ∑ r : Fin m, v r • Pi.single r (1 : F) :=
    funext fun s ↦ by simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul, dotFunctional, LinearMap.coe_mk, AddHom.coe_mk, dotProduct]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

private theorem exists_dotFunctional_ne_zero_of_ne_top {m : ℕ}
    {U : Submodule F (Fin m → F)} (hU : U ≠ ⊤) :
    ∃ a : Fin m → F, a ≠ 0 ∧ U ≤ LinearMap.ker (dotFunctional a) := by
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl U
  have hlt : Module.finrank F U < Module.finrank F (Fin m → F) := by
    simpa [finrank_top] using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hU)
  have hKne : K ≠ ⊥ := fun h0 ↦ by
    have := Submodule.finrank_add_eq_of_isCompl hK; rw [h0, finrank_bot] at this; omega
  obtain ⟨v₀, hv₀K, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
  have hv₀U : v₀ ∉ U := fun h ↦ hv₀ne (Submodule.disjoint_def.mp hK.disjoint v₀ h hv₀K)
  obtain ⟨f, hfv₀, hfU⟩ := Submodule.exists_le_ker_of_notMem hv₀U
  let a : Fin m → F := fun r ↦ f (Pi.single r 1)
  have hf_eq : f = dotFunctional a := dual_eq_dotFunctional f
  refine ⟨a, fun ha0 ↦ hfv₀ ?_, hf_eq ▸ hfU⟩; rw [hf_eq, ha0]; exact zero_dotProduct v₀

private theorem codeword_apply_eq_zero_iff {m h : ℕ} {C : Submodule F (ι → E)}
    (bC : Module.Basis (Fin m) F C) (bE : Module.Basis (Fin h) F E)
    (a : Fin m → F) (j : ι) :
    (∑ r : Fin m, a r • (bC r).1) j = 0 ↔
      associatedProjSystem bC bE j ≤ LinearMap.ker (dotFunctional a) := by
  have hcoord : (∑ r : Fin m, a r • (bC r).1) j =
      ∑ c : Fin h, Matrix.vecMul a (coordSubMatrix bC bE j) c • bE c := by
    rw [Finset.sum_apply]
    calc
      ∑ r : Fin m, (a r • (bC r).1) j
          = ∑ r : Fin m, ∑ c : Fin h, (a r * bE.repr ((bC r).1 j) c) • bE c := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Pi.smul_apply]; conv_lhs => rhs; rw [← bE.sum_repr ((bC r).1 j)]
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun c _ ↦ smul_smul _ _ _
      _ = ∑ c : Fin h, Matrix.vecMul a (coordSubMatrix bC bE j) c • bE c := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← Finset.sum_smul]; congr 1
        simp [Matrix.vecMul, dotProduct, coordSubMatrix_apply]
  have hzero : (∑ c : Fin h, Matrix.vecMul a (coordSubMatrix bC bE j) c • bE c = 0) ↔
      ∀ c, Matrix.vecMul a (coordSubMatrix bC bE j) c = 0 :=
    ⟨Fintype.linearIndependent_iff.mp bE.linearIndependent _,
      fun h ↦ Finset.sum_eq_zero fun c _ ↦ by rw [h c, zero_smul]⟩
  rw [hcoord, hzero]; constructor
  · intro h0 v hv; obtain ⟨w, rfl⟩ := mem_associatedProjSystem.mp hv
    change dotProduct a ((coordSubMatrix bC bE j).mulVec w) = 0
    rw [Matrix.dotProduct_mulVec]; exact Finset.sum_eq_zero fun c _ ↦ by rw [h0 c, zero_mul]
  · intro hle c; have hker := hle (mem_associatedProjSystem.mpr ⟨Pi.single c 1, rfl⟩)
    change dotProduct a ((coordSubMatrix bC bE j).mulVec (Pi.single c 1)) = 0 at hker
    rwa [Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at hker

/-- Ring homomorphism representing multiplication by `α : E` as an `h × h` matrix over `F` in the
basis `bE : Module.Basis (Fin h) F E`. -/
def mulMatrix {h : ℕ} (bE : Module.Basis (Fin h) F E) : E →+* Matrix (Fin h) (Fin h) F where
  toFun α := LinearMap.toMatrix bE bE (Algebra.lmul F E α)
  map_one' := by
    rw [show Algebra.lmul F E (1 : E) = LinearMap.id from LinearMap.ext one_mul,
      LinearMap.toMatrix_id]
  map_mul' α β := by
    rw [show Algebra.lmul F E (α * β) = (Algebra.lmul F E α).comp (Algebra.lmul F E β) from
      LinearMap.ext fun x ↦ mul_assoc α β x, LinearMap.toMatrix_comp bE bE bE]
  map_zero' := by
    rw [show Algebra.lmul F E (0 : E) = 0 from LinearMap.ext zero_mul, map_zero]
  map_add' α β := by
    rw [show Algebra.lmul F E (α + β) = Algebra.lmul F E α + Algebra.lmul F E β from
      LinearMap.ext fun x ↦ add_mul α β x, map_add]

/-- Action of `mulMatrix bE α` on coordinate vectors in `bE`. -/
theorem mulMatrix_mulVec {h : ℕ} (bE : Module.Basis (Fin h) F E) (α x : E) :
    (mulMatrix bE α).mulVec (bE.equivFun x) = bE.equivFun (α * x) := by
  change (LinearMap.toMatrix bE bE (Algebra.lmul F E α)).mulVec (bE.repr x) = _
  rw [LinearMap.toMatrix_mulVec_repr]; rfl

/-- Canonical `F`-linear coordinate isomorphism `(Fin k → E) ≃ₗ[F] (Fin (k * h) → F)` induced by
an `F`-basis `bE` of `E`. -/
def coordEquivFin {h : ℕ} (bE : Module.Basis (Fin h) F E) (k : ℕ) :
    (Fin k → E) ≃ₗ[F] (Fin (k * h) → F) :=
  ((LinearEquiv.piCongrRight fun _ : Fin k ↦ bE.equivFun).trans
    (LinearEquiv.curry F F (Fin k) (Fin h)).symm).trans
    (LinearEquiv.funCongrLeft F F finProdFinEquiv.symm)

/-- Stacked block multiplication matrix associated to `v : Fin k → E` in the basis `bE`. -/
def blockMulMatrix {k h : ℕ} (bE : Module.Basis (Fin h) F E) (v : Fin k → E) :
    Matrix (Fin (k * h)) (Fin h) F :=
  fun r d ↦ mulMatrix bE (v (finProdFinEquiv.symm r).1) (finProdFinEquiv.symm r).2 d

/-- Algebraic matrix characterization of `stdDesarguesianSpread`: under `coordEquivFin bE k`,
each spread element `E ∙ v` maps to the column space of `blockMulMatrix bE v`. -/
theorem map_coordEquivFin_span_eq_range_blockMulMatrix {k h : ℕ}
    (bE : Module.Basis (Fin h) F E) (v : Fin k → E) :
    ((Submodule.span E {v}).restrictScalars F).map (coordEquivFin bE k).toLinearMap =
      LinearMap.range (blockMulMatrix bE v).mulVecLin := by
  ext y
  simp only [Submodule.mem_map, Submodule.restrictScalars_mem, Submodule.mem_span_singleton,
    LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨α, rfl⟩, rfl⟩
    refine ⟨bE.equivFun α, funext fun r ↦ ?_⟩
    set p := finProdFinEquiv.symm r
    simpa [blockMulMatrix, coordEquivFin, Matrix.mulVec, dotProduct, mul_comm, p] using
      congr_fun (mulMatrix_mulVec bE (v p.1) α) p.2
  · rintro ⟨w, rfl⟩
    let α : E := bE.equivFun.symm w
    refine ⟨α • v, ⟨α, rfl⟩, funext fun r ↦ ?_⟩
    set p := finProdFinEquiv.symm r
    have hmul := congr_fun (mulMatrix_mulVec bE (v p.1) α) p.2
    rw [bE.equivFun.apply_symm_apply w] at hmul
    simpa [blockMulMatrix, coordEquivFin, Matrix.mulVec, dotProduct, mul_comm, p] using hmul.symm

/-- `PGL`-equivalence preserves containment in a Desarguesian spread. -/
theorem IsPGLEquivalent.exists_isDesarguesianSpread_of_subset {V W κ : Type*}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {π : ι → Submodule F V} {ρ : κ → Submodule F W} {k : ℕ}
    (hpgl : IsPGLEquivalent π ρ)
    (hS : ∃ S : Set (Submodule F V), IsDesarguesianSpread E k S ∧ Set.range π ⊆ S) :
    ∃ S' : Set (Submodule F W), IsDesarguesianSpread E k S' ∧ Set.range ρ ⊆ S' := by
  obtain ⟨e, σ, hmap⟩ := isPGLEquivalent_iff.mp hpgl
  obtain ⟨S, hS_des, hsub⟩ := hS
  obtain ⟨e₀, rfl⟩ := (isDesarguesianSpread_iff E).mp hS_des
  refine ⟨(Submodule.map (e₀.trans e).toLinearMap) '' stdDesarguesianSpread F E k,
    (isDesarguesianSpread_iff E).mpr ⟨e₀.trans e, rfl⟩, ?_⟩
  rintro U ⟨j, rfl⟩
  obtain ⟨T, hT, hTe⟩ := hsub ⟨σ j, rfl⟩
  exact ⟨T, hT, by rw [← hmap j, ← hTe, ← Submodule.map_comp]; rfl⟩

variable [FiniteDimensional F E]

private theorem finrank_iSup_le_sum {V α : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (s : Finset α) (f : α → Submodule F V) :
    Module.finrank F (⨆ i ∈ s, f i : Submodule F V) ≤ ∑ i ∈ s, Module.finrank F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (f a) (⨆ i ∈ t, f i)
    omega

/-- An `F`-linear code of dimension `k * h` is additive MDS iff every `k` subspaces of its
associated projective `h`-system span the ambient space. -/
theorem isAdditiveMDS_iff_forall_iSup_eq_top [Fintype ι] [DecidableEq E] {k h : ℕ}
    {C : Submodule F (ι → E)} (bC : Module.Basis (Fin (k * h)) F C)
    (bE : Module.Basis (Fin h) F E) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card ι) :
    IsAdditiveMDS C k ↔
      ∀ s : Finset ι, s.card = k → (⨆ j ∈ s, associatedProjSystem bC bE j) = ⊤ := by
  classical
  have hh : h = Module.finrank F E :=
    (Fintype.card_fin h).symm.trans (Module.finrank_eq_card_basis bE).symm
  have hdim : Module.finrank F C = k * Module.finrank F E := by
    rw [Module.finrank_eq_card_basis bC, Fintype.card_fin, hh]
  rw [isAdditiveMDS_iff_forall_hammingNorm_ge hk hkn]
  constructor
  · rintro ⟨-, hwt⟩ s hs
    by_contra hne
    obtain ⟨a, ha0, hker⟩ := exists_dotFunctional_ne_zero_of_ne_top hne
    let x : ι → E := ∑ r : Fin (k * h), a r • (bC r).1
    have hxC : x ∈ C := C.sum_mem fun r _ ↦ C.smul_mem _ (bC r).2
    have hx0 : x ≠ 0 := fun h ↦ ha0 (funext (Fintype.linearIndependent_iff.mp bC.linearIndependent
      a (Subtype.ext (by rw [Submodule.coe_sum]; simpa [x] using h))))
    have hsub : Finset.univ.filter (fun j : ι ↦ x j ≠ 0) ⊆ sᶜ := fun j hj ↦
      Finset.mem_compl.mpr fun hjs ↦ (Finset.mem_filter.mp hj).2 <|
        (codeword_apply_eq_zero_iff bC bE a j).mpr
          ((le_biSup (associatedProjSystem bC bE) hjs).trans hker)
    have hle : hammingNorm x ≤ sᶜ.card := Finset.card_le_card hsub
    rw [Finset.card_compl, hs] at hle
    have := hwt x hxC hx0; omega
  · intro hspan
    refine ⟨hdim, fun x hxC hx0 ↦ by_contra fun hlt ↦ ?_⟩
    push Not at hlt
    let a : Fin (k * h) → F := fun r ↦ bC.repr ⟨x, hxC⟩ r
    have hx_eq : x = ∑ r : Fin (k * h), a r • (bC r).1 := by
      have := congr_arg Subtype.val (bC.sum_repr ⟨x, hxC⟩).symm
      rw [Submodule.coe_sum] at this; simpa [a] using this
    have ha0 : a ≠ 0 := fun h ↦ hx0 (by rw [hx_eq, h]; simp)
    set z : Finset ι := Finset.univ.filter (fun j ↦ x j = 0)
    have hzc : z.card = Fintype.card ι - hammingNorm x := by
      have hcompl : z = (Finset.univ.filter (fun j ↦ x j ≠ 0))ᶜ := by ext j; simp [z]
      rw [hcompl, Finset.card_compl]; rfl
    obtain ⟨s, hsz, hsc⟩ := Finset.exists_subset_card_eq (by omega : k ≤ z.card)
    have hker : (⨆ j ∈ s, associatedProjSystem bC bE j) ≤ LinearMap.ker (dotFunctional a) :=
      iSup₂_le fun j hjs ↦ (codeword_apply_eq_zero_iff bC bE a j).mp
        (hx_eq ▸ (Finset.mem_filter.mp (hsz hjs)).2)
    rw [hspan s hsc, top_le_iff] at hker
    apply ha0; ext r
    have := LinearMap.mem_ker.mp (show Pi.single r (1 : F) ∈ LinearMap.ker (dotFunctional a) by
      rw [hker]; trivial)
    change dotProduct a (Pi.single r 1) = 0 at this
    simpa [dotProduct_single] using this

/-- An `F`-linear code of dimension `k * h` (`2 ≤ k ≤ Fintype.card ι`) is additive MDS if and
only if its associated projective `h`-system is a pseudo-arc. -/
theorem isAdditiveMDS_iff_isPseudoArc [Fintype ι] [DecidableEq E] {k h : ℕ}
    {C : Submodule F (ι → E)} (bC : Module.Basis (Fin (k * h)) F C)
    (bE : Module.Basis (Fin h) F E) (hk : 2 ≤ k) (hkn : k ≤ Fintype.card ι) :
    IsAdditiveMDS C k ↔ IsPseudoArc h k (associatedProjSystem bC bE) := by
  classical
  have hh_pos : 0 < h := by
    rw [(Fintype.card_fin h).symm.trans (Module.finrank_eq_card_basis bE).symm]
    exact Module.finrank_pos
  rw [isAdditiveMDS_iff_forall_iSup_eq_top bC bE (by omega) hkn, isPseudoArc_iff]
  constructor
  · intro hspan
    have hle : ∀ j, Module.finrank F (associatedProjSystem bC bE j) ≤ h := fun j ↦ by
      rw [associatedProjSystem_def]
      exact (LinearMap.finrank_range_le _).trans (by rw [Module.finrank_fin_fun])
    refine ⟨Module.finrank_fin_fun F, fun j ↦ ?_, ?_, hspan⟩
    · obtain ⟨s, hjs, hsc⟩ := Finset.exists_superset_card_eq
        (s := ({j} : Finset ι)) (by simp; omega) hkn
      have h1 : k * h = Module.finrank F (⨆ l ∈ s, associatedProjSystem bC bE l :
          Submodule F (Fin (k * h) → F)) := by
        rw [hspan s hsc, finrank_top, Module.finrank_fin_fun]
      have h2 := finrank_iSup_le_sum s (associatedProjSystem bC bE)
      have h3 : ∑ l ∈ s, Module.finrank F (associatedProjSystem bC bE l) ≤ ∑ _l ∈ s, h :=
        Finset.sum_le_sum fun l _ ↦ hle l
      have h4 : ∑ _l ∈ s, h = k * h := by rw [Finset.sum_const, hsc, smul_eq_mul]
      exact (Finset.sum_eq_sum_iff_of_le (fun l _ ↦ hle l)).mp (by omega) j
        (hjs (Finset.mem_singleton_self j))
    · intro i j hij; by_contra hne
      obtain ⟨s, hs_sub, hsc⟩ := Finset.exists_superset_card_eq
        (s := ({i, j} : Finset ι)) (by rw [Finset.card_pair hne]; exact hk) hkn
      have hi : i ∈ s := hs_sub (by simp); have hj : j ∈ s := hs_sub (by simp)
      have hsup_eq : (⨆ l ∈ s, associatedProjSystem bC bE l) =
          (⨆ l ∈ s.erase j, associatedProjSystem bC bE l) :=
        le_antisymm (iSup₂_le fun l hl ↦ by
          by_cases hlj : l = j
          · rw [hlj, ← hij]
            exact le_biSup (associatedProjSystem bC bE) (Finset.mem_erase.mpr ⟨hne, hi⟩)
          · exact le_biSup (associatedProjSystem bC bE) (Finset.mem_erase.mpr ⟨hlj, hl⟩))
          (iSup₂_le fun l hl ↦ le_biSup (associatedProjSystem bC bE) (Finset.mem_of_mem_erase hl))
      have h1 : k * h = Module.finrank F (⨆ l ∈ s.erase j, associatedProjSystem bC bE l :
          Submodule F (Fin (k * h) → F)) := by
        rw [← hsup_eq, hspan s hsc, finrank_top, Module.finrank_fin_fun]
      have h2 := (finrank_iSup_le_sum (s.erase j) (associatedProjSystem bC bE)).trans
        (Finset.sum_le_sum fun l _ ↦ hle l)
      rw [Finset.sum_const, Finset.card_erase_of_mem hj, hsc, smul_eq_mul] at h2
      have : (k - 1) * h < k * h := Nat.mul_lt_mul_of_pos_right (by omega) hh_pos
      omega
  · rintro ⟨-, -, -, hspan⟩; exact hspan

private def dualSpreadEquiv {k h : ℕ} (bE : Module.Basis (Fin h) F E)
    (η : Module.Dual F E) (hη : η ≠ 0) :
    (Fin k → E) ≃ₗ[F] (Fin (k * h) → F) := by
  let L : (Fin k → E) →ₗ[F] (Fin (k * h) → F) :=
    { toFun := fun w r ↦ η (bE (finProdFinEquiv.symm r).2 * w (finProdFinEquiv.symm r).1)
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add]
      map_smul' := fun c w ↦ funext fun r ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply]; rw [mul_smul_comm, map_smul] }
  have hL_inj : Function.Injective L := (injective_iff_map_eq_zero _).mpr fun w hw ↦
    funext fun i ↦ by_contra fun hwi ↦ hη <| LinearMap.ext fun y ↦ by
      have hxy : w i * ((w i)⁻¹ * y) = y := by rw [← mul_assoc, mul_inv_cancel₀ hwi, one_mul]
      rw [← hxy, ← bE.sum_repr ((w i)⁻¹ * y), Finset.mul_sum, map_sum]
      exact Finset.sum_eq_zero fun c _ ↦ by
        rw [mul_smul_comm, map_smul]
        have hc := congr_fun hw (finProdFinEquiv (i, c))
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, Pi.zero_apply] at hc
        rw [mul_comm (w i) (bE c), hc, smul_zero]
  have hfin : Module.finrank F (Fin k → E) = Module.finrank F (Fin (k * h) → F) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Fintype.card_fin, Module.finrank_fin_fun, Module.finrank_eq_card_basis bE, Fintype.card_fin]
  exact LinearEquiv.ofBijective L
    ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hL_inj⟩

/-- Build an `F`-basis of `D.restrictScalars F` from an `E`-basis `bDE` of `D` and an `F`-basis
`bE` of `E`. -/
private def restrictScalarsBasis {k h : ℕ} {D : TauCeti.LinearCode E ι}
    (bDE : Module.Basis (Fin k) E D) (bE : Module.Basis (Fin h) F E) :
    Module.Basis (Fin (k * h)) F (D.restrictScalars F) :=
  (Pi.basisFun F (Fin (k * h))).map
    ((coordEquivFin bE k).symm.trans (bDE.equivFun.symm.restrictScalars F))

omit [FiniteDimensional F E] in
private theorem restrictScalarsBasis_apply {k h : ℕ} {D : TauCeti.LinearCode E ι}
    (bDE : Module.Basis (Fin k) E D) (bE : Module.Basis (Fin h) F E)
    (r : Fin (k * h)) (j : ι) :
    (restrictScalarsBasis bDE bE r).1 j =
      bE (finProdFinEquiv.symm r).2 * (bDE (finProdFinEquiv.symm r).1).1 j := by
  set p := finProdFinEquiv.symm r
  have hsingle : (coordEquivFin bE k).symm (Pi.single r (1 : F)) = Pi.single p.1 (bE p.2) := by
    apply (coordEquivFin bE k).injective
    rw [LinearEquiv.apply_symm_apply]; ext s
    change (Pi.single r (1 : F) : Fin (k * h) → F) s =
      bE.equivFun ((Pi.single p.1 (bE p.2) : Fin k → E) (finProdFinEquiv.symm s).1)
        (finProdFinEquiv.symm s).2
    by_cases hs : s = r
    · subst hs; simp [p]
    · rw [Pi.single_eq_of_ne hs]
      have hne : finProdFinEquiv.symm s ≠ p := fun h ↦ hs (finProdFinEquiv.symm.injective h)
      by_cases h1 : (finProdFinEquiv.symm s).1 = p.1
      · have h2 : (finProdFinEquiv.symm s).2 ≠ p.2 := fun h2 ↦ hne (Prod.ext h1 h2)
        rw [h1, Pi.single_eq_same, Module.Basis.equivFun_self]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h.symm h2).symm
      · rw [Pi.single_eq_of_ne h1, map_zero, Pi.zero_apply]
  have hval : bDE.equivFun.symm (Pi.single p.1 (bE p.2)) = bE p.2 • bDE p.1 := by
    apply bDE.equivFun.injective; ext t
    rw [LinearEquiv.apply_symm_apply, map_smul, Pi.smul_apply, Module.Basis.equivFun_self]
    by_cases ht : t = p.1
    · subst ht; simp
    · simp [ht, Ne.symm ht]
  simp only [restrictScalarsBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change (bDE.equivFun.symm ((coordEquivFin bE k).symm (Pi.single r (1 : F)))).1 j = _
  rw [hsingle, hval]; rfl

private theorem associatedProjSystem_restrictScalarsBasis {k h : ℕ} {D : TauCeti.LinearCode E ι}
    (bDE : Module.Basis (Fin k) E D) (bE : Module.Basis (Fin h) F E)
    (η : Module.Dual F E) (hη : η ≠ 0)
    (hΦ : ∀ φ : Module.Dual F E, ∃ α : E, ∀ x : E, η (α * x) = φ x) (j : ι) :
    associatedProjSystem (restrictScalarsBasis bDE bE) bE j =
      ((Submodule.span E {fun i : Fin k ↦ (bDE i).1 j}).restrictScalars F).map
        (dualSpreadEquiv bE η hη).toLinearMap := by
  let v : Fin k → E := fun i ↦ (bDE i).1 j
  rw [associatedProjSystem_eq_codeProjSystem]; ext u
  simp only [mem_codeProjSystem, Submodule.mem_map, Submodule.restrictScalars_mem,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨φ, rfl⟩
    obtain ⟨α, hα⟩ := hΦ φ
    refine ⟨α • v, ⟨α, rfl⟩, funext fun r ↦ ?_⟩
    change η (bE (finProdFinEquiv.symm r).2 * (α * v (finProdFinEquiv.symm r).1)) =
      φ ((restrictScalarsBasis bDE bE r).1 j)
    rw [restrictScalarsBasis_apply bDE bE r j, ← hα]; congr 1; ring
  · rintro ⟨_, ⟨α, rfl⟩, rfl⟩
    refine ⟨{ toFun := fun x ↦ η (α * x)
              map_add' := fun _ _ ↦ by simp [mul_add]
              map_smul' := fun c x ↦ by
                simp only [RingHom.id_apply]; rw [mul_smul_comm, map_smul] }, funext fun r ↦ ?_⟩
    change η (α * (restrictScalarsBasis bDE bE r).1 j) =
      η (bE (finProdFinEquiv.symm r).2 * (α * v (finProdFinEquiv.symm r).1))
    rw [restrictScalarsBasis_apply bDE bE r j]; congr 1; ring

/-- Characterization of codes equivalent to linear codes via containment of their associated
projective `h`-system in a Desarguesian spread. -/
theorem isEquivalentToLinear_iff_subset_desarguesianSpread {k h : ℕ}
    {C : Submodule F (ι → E)} (bC : Module.Basis (Fin (k * h)) F C)
    (bE : Module.Basis (Fin h) F E) (hne : ∀ j : ι, ∃ x ∈ C, x j ≠ 0) :
    IsEquivalentToLinear C ↔
      ∃ S : Set (Submodule F (Fin (k * h) → F)),
        IsDesarguesianSpread E k S ∧ Set.range (associatedProjSystem bC bE) ⊆ S := by
  have hh_pos : 0 < h := by
    rw [(Fintype.card_fin h).symm.trans (Module.finrank_eq_card_basis bE).symm]
    exact Module.finrank_pos
  let η : Module.Dual F E := bE.dualBasis ⟨0, hh_pos⟩
  have hη : η ≠ 0 := fun h0 ↦ by
    have := congr_fun (congr_arg DFunLike.coe h0) (bE ⟨0, hh_pos⟩); simp [η] at this
  have hΦ : ∀ φ : Module.Dual F E, ∃ α : E, ∀ x : E, η (α * x) = φ x := by
    let Φ : E →ₗ[F] Module.Dual F E :=
      { toFun := fun α ↦
          { toFun := fun x ↦ η (α * x)
            map_add' := fun _ _ ↦ by simp [mul_add]
            map_smul' := fun c x ↦ by
              simp only [RingHom.id_apply]; rw [mul_smul_comm, map_smul] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul]
        map_smul' := fun c α ↦ LinearMap.ext fun x ↦ by
          change η ((c • α) * x) = c * η (α * x)
          rw [smul_mul_assoc, map_smul, smul_eq_mul] }
    have hΦ_inj : Function.Injective Φ := (injective_iff_map_eq_zero _).mpr fun α hα ↦
      by_contra fun hα0 ↦ hη <| LinearMap.ext fun y ↦ by
        simpa [Φ, ← mul_assoc, mul_inv_cancel₀ hα0] using
          congr_fun (congr_arg DFunLike.coe hα) (α⁻¹ * y)
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := F) (V := E)).symm).mp hΦ_inj
    intro φ; obtain ⟨α, hα⟩ := hsurj φ
    exact ⟨α, fun x ↦ congr_fun (congr_arg DFunLike.coe hα) x⟩
  let e₀ := dualSpreadEquiv (k := k) bE η hη
  constructor
  · intro hlin
    obtain ⟨D, hCD⟩ := isEquivalentToLinear_iff.mp hlin
    obtain ⟨σ, φ, hmap⟩ := isFqEquivalent_iff.mp hCD
    have hfinC : Module.Finite F C := Module.Finite.of_basis bC
    have hfinDF : Module.Finite F (D.restrictScalars F) :=
      Module.Finite.equiv (((coordMap σ φ).submoduleMap C).trans (LinearEquiv.ofEq _ _ hmap))
    let eD : D.restrictScalars F ≃ₗ[F] D :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hfinD : Module.Finite F D := Module.Finite.equiv eD
    have hfinDE : Module.Finite E D := Module.Finite.of_restrictScalars_finite F E D
    have hdimD_E : Module.finrank E D = k := by
      have hmul : Module.finrank F E * Module.finrank E D =
          Module.finrank F (D.restrictScalars F) := by
        rw [Module.finrank_mul_finrank F E D]; exact eD.finrank_eq.symm
      rw [← hCD.finrank_eq, Module.finrank_eq_card_basis bC, Module.finrank_eq_card_basis bE,
        Fintype.card_fin, Fintype.card_fin] at hmul
      exact Nat.eq_of_mul_eq_mul_left hh_pos (hmul.trans (mul_comm k h))
    let bDE : Module.Basis (Fin k) E D := Module.finBasisOfFinrankEq E D hdimD_E
    let bDF := restrictScalarsBasis bDE bE
    have hDne : ∀ j : ι, ∃ y ∈ D, y j ≠ 0 := fun j ↦ by
      obtain ⟨x, hxC, hxj⟩ := hne (σ j)
      have hmem : coordMap σ φ x ∈ D.restrictScalars F := hmap ▸ Submodule.mem_map_of_mem hxC
      exact ⟨coordMap σ φ x, hmem,
        fun h0 ↦ hxj ((φ j).injective (by simpa [coordMap_apply] using h0))⟩
    have hD_in : Set.range (associatedProjSystem bDF bE) ⊆
        (Submodule.map e₀.toLinearMap) '' stdDesarguesianSpread F E k := by
      rintro U ⟨j, rfl⟩
      let v : Fin k → E := fun i ↦ (bDE i).1 j
      have hv0 : v ≠ 0 := fun hv0 ↦ by
        obtain ⟨y, hyD, hyj⟩ := hDne j
        have hy : y = ∑ i : Fin k, bDE.repr ⟨y, hyD⟩ i • (bDE i).1 := by
          have := congr_arg Subtype.val (bDE.sum_repr ⟨y, hyD⟩).symm
          rw [Submodule.coe_sum] at this; simpa using this
        apply hyj; rw [hy, Finset.sum_apply]
        exact Finset.sum_eq_zero fun i _ ↦ by
          have hvi : (bDE i).1 j = 0 := congr_fun hv0 i
          simp [Pi.smul_apply, hvi]
      exact ⟨(Submodule.span E {v}).restrictScalars F,
        mem_stdDesarguesianSpread.mpr ⟨v, hv0, rfl⟩,
        (associatedProjSystem_restrictScalarsBasis bDE bE η hη hΦ j).symm⟩
    obtain ⟨e, τ, hmap'⟩ := isPGLEquivalent_iff.mp
      ((isFqEquivalent_iff_associatedProjSystem_pglEquivalent bC bDF bE).mp hCD)
    have hpgl_symm : IsPGLEquivalent (associatedProjSystem bDF bE) (associatedProjSystem bC bE) :=
      isPGLEquivalent_iff.mpr ⟨e.symm, τ.symm, fun j ↦ by
        rw [← hmap' (τ.symm j), Equiv.apply_symm_apply, ← Submodule.map_comp,
          show e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id from
            LinearMap.ext e.symm_apply_apply, Submodule.map_id]⟩
    exact hpgl_symm.exists_isDesarguesianSpread_of_subset
      ⟨(Submodule.map e₀.toLinearMap) '' stdDesarguesianSpread F E k,
        (isDesarguesianSpread_iff E).mpr ⟨e₀, rfl⟩, hD_in⟩
  · rintro ⟨S, hS_des, hsub⟩
    obtain ⟨e₁, rfl⟩ := (isDesarguesianSpread_iff E).mp hS_des
    have hv_ex : ∀ j : ι, ∃ v : Fin k → E, v ≠ 0 ∧
        associatedProjSystem bC bE j =
          ((Submodule.span E {v}).restrictScalars F).map e₁.toLinearMap := fun j ↦ by
      obtain ⟨T, hT, hTe⟩ := hsub ⟨j, rfl⟩
      obtain ⟨v, hv, rfl⟩ := mem_stdDesarguesianSpread.mp hT
      exact ⟨v, hv, hTe.symm⟩
    choose v hv0 hv_eq using hv_ex
    let encE : (Fin k → E) →ₗ[E] (ι → E) :=
      { toFun := fun u j ↦ ∑ i : Fin k, u i * v j i
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_assoc, Finset.mul_sum] }
    have hencE_inj : Function.Injective encE := (injective_iff_map_eq_zero _).mpr fun u hu ↦ by
      let f : Module.Dual F (Fin (k * h) → F) :=
        { toFun := fun y ↦ η (∑ i : Fin k, u i * e₁.symm y i)
          map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c y ↦ by
            simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
            have h1 : ∑ i : Fin k, u i * (c • e₁.symm y i) =
                c • ∑ i : Fin k, u i * e₁.symm y i := by
              rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_smul_comm c _ _
            rw [h1, map_smul] }
      have hker : (⨆ j : ι, associatedProjSystem bC bE j) ≤ LinearMap.ker f := iSup_le fun j ↦ by
        rw [hv_eq j]; rintro _ ⟨w, hw, rfl⟩
        obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hw
        change η (∑ i : Fin k, u i * e₁.symm (e₁ (α • v j)) i) = 0
        rw [LinearEquiv.symm_apply_apply]
        have hsum : ∑ i : Fin k, u i * (α • v j) i = α * (∑ i : Fin k, u i * v j i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]; ring
        have hj : ∑ i : Fin k, u i * v j i = 0 := congr_fun hu j
        rw [hsum, hj, mul_zero, map_zero]
      rw [iSup_associatedProjSystem_eq_top bC bE, top_le_iff] at hker
      ext i; by_contra hui; apply hη; ext y
      have := LinearMap.mem_ker.mp (show e₁ (Pi.single i ((u i)⁻¹ * y)) ∈ LinearMap.ker f by
        rw [hker]; trivial)
      change η (∑ l : Fin k, u l * e₁.symm (e₁ (Pi.single i ((u i)⁻¹ * y))) l) = 0 at this
      rw [LinearEquiv.symm_apply_apply] at this
      have hsing : ∑ l : Fin k, u l * (Pi.single i ((u i)⁻¹ * y) : Fin k → E) l = y := by
        rw [Finset.sum_eq_single i]
        · rw [Pi.single_eq_same, ← mul_assoc, mul_inv_cancel₀ hui, one_mul]
        · intro l _ hli; rw [Pi.single_eq_of_ne hli, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rwa [hsing] at this
    let D : TauCeti.LinearCode E ι := LinearMap.range encE
    let bDE : Module.Basis (Fin k) E D :=
      (Pi.basisFun E (Fin k)).map (LinearEquiv.ofInjective encE hencE_inj)
    let bDF := restrictScalarsBasis bDE bE
    have hb_val : ∀ (j : ι) (i : Fin k), (bDE i).1 j = v j i := fun j i ↦ by
      simp only [bDE, Module.Basis.map_apply, Pi.basisFun_apply]
      change ∑ l : Fin k, (Pi.single i (1 : E) : Fin k → E) l * v j l = v j i
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli; simp [Pi.single_eq_of_ne hli]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact isEquivalentToLinear_iff.mpr
      ⟨D, (isFqEquivalent_iff_associatedProjSystem_pglEquivalent bC bDF bE).mpr <|
        isPGLEquivalent_iff.mpr ⟨e₁.symm.trans e₀, Equiv.refl ι, fun j ↦ by
          rw [Equiv.refl_apply, hv_eq j, associatedProjSystem_restrictScalarsBasis bDE bE η hη hΦ j,
            show (fun i : Fin k ↦ (bDE i).1 j) = v j from funext (hb_val j), ← Submodule.map_comp]
          congr 1; exact LinearMap.ext fun x ↦ by simp [e₀]⟩⟩

end PseudoArcsAndSpreads

section CodeProjectionCorrespondence

variable {F E ι : Type*} [Field F] [Field E] [Algebra F E]

/-- The projective `h`-system associated to the projection `codeProjSet C A` is `PGL`-equivalent
to the geometric projection `projSystemProjSet (associatedProjSystem bC bE) A`. -/
theorem associatedProjSystem_codeProjSet_pglEquivalent {m m' h : ℕ}
    {C : Submodule F (ι → E)} (A : Set ι)
    (bC : Module.Basis (Fin m) F C) (bE : Module.Basis (Fin h) F E)
    (bP : Module.Basis (Fin m') F (codeProjSet C A)) :
    IsPGLEquivalent (associatedProjSystem bP bE)
      (projSystemProjSet (associatedProjSystem bC bE) A) := by
  set U : Submodule F (Fin m → F) := ⨆ i ∈ A, associatedProjSystem bC bE i
  set Q := (Fin m → F) ⧸ U
  let coeffOf : Module.Dual F Q → Fin m → F := fun g r ↦ (g.comp U.mkQ) (Pi.single r 1)
  have hvanish : ∀ (g : Module.Dual F Q) (i : ι), i ∈ A →
      (∑ r : Fin m, coeffOf g r • (bC r).1) i = 0 := fun g i hi ↦ by
    rw [codeword_apply_eq_zero_iff bC bE (coeffOf g) i, ← dual_eq_dotFunctional (g.comp U.mkQ)]
    intro v hv
    change g (Submodule.Quotient.mk v) = 0
    rw [(Submodule.Quotient.mk_eq_zero U).mpr (le_biSup (associatedProjSystem bC bE) hi hv),
      map_zero]
  let θ : Module.Dual F Q →ₗ[F] codeProjSet C A :=
    { toFun := fun g ↦
        ⟨fun j ↦ (∑ r : Fin m, coeffOf g r • (bC r).1) j.1, mem_codeProjSet.mpr
          ⟨∑ r : Fin m, coeffOf g r • (bC r).1, C.sum_mem fun r _ ↦ C.smul_mem _ (bC r).2,
            hvanish g, fun _ ↦ rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ by
        simp [coeffOf, add_smul, Finset.sum_add_distrib])
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ by
        simp [coeffOf, mul_smul, Finset.smul_sum]) }
  have hθ_bij : Function.Bijective θ := by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun g hg ↦ ?_
      have hx0 : ∑ r : Fin m, coeffOf g r • (bC r).1 = 0 := funext fun i ↦ by
        by_cases hi : i ∈ A
        · exact hvanish g i hi
        · exact congr_fun (congr_arg Subtype.val hg) ⟨i, hi⟩
      have ha0 : coeffOf g = 0 := funext (Fintype.linearIndependent_iff.mp bC.linearIndependent
        (coeffOf g) (Subtype.ext (by rw [Submodule.coe_sum]; simpa using hx0)))
      exact LinearMap.ext fun q ↦ by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective U q
        change (g.comp U.mkQ) v = 0
        rw [dual_eq_dotFunctional (g.comp U.mkQ)]
        change dotProduct (coeffOf g) v = 0
        rw [ha0]; exact zero_dotProduct v
    · rintro ⟨y, hy⟩
      obtain ⟨x, hxC, hxA, hxy⟩ := mem_codeProjSet.mp hy
      let a : Fin m → F := fun r ↦ bC.repr ⟨x, hxC⟩ r
      have hx_eq : x = ∑ r : Fin m, a r • (bC r).1 := by
        have := congr_arg Subtype.val (bC.sum_repr ⟨x, hxC⟩).symm
        rw [Submodule.coe_sum] at this; simpa [a] using this
      have hU_ker : U ≤ LinearMap.ker (dotFunctional a) := iSup₂_le fun i hi ↦
        (codeword_apply_eq_zero_iff bC bE a i).mp (hx_eq ▸ hxA i hi)
      let g : Module.Dual F Q := U.liftQ (dotFunctional a) hU_ker
      refine ⟨g, Subtype.ext (funext fun j ↦ ?_)⟩
      have ha' : coeffOf g = a := funext fun r ↦ by
        change dotProduct a (Pi.single r 1) = a r; simp [dotProduct_single]
      change (∑ r : Fin m, coeffOf g r • (bC r).1) j.1 = y j
      rw [ha', ← hx_eq, hxy j]
  let eθ : Module.Dual F Q ≃ₗ[F] codeProjSet C A := LinearEquiv.ofBijective θ hθ_bij
  let bDual : Module.Basis (Fin m') F (Module.Dual F Q) := bP.map eθ.symm
  let ev : Q →ₗ[F] (Fin m' → F) :=
    { toFun := fun q r ↦ bDual r q
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  have hev_inj : Function.Injective ev := (injective_iff_map_eq_zero _).mpr fun q hq ↦
    by_contra fun hq0 ↦ by
      obtain ⟨g, hgq, -⟩ := Submodule.exists_le_ker_of_notMem
        (show q ∉ (⊥ : Submodule F Q) by simpa using hq0)
      apply hgq; rw [← bDual.sum_repr g, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun r _ ↦ by
        have hr : bDual r q = 0 := congr_fun hq r
        rw [LinearMap.smul_apply, hr, smul_zero]
  have hfinQ : Module.finrank F Q = Module.finrank F (Fin m' → F) := by
    rw [← Subspace.dual_finrank_eq (K := F) (V := Q), Module.finrank_eq_card_basis bDual,
      Fintype.card_fin, Module.finrank_fin_fun]
  let eEv : Q ≃ₗ[F] (Fin m' → F) := LinearEquiv.ofBijective ev
    ⟨hev_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinQ).mp hev_inj⟩
  have hcomm : ∀ (j : {j : ι // j ∉ A}) (φ : Module.Dual F E),
      eEv (U.mkQ (fun s ↦ φ ((bC s).1 j.1))) = fun r ↦ φ ((bP r).1 j) := fun j φ ↦ funext fun r ↦ by
    have hbP : (bP r).1 = (θ (bDual r)).1 :=
      congr_arg Subtype.val (by simp [bDual] : eθ (bDual r) = bP r).symm
    change ((bDual r).comp U.mkQ) (fun s ↦ φ ((bC s).1 j.1)) = φ ((bP r).1 j)
    rw [hbP, dual_eq_dotFunctional ((bDual r).comp U.mkQ)]
    change dotProduct (coeffOf (bDual r)) (fun s ↦ φ ((bC s).1 j.1)) =
      φ ((∑ s : Fin m, coeffOf (bDual r) s • (bC s).1) j.1)
    rw [Finset.sum_apply, map_sum]; simp [dotProduct, smul_eq_mul]
  refine isPGLEquivalent_iff.mpr ⟨eEv.symm, Equiv.refl _, fun j ↦ ?_⟩
  rw [Equiv.refl_apply, projSystemProjSet_apply, associatedProjSystem_eq_codeProjSystem,
    associatedProjSystem_eq_codeProjSystem]
  ext q; simp only [Submodule.mem_map, mem_codeProjSystem]
  constructor
  · rintro ⟨_, ⟨φ, rfl⟩, hq⟩
    exact ⟨fun s ↦ φ ((bC s).1 j.1), ⟨φ, rfl⟩, by
      rw [← hq, ← hcomm j φ]; exact (eEv.symm_apply_apply _).symm⟩
  · rintro ⟨_, ⟨φ, rfl⟩, hq⟩
    exact ⟨fun r ↦ φ ((bP r).1 j), ⟨φ, rfl⟩, by
      rw [← hq, ← hcomm j φ]; exact eEv.symm_apply_apply _⟩

/-- The projective `h`-system associated to the projection `codeProj C i` is `PGL`-equivalent
to the geometric projection `projSystemProj (associatedProjSystem bC bE) i`. -/
theorem associatedProjSystem_codeProj_pglEquivalent {m m' h : ℕ}
    {C : Submodule F (ι → E)} (i : ι)
    (bC : Module.Basis (Fin m) F C) (bE : Module.Basis (Fin h) F E)
    (bP : Module.Basis (Fin m') F (codeProj C i)) :
    IsPGLEquivalent (associatedProjSystem bP bE)
      (projSystemProj (associatedProjSystem bC bE) i) := by
  let τ : {j : ι // j ∉ ({i} : Set ι)} ≃ {j : ι // j ≠ i} :=
    Equiv.subtypeEquivRight (fun j ↦ Set.mem_singleton_iff.not)
  let fCode : codeProj C i →ₗ[F] codeProjSet C ({i} : Set ι) :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨fun j ↦ y (τ j), by
        obtain ⟨x, hxC, hxi, hxy⟩ := mem_codeProj.mp hy
        exact mem_codeProjSet.mpr ⟨x, hxC, by simpa using hxi, fun j ↦ hxy (τ j)⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eCode : codeProj C i ≃ₗ[F] codeProjSet C ({i} : Set ι) :=
    LinearEquiv.ofBijective fCode
      ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (funext fun j ↦ by
        simpa [fCode] using congr_fun (congr_arg Subtype.val h) (τ.symm j)),
       fun ⟨z, hz⟩ ↦ by
        obtain ⟨x, hxC, hxi, hxz⟩ := mem_codeProjSet.mp hz
        refine ⟨⟨fun j ↦ z (τ.symm j),
          mem_codeProj.mpr ⟨x, hxC, hxi i rfl, fun j ↦ hxz (τ.symm j)⟩⟩,
          Subtype.ext (funext fun j ↦ by simp [fCode])⟩⟩
  let bP' : Module.Basis (Fin m') F (codeProjSet C ({i} : Set ι)) := bP.map eCode
  obtain ⟨e, σ, hmap⟩ := isPGLEquivalent_iff.mp
    (associatedProjSystem_codeProjSet_pglEquivalent ({i} : Set ι) bC bE bP')
  let eQ : ((Fin m → F) ⧸ (⨆ l ∈ ({i} : Set ι), associatedProjSystem bC bE l)) ≃ₗ[F]
      ((Fin m → F) ⧸ associatedProjSystem bC bE i) := Submodule.quotEquivOfEq _ _ (by simp)
  refine isPGLEquivalent_iff.mpr ⟨e.trans eQ, τ.symm.trans (σ.trans τ), fun j ↦ ?_⟩
  have hsys : ∀ l, associatedProjSystem bP bE (τ l) = associatedProjSystem bP' bE l := fun l ↦ by
    rw [associatedProjSystem_eq_codeProjSystem, associatedProjSystem_eq_codeProjSystem]
    ext v; simp only [mem_codeProjSystem]
    have hbP' : ∀ r, (bP' r).1 l = (bP r).1 (τ l) := fun r ↦ by
      simp only [bP', Module.Basis.map_apply, eCode]; rfl
    constructor <;> rintro ⟨φ, rfl⟩ <;> exact ⟨φ, funext fun r ↦ by rw [hbP' r]⟩
  rw [Equiv.trans_apply, Equiv.trans_apply, hsys (σ (τ.symm j)),
    LinearEquiv.coe_trans, Submodule.map_comp, hmap (τ.symm j), projSystemProjSet_apply,
    projSystemProj_apply, ← Submodule.map_comp]
  rfl

end CodeProjectionCorrespondence

/-! ### 2. Generalized Quadrangles and Coding-Theoretic Translations -/

section GeneralizedQuadranglesAndTranslations

private theorem exists_three_distinct_of_three_le_ncard {α : Type*} {S : Set α}
    (hS : 3 ≤ S.ncard) :
    ∃ a b c : α, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
  have h1 : 2 ≤ (S \ {a}).ncard := by rw [Set.ncard_sdiff_singleton_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (S \ {a}).ncard ≠ 0)
  have h2 : 1 ≤ ((S \ {a}) \ {b}).ncard := by rw [Set.ncard_sdiff_singleton_of_mem hb]; omega
  obtain ⟨c, hc⟩ := Set.nonempty_of_ncard_ne_zero (by omega : ((S \ {a}) \ {b}).ncard ≠ 0)
  exact ⟨a, b, c, ha, hb.1, hc.1.1, Ne.symm hb.2, Ne.symm hc.1.2, Ne.symm hc.2⟩

/-- A generalized quadrangle of order `(s, t)` with `2 ≤ s`, `2 ≤ t`, and `[Nonempty P]` satisfies
`Configuration.IsGeneralizedQuadrangle P L`. -/
theorem isGeneralizedQuadrangle_of_order {P L : Type*} [Membership P L] [Nonempty P]
    {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (hGQ : IsGeneralizedQuadrangleOfOrder P L s t) :
    Configuration.IsGeneralizedQuadrangle P L := by
  obtain ⟨_, _, hpl, hline, hpt, hproj⟩ := isGeneralizedQuadrangleOfOrder_iff.mp hGQ
  rw [Configuration.isGeneralizedQuadrangle_iff]
  refine ⟨Configuration.partialLinear_iff.mpr ?_, inferInstance, fun hpl' ↦ hproj hpl',
    fun l ↦ exists_three_distinct_of_three_le_ncard (by rw [hline l]; omega),
    fun p ↦ exists_three_distinct_of_three_le_ncard (by rw [hpt p]; omega)⟩
  intro p₁ p₂ l₁ l₂ hp₁l₁ hp₂l₁ hp₁l₂ hp₂l₂
  by_cases hl : l₁ = l₂
  · exact Or.inr hl
  · exact Or.inl (hpl hl ⟨hp₁l₁, hp₁l₂⟩ ⟨hp₂l₁, hp₂l₂⟩)

/-- If the projection of an additive `(n, q^{3h}, n - 2)_{q^h}` MDS code `C` from position `i` is
equivalent to a linear code, then the projective projection of `associatedProjSystem bC bE` from
position `i` is contained in a Desarguesian spread modeled on `Fin 2 → E`. -/
theorem exists_spread_projSystemProj_of_linear {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Fintype ι] [DecidableEq E] {C : Submodule F (ι → E)}
    (hC : IsAdditiveMDS C 3) (hcard : 3 ≤ Fintype.card ι)
    (bE : Module.Basis (Fin (Module.finrank F E)) F E)
    (bC : Module.Basis (Fin (3 * Module.finrank F E)) F C)
    {i : ι} (hi_lin : IsEquivalentToLinear (codeProj C i)) :
    ∃ S' : Set (Submodule F ((Fin (3 * Module.finrank F E) → F) ⧸ associatedProjSystem bC bE i)),
      IsDesarguesianSpread E 2 S' ∧
        Set.range (projSystemProj (associatedProjSystem bC bE) i) ⊆ S' := by
  classical
  have hPi_mds : IsAdditiveMDS (codeProj C i) 2 := hC.codeProj (by omega) hcard i
  let bP : Module.Basis (Fin (2 * Module.finrank F E)) F (codeProj C i) :=
    Module.finBasisOfFinrankEq F (codeProj C i) (isAdditiveMDS_iff.mp hPi_mds).1
  have hcard_i : 2 ≤ Fintype.card {j : ι // j ≠ i} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq i]; omega
  exact IsPGLEquivalent.exists_isDesarguesianSpread_of_subset
    (associatedProjSystem_codeProj_pglEquivalent i bC bE bP)
    ((isEquivalentToLinear_iff_subset_desarguesianSpread bP bE
      (fun j ↦ hPi_mds.exists_apply_ne_zero (by omega) hcard_i j)).mp hi_lin)

/-- If the projection of an additive `(n, q^{kh}, n - k + 1)_{q^h}` MDS code `C` from a subset `A`
of cardinality `k - 2` (with `2 ≤ k ≤ n - 2` and `h = [E : F]`) is equivalent to a linear code,
then the projective projection of `associatedProjSystem bC bE` from `A` is contained in a
Desarguesian spread modeled on `Fin 2 → E`. -/
theorem exists_spread_projSystemProjSet_of_linear {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Fintype ι] [DecidableEq E] {k h : ℕ} {C : Submodule F (ι → E)}
    (hh : Module.finrank F E = h) (hk : 2 ≤ k) (hC : IsAdditiveMDS C k)
    (hkn : k ≤ Fintype.card ι) (bE : Module.Basis (Fin h) F E)
    (bC : Module.Basis (Fin (k * h)) F C) (A : Finset ι) (hAc : A.card = k - 2)
    (hproj : IsEquivalentToLinear (codeProjSet C (A : Set ι))) :
    ∃ S' : Set (Submodule F
        ((Fin (k * h) → F) ⧸ (⨆ i ∈ (A : Set ι), associatedProjSystem bC bE i))),
      IsDesarguesianSpread E 2 S' ∧
        Set.range (projSystemProjSet (associatedProjSystem bC bE) (A : Set ι)) ⊆ S' := by
  classical
  have hcard_A : 2 ≤ Fintype.card {j : ι // j ∉ (A : Set ι)} := by
    rw [Fintype.card_subtype_compl]
    simp only [Finset.mem_coe, Fintype.card_coe]
    omega
  have hPA_mds : IsAdditiveMDS (codeProjSet C (A : Set ι)) 2 := by
    have := hC.codeProjSet hkn A (by omega)
    rwa [show k - A.card = 2 by omega] at this
  have hPAdim : Module.finrank F (codeProjSet C (A : Set ι)) = 2 * h := by
    rw [(isAdditiveMDS_iff.mp hPA_mds).1, hh]
  let bP : Module.Basis (Fin (2 * h)) F (codeProjSet C (A : Set ι)) :=
    Module.finBasisOfFinrankEq F (codeProjSet C (A : Set ι)) hPAdim
  exact IsPGLEquivalent.exists_isDesarguesianSpread_of_subset
    (associatedProjSystem_codeProjSet_pglEquivalent (A : Set ι) bC bE bP)
    ((isEquivalentToLinear_iff_subset_desarguesianSpread bP bE
      (fun j ↦ hPA_mds.exists_apply_ne_zero (by omega) hcard_A j)).mp hproj)

end GeneralizedQuadranglesAndTranslations

end Papers.arxiv_2209_09767
