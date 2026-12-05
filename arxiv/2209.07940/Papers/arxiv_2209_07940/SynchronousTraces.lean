module

public import PaperLib.Analysis.VonNeumannAlgebra.FiniteDimensional
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Papers.arxiv_2209_07940.MatrixUltraproduct
public import Papers.arxiv_2209_07940.PlayerAlgebra
public import TauCeti.Analysis.CStarAlgebra.GNS.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.CStarAlgebra.State.Space

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Frei, "Connes implies Tsirelson:
   a simple proof", arXiv:2209.07940, https://arxiv.org/abs/2209.07940. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Synchronous Quantum Correlations and Tracial States on $C^*(X \mid m)$

Formalizes synchronous correlation sets ($C_{qc}^s$, $C_q^s$, $C_{qa}^s$), closedness of the
commuting-operator correlation set $C_{qc}$ via weak-* compactness of the state space of
$C^*(G_X \times G_Y)$, two-moment correlation tables on $C^*(X \mid m)$ and its finite-dimensional
quotients, and Part 1 of Proposition `\ref{SYNC=TRACES}` (Section 3, `Ingredients.tex`) of
Alexander Frei's *"Connes implies Tsirelson: a simple proof"* (`arXiv:2209.07940`).

## Main declarations

- `Papers.«arxiv-2209.07940».IsSynchronousCorrelation`,
  `Papers.«arxiv-2209.07940».SynchronousCommutingCorrelations`,
  `Papers.«arxiv-2209.07940».SynchronousFiniteTensorCorrelations`,
  `Papers.«arxiv-2209.07940».SynchronousApproxTensorCorrelations`: synchronous correlation
  predicates and sets $C_{qc}^s$, $C_q^s$, and $C_{qa}^s$.
- `Papers.«arxiv-2209.07940».isClosed_commutingOperatorCorrelations`,
  `Papers.«arxiv-2209.07940».synchronousApproxTensorCorrelations_subset_synchronousCommuting`:
  closedness of $C_{qc}$ and the inclusion $\overline{C_q^s} \subseteq C_{qa}^s \subseteq C_{qc}^s$.
- `Papers.«arxiv-2209.07940».playerTwoMomentCorrelation`,
  `Papers.«arxiv-2209.07940».quotientTwoMomentCorrelation`: two-moment correlation tables.
- `Papers.«arxiv-2209.07940».mem_synchronousCommutingCorrelations_iff_exists_tracialState`:
  Proposition `\ref{SYNC=TRACES}` (Part 1), characterizing $C_{qc}^s(X \mid m)$ via tracial
  states on $C^*(X \mid m)$.

## Source correspondence

- `Ingredients.tex`, Section 3, Proposition `\ref{SYNC=TRACES}`:
  tracial-state characterization of synchronous quantum-commuting correlations.
-/

@[expose] public noncomputable section

open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace Matrix
open CStarAlgebra

namespace Papers.arxiv_2209_07940

/-- Spectral partial order on `PlayerAlgebra X m`. -/
scoped instance instPartialOrderPlayerAlgebra (X : Type*) (m : ℕ) :
    PartialOrder (PlayerAlgebra X m) :=
  CStarAlgebra.spectralOrder (PlayerAlgebra X m)

/-- Spectral `StarOrderedRing` structure on `PlayerAlgebra X m`. -/
scoped instance instStarOrderedRingPlayerAlgebra (X : Type*) (m : ℕ) :
    StarOrderedRing (PlayerAlgebra X m) :=
  CStarAlgebra.spectralOrderedRing (PlayerAlgebra X m)

/-- Ordered additive monoid structure on `PlayerAlgebra X m`. -/
scoped instance instIsOrderedAddMonoidPlayerAlgebra (X : Type*) (m : ℕ) :
    IsOrderedAddMonoid (PlayerAlgebra X m) :=
  StarOrderedRing.toIsOrderedAddMonoid

/-- Vector positive linear functional $u \mapsto \langle \xi, \pi(u)\xi \rangle$ associated with a
unital $*$-representation $\pi$ on a Hilbert space $H$ and vector $\xi \in H$. -/
def vectorPositiveMap {A H : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) : A →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    ({ toFun := fun u ↦ ⟪ξ, π u ξ⟫_ℂ
       map_add' := fun u v ↦ by simp
       map_smul' := fun c u ↦ by simp } : A →ₗ[ℂ] ℂ)
    fun u hu ↦ by
      obtain ⟨v, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hu
      change 0 ≤ ⟪ξ, π (star v * v) ξ⟫_ℂ
      rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.zero_le_real]
      exact sq_nonneg ‖π v ξ‖

@[simp]
lemma vectorPositiveMap_apply {A H : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (u : A) :
    vectorPositiveMap π ξ u = ⟪ξ, π u ξ⟫_ℂ :=
  rfl

section SynchronousCorrelationDefs

/-- A bipartite correlation $p(a, b \mid x, y)$ with identical input sets $X$ and output sets $A$
is **synchronous** if $p(a, b \mid x, x) = 0$ whenever $a \ne b$. -/
def IsSynchronousCorrelation {X A : Type*} (p : BipartiteCorrelation X X A A) : Prop :=
  ∀ (x : X) (a b : A), a ≠ b → p x x a b = 0

theorem isSynchronousCorrelation_def {X A : Type*} (p : BipartiteCorrelation X X A A) :
    IsSynchronousCorrelation p = (∀ (x : X) (a b : A), a ≠ b → p x x a b = 0) :=
  rfl

@[simp, grind =]
theorem isSynchronousCorrelation_iff {X A : Type*} (p : BipartiteCorrelation X X A A) :
    IsSynchronousCorrelation p ↔ ∀ (x : X) (a b : A), a ≠ b → p x x a b = 0 :=
  Iff.rfl

/-- The set of synchronous correlations in `BipartiteCorrelation X X A A`. -/
def SynchronousCorrelations (X A : Type*) : Set (BipartiteCorrelation X X A A) :=
  { p | IsSynchronousCorrelation p }

@[simp, grind =]
theorem mem_synchronousCorrelations_iff {X A : Type*} (p : BipartiteCorrelation X X A A) :
    p ∈ SynchronousCorrelations X A ↔ IsSynchronousCorrelation p :=
  Iff.rfl

/-- The set of synchronous correlations is closed in the product topology. -/
theorem isClosed_synchronousCorrelations (X A : Type*) :
    IsClosed (SynchronousCorrelations X A) := by
  have heq : SynchronousCorrelations X A =
      ⋂ (x : X) (a : A) (b : A) (_ : a ≠ b),
        { p : BipartiteCorrelation X X A A | p x x a b = 0 } := by
    ext p
    simp [SynchronousCorrelations, IsSynchronousCorrelation]
  rw [heq]
  refine isClosed_iInter fun x ↦ isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
    isClosed_iInter fun _ ↦ ?_
  have hcont : Continuous (fun p : BipartiteCorrelation X X A A ↦ p x x a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp ((continuous_apply x).comp
      (continuous_apply x)))
  exact isClosed_singleton.preimage hcont

private lemma commutes_of_commutes_playerGen {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {m : ℕ} [NeZero m]
    (π : PlayerAlgebra X m →⋆ₐ[ℂ] (H →L[ℂ] H)) (T : H →L[ℂ] H)
    (hgen : ∀ (x : X) (a : Fin m), π (playerGen x a) * T = T * π (playerGen x a))
    (hgen_star : ∀ (x : X) (a : Fin m), π (playerGen x a) * star T = star T * π (playerGen x a))
    (u : PlayerAlgebra X m) : π u * T = T * π u := by
  let Z : StarSubalgebra ℂ (PlayerAlgebra X m) :=
    { carrier := { v | π v * T = T * π v ∧ π v * star T = star T * π v }
      add_mem' := fun {v₁ v₂} hv₁ hv₂ ↦
        ⟨by change π (v₁ + v₂) * T = T * π (v₁ + v₂)
            rw [map_add, add_mul, mul_add, hv₁.1, hv₂.1],
         by change π (v₁ + v₂) * star T = star T * π (v₁ + v₂)
            rw [map_add, add_mul, mul_add, hv₁.2, hv₂.2]⟩
      zero_mem' := ⟨by simp, by simp⟩
      mul_mem' := fun {v₁ v₂} hv₁ hv₂ ↦
        ⟨by change π (v₁ * v₂) * T = T * π (v₁ * v₂)
            rw [map_mul, mul_assoc, hv₂.1, ← mul_assoc, hv₁.1, mul_assoc],
         by change π (v₁ * v₂) * star T = star T * π (v₁ * v₂)
            rw [map_mul, mul_assoc, hv₂.2, ← mul_assoc, hv₁.2, mul_assoc]⟩
      algebraMap_mem' := fun c ↦
        ⟨by change π (algebraMap ℂ (PlayerAlgebra X m) c) * T =
              T * π (algebraMap ℂ (PlayerAlgebra X m) c)
            rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
              mul_smul_comm, one_mul, mul_one],
         by change π (algebraMap ℂ (PlayerAlgebra X m) c) * star T =
              star T * π (algebraMap ℂ (PlayerAlgebra X m) c)
            rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
              mul_smul_comm, one_mul, mul_one]⟩
      star_mem' := fun {v} hv ↦
        ⟨by change π (star v) * T = T * π (star v)
            have h := congrArg star hv.2
            simp only [star_mul, star_star, ← map_star] at h
            exact h.symm,
         by change π (star v) * star T = star T * π (star v)
            have h := congrArg star hv.1
            simp only [star_mul, ← map_star] at h
            exact h.symm⟩ }
  have hle : StarAlgebra.adjoin ℂ (playerAlgebraGenSet X m) ≤ Z := by
    refine StarAlgebra.adjoin_le ?_
    rintro _ ⟨x, a, rfl⟩
    exact ⟨hgen x a, hgen_star x a⟩
  have hclosed : IsClosed (Z : Set (PlayerAlgebra X m)) :=
    (isClosed_eq ((by fun_prop : Continuous π).mul continuous_const)
      (continuous_const.mul (by fun_prop : Continuous π))).inter
      (isClosed_eq ((by fun_prop : Continuous π).mul continuous_const)
        (continuous_const.mul (by fun_prop : Continuous π)))
  have hu : u ∈ (Z : Set (PlayerAlgebra X m)) :=
    hclosed.closure_eq ▸ closure_mono hle ((dense_adjoin_playerGen X m) u)
  exact hu.1

private lemma prodGroupCStar_inl_comm_inr (G₁ G₂ : Type*) [Group G₁] [Group G₂]
    (u : GroupCStarAlgebra G₁) (v : GroupCStarAlgebra G₂) :
    GroupCStarAlgebra.map (MonoidHom.inl G₁ G₂) u *
        GroupCStarAlgebra.map (MonoidHom.inr G₁ G₂) v =
      GroupCStarAlgebra.map (MonoidHom.inr G₁ G₂) v *
        GroupCStarAlgebra.map (MonoidHom.inl G₁ G₂) u := by
  let ι₁ := GroupCStarAlgebra.map (MonoidHom.inl G₁ G₂)
  let ι₂ := GroupCStarAlgebra.map (MonoidHom.inr G₁ G₂)
  have hgen : ∀ (g₁ : G₁) (w : GroupCStarAlgebra G₂),
      ι₁ (GroupCStarAlgebra.ofGroup G₁ g₁) * ι₂ w =
        ι₂ w * ι₁ (GroupCStarAlgebra.ofGroup G₁ g₁) := by
    intro g₁ w
    let U : unitary (GroupCStarAlgebra (G₁ × G₂)) := GroupCStarAlgebra.ofGroup (G₁ × G₂) (g₁, 1)
    let φ : GroupCStarAlgebra G₂ →⋆ₐ[ℂ] GroupCStarAlgebra (G₁ × G₂) :=
      { toFun := fun z ↦ (U : GroupCStarAlgebra (G₁ × G₂)) * ι₂ z *
            star (U : GroupCStarAlgebra (G₁ × G₂))
        map_one' := by simp
        map_mul' := fun z₁ z₂ ↦ by
          have hU : star (U : GroupCStarAlgebra (G₁ × G₂)) *
              (U : GroupCStarAlgebra (G₁ × G₂)) = 1 :=
            Unitary.coe_star_mul_self U
          calc (U : GroupCStarAlgebra (G₁ × G₂)) * ι₂ (z₁ * z₂) *
                star (U : GroupCStarAlgebra (G₁ × G₂))
              = (U : GroupCStarAlgebra (G₁ × G₂)) * (ι₂ z₁ * 1 * ι₂ z₂) *
                star (U : GroupCStarAlgebra (G₁ × G₂)) := by rw [map_mul, mul_one]
            _ = ((U : GroupCStarAlgebra (G₁ × G₂)) * ι₂ z₁ *
                  star (U : GroupCStarAlgebra (G₁ × G₂))) *
                ((U : GroupCStarAlgebra (G₁ × G₂)) * ι₂ z₂ *
                  star (U : GroupCStarAlgebra (G₁ × G₂))) := by
                rw [← hU]
                simp only [mul_assoc]
        map_zero' := by simp
        map_add' := fun z₁ z₂ ↦ by simp [mul_add, add_mul]
        commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one]
        map_star' := fun z ↦ by simp [map_star, mul_assoc] }
    have hφ : φ = ι₂ := by
      refine GroupCStarAlgebra.hom_ext fun g₂ ↦ ?_
      change (GroupCStarAlgebra.ofGroup (G₁ × G₂) (g₁, 1) : GroupCStarAlgebra (G₁ × G₂)) *
          ι₂ (GroupCStarAlgebra.ofGroup G₂ g₂) *
          star (GroupCStarAlgebra.ofGroup (G₁ × G₂) (g₁, 1) : GroupCStarAlgebra (G₁ × G₂)) =
        ι₂ (GroupCStarAlgebra.ofGroup G₂ g₂)
      dsimp only [ι₂]
      rw [GroupCStarAlgebra.map_ofGroup, MonoidHom.inr_apply]
      rw [← Unitary.coe_star, Unitary.star_eq_inv, ← map_inv, ← Submonoid.coe_mul,
        ← Submonoid.coe_mul, ← map_mul, ← map_mul]
      congr 2
      ext <;> simp
    have hw := DFunLike.congr_fun hφ w
    change (U : GroupCStarAlgebra (G₁ × G₂)) * ι₂ w *
      star (U : GroupCStarAlgebra (G₁ × G₂)) = ι₂ w at hw
    have hw' := congrArg (· * (U : GroupCStarAlgebra (G₁ × G₂))) hw
    dsimp only [ι₁]
    rw [GroupCStarAlgebra.map_ofGroup, MonoidHom.inl_apply]
    simpa [U, mul_assoc] using hw'
  refine GroupCStarAlgebra.denseRange_ofGroupAlgebra.induction_on u
    (isClosed_eq ((by fun_prop : Continuous ι₁).mul continuous_const)
      (continuous_const.mul (by fun_prop : Continuous ι₁)))
    fun f ↦ ?_
  rw [GroupAlgebra.eq_sum_support_smul_single_one f, map_sum, map_sum, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
  rw [map_smul, map_smul, smul_mul_assoc, mul_smul_comm]
  congr 1
  exact hgen g₁ v

/-- The set $C_{qc}(X, Y, A, B)$ of commuting-operator quantum correlations is closed in the
product topology. -/
theorem isClosed_commutingOperatorCorrelations (X Y : Type) (A B : Type*) [Fintype A] [Fintype B] :
    IsClosed (CommutingOperatorCorrelations X Y A B) := by
  classical
  by_cases hX : IsEmpty X
  · have : Subsingleton (BipartiteCorrelation X Y A B) := ⟨fun p q ↦ funext fun x ↦ hX.elim x⟩
    exact isClosed_discrete _
  rw [not_isEmpty_iff] at hX
  by_cases hY : IsEmpty Y
  · have : Subsingleton (BipartiteCorrelation X Y A B) :=
      ⟨fun p q ↦ funext fun x ↦ funext fun y ↦ hY.elim y⟩
    exact isClosed_discrete _
  rw [not_isEmpty_iff] at hY
  by_cases hA : IsEmpty A
  · have hemp : CommutingOperatorCorrelations X Y A B = ∅ := by
      ext p
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨H, _, _, _, E, _, ξ, hE, _, _, hξ, _⟩
      have h0 : (1 : H →L[ℂ] H) = 0 := by
        rw [← hE.2.2 (Classical.arbitrary X)]
        simp
      have hξ0 : ξ = 0 := by
        calc ξ = (1 : H →L[ℂ] H) ξ := (one_apply_eq_self ξ).symm
          _ = (0 : H →L[ℂ] H) ξ := by rw [h0]
          _ = 0 := zero_apply ξ
      rw [hξ0, norm_zero] at hξ
      exact zero_ne_one hξ
    rw [hemp]
    exact isClosed_empty
  rw [not_isEmpty_iff] at hA
  by_cases hB : IsEmpty B
  · have hemp : CommutingOperatorCorrelations X Y A B = ∅ := by
      ext p
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨H, _, _, _, _, F, ξ, _, hF, _, hξ, _⟩
      have h0 : (1 : H →L[ℂ] H) = 0 := by
        rw [← hF.2.2 (Classical.arbitrary Y)]
        simp
      have hξ0 : ξ = 0 := by
        calc ξ = (1 : H →L[ℂ] H) ξ := (one_apply_eq_self ξ).symm
          _ = (0 : H →L[ℂ] H) ξ := by rw [h0]
          _ = 0 := zero_apply ξ
      rw [hξ0, norm_zero] at hξ
      exact zero_ne_one hξ
    rw [hemp]
    exact isClosed_empty
  rw [not_isEmpty_iff] at hB
  let mA := Fintype.card A
  let mB := Fintype.card B
  have hmA : NeZero mA := ⟨Fintype.card_ne_zero⟩
  have hmB : NeZero mB := ⟨Fintype.card_ne_zero⟩
  let eA : A ≃ Fin mA := Fintype.equivFin A
  let eB : B ≃ Fin mB := Fintype.equivFin B
  let C := GroupCStarAlgebra (PlayerGroup X mA × PlayerGroup Y mB)
  let instPO : PartialOrder C := CStarAlgebra.spectralOrder C
  let instSOR : StarOrderedRing C := CStarAlgebra.spectralOrderedRing C
  let ιA : PlayerAlgebra X mA →⋆ₐ[ℂ] C :=
    GroupCStarAlgebra.map (MonoidHom.inl (PlayerGroup X mA) (PlayerGroup Y mB))
  let ιB : PlayerAlgebra Y mB →⋆ₐ[ℂ] C :=
    GroupCStarAlgebra.map (MonoidHom.inr (PlayerGroup X mA) (PlayerGroup Y mB))
  let evalCorr : WeakDual ℂ C → BipartiteCorrelation X Y A B :=
    fun φ x y a b ↦ (φ (ιA (playerGen x (eA a)) * ιB (playerGen y (eB b)))).re
  have heval_cont : Continuous evalCorr :=
    continuous_pi fun x ↦ continuous_pi fun y ↦ continuous_pi fun a ↦ continuous_pi fun b ↦
      Complex.continuous_re.comp (WeakDual.eval_continuous _)
  have himg : CommutingOperatorCorrelations X Y A B = evalCorr '' TauCeti.stateSpace C := by
    ext p
    constructor
    · rintro ⟨H, _, _, _, E, F, ξ, hE, hF, hcomm, hξ, rfl⟩
      let E' : X → Fin mA → H →L[ℂ] H := fun x i ↦ E x (eA.symm i)
      let F' : Y → Fin mB → H →L[ℂ] H := fun y j ↦ F y (eB.symm j)
      have hE' : ∀ x, IsCompletePVM (E' x) := fun x ↦
        ⟨fun i ↦ hE.1 x (eA.symm i),
         fun i₁ i₂ hne ↦ hE.2.1 x (eA.symm i₁) (eA.symm i₂) (eA.symm.injective.ne hne),
         by rw [Fintype.sum_equiv eA.symm _ (fun a ↦ E x a) fun _ ↦ rfl]; exact hE.2.2 x⟩
      have hF' : ∀ y, IsCompletePVM (F' y) := fun y ↦
        ⟨fun j ↦ hF.1 y (eB.symm j),
         fun j₁ j₂ hne ↦ hF.2.1 y (eB.symm j₁) (eB.symm j₂) (eB.symm.injective.ne hne),
         by rw [Fintype.sum_equiv eB.symm _ (fun b ↦ F y b) fun _ ↦ rfl]; exact hF.2.2 y⟩
      let πA := playerAlgebraLift X mA ⟨E', hE'⟩
      let πB := playerAlgebraLift Y mB ⟨F', hF'⟩
      have hπAB : ∀ u v, πA u * πB v = πB v * πA u := by
        have hπA_F : ∀ (y : Y) (j : Fin mB) (u : PlayerAlgebra X mA),
            πA u * F' y j = F' y j * πA u := fun y j ↦
          commutes_of_commutes_playerGen πA (F' y j)
            (fun x i ↦ by
              rw [playerAlgebraLift_apply]
              exact hcomm x y (eA.symm i) (eB.symm j))
            (fun x i ↦ by
              have hstar : star (F' y j) = F' y j := ((hF' y).1 j).isSelfAdjoint.star_eq
              rw [playerAlgebraLift_apply, hstar]
              exact hcomm x y (eA.symm i) (eB.symm j))
        intro u v
        refine (commutes_of_commutes_playerGen πB (πA u)
          (fun y j ↦ by rw [playerAlgebraLift_apply]; exact (hπA_F y j u).symm)
          (fun y j ↦ by
            rw [playerAlgebraLift_apply, ← map_star πA]
            exact (hπA_F y j (star u)).symm) v).symm
      let ρA := GroupCStarAlgebra.lift.symm πA
      let ρB := GroupCStarAlgebra.lift.symm πB
      let ρ : PlayerGroup X mA × PlayerGroup Y mB →* unitary (H →L[ℂ] H) :=
        { toFun := fun g ↦ ρA g.1 * ρB g.2
          map_one' := by simp
          map_mul' := fun g₁ g₂ ↦ by
            ext1
            have hc : (ρB g₁.2 : H →L[ℂ] H) * (ρA g₂.1 : H →L[ℂ] H) =
                (ρA g₂.1 : H →L[ℂ] H) * (ρB g₁.2 : H →L[ℂ] H) := by
              simpa [ρA, ρB] using (hπAB _ _).symm
            calc ((ρA (g₁ * g₂).1 * ρB (g₁ * g₂).2 : unitary (H →L[ℂ] H)) : H →L[ℂ] H)
                = ((ρA g₁.1 : H →L[ℂ] H) * (ρA g₂.1 : H →L[ℂ] H)) *
                    ((ρB g₁.2 : H →L[ℂ] H) * (ρB g₂.2 : H →L[ℂ] H)) := by
                  simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Submonoid.coe_mul]
              _ = (ρA g₁.1 : H →L[ℂ] H) * ((ρA g₂.1 : H →L[ℂ] H) * (ρB g₁.2 : H →L[ℂ] H)) *
                    (ρB g₂.2 : H →L[ℂ] H) := by simp only [mul_assoc]
              _ = (ρA g₁.1 : H →L[ℂ] H) * ((ρB g₁.2 : H →L[ℂ] H) * (ρA g₂.1 : H →L[ℂ] H)) *
                    (ρB g₂.2 : H →L[ℂ] H) := by rw [← hc]
              _ = (((ρA g₁.1 * ρB g₁.2) * (ρA g₂.1 * ρB g₂.2) :
                    unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
                  simp only [Submonoid.coe_mul, mul_assoc] }
      let π : C →⋆ₐ[ℂ] (H →L[ℂ] H) := GroupCStarAlgebra.lift ρ
      have hπA_eq : π.comp ιA = πA := by
        refine GroupCStarAlgebra.hom_ext fun g₁ ↦ ?_
        change π (ιA (GroupCStarAlgebra.ofGroup (PlayerGroup X mA) g₁)) =
          πA (GroupCStarAlgebra.ofGroup (PlayerGroup X mA) g₁)
        dsimp only [ιA, π]
        rw [GroupCStarAlgebra.map_ofGroup, GroupCStarAlgebra.lift_ofGroup]
        change ((ρA g₁ * ρB 1 : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
          πA (GroupCStarAlgebra.ofGroup (PlayerGroup X mA) g₁)
        rw [map_one, mul_one]
        exact GroupCStarAlgebra.lift_symm_apply πA g₁
      have hπB_eq : π.comp ιB = πB := by
        refine GroupCStarAlgebra.hom_ext fun g₂ ↦ ?_
        change π (ιB (GroupCStarAlgebra.ofGroup (PlayerGroup Y mB) g₂)) =
          πB (GroupCStarAlgebra.ofGroup (PlayerGroup Y mB) g₂)
        dsimp only [ιB, π]
        rw [GroupCStarAlgebra.map_ofGroup, GroupCStarAlgebra.lift_ofGroup]
        change ((ρA 1 * ρB g₂ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
          πB (GroupCStarAlgebra.ofGroup (PlayerGroup Y mB) g₂)
        rw [map_one, one_mul]
        exact GroupCStarAlgebra.lift_symm_apply πB g₂
      let τ : C →ₚ[ℂ] ℂ := vectorPositiveMap π ξ
      have hτ1 : τ 1 = 1 := by
        change ⟪ξ, π 1 ξ⟫_ℂ = 1
        rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hξ]
        simp
      let φ : WeakDual ℂ C :=
        StrongDual.toWeakDual (PositiveContinuousLinearMap.ofClass τ : C →L[ℂ] ℂ)
      refine ⟨φ, TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun c hc ↦ τ.map_nonneg hc, hτ1⟩, ?_⟩
      ext x y a b
      rw [pvmCorrelationTable_apply]
      dsimp [evalCorr, φ]
      change (⟪ξ, π (ιA (playerGen x (eA a)) * ιB (playerGen y (eB b))) ξ⟫_ℂ).re =
        (⟪ξ, (E x a * F y b) ξ⟫_ℂ).re
      rw [map_mul, ← StarAlgHom.comp_apply π ιA, hπA_eq, ← StarAlgHom.comp_apply π ιB, hπB_eq,
        playerAlgebraLift_apply, playerAlgebraLift_apply]
      simp [E', F']
    · rintro ⟨φ, hφ, rfl⟩
      obtain ⟨τ, _, hφ_eq⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hφ
      have hτ_eval : ∀ c : C, τ c = φ c := fun c ↦ by rw [← hφ_eq]; rfl
      have hτ1 : τ 1 = 1 := by rw [hτ_eval, TauCeti.map_one_of_mem_stateSpace hφ]
      let H := τ.GNS
      let π : C →⋆ₐ[ℂ] (H →L[ℂ] H) := τ.gnsStarAlgHom
      let Ω : H := τ.gnsVector
      let E : X → A → H →L[ℂ] H := fun x a ↦ π (ιA (playerGen x (eA a)))
      let F : Y → B → H →L[ℂ] H := fun y b ↦ π (ιB (playerGen y (eB b)))
      have hE : IsCompletePVMSystem H E :=
        ⟨fun x a ↦ (isCompletePVM_map (π.comp ιA) (isCompletePVM_playerGen x)).1 (eA a),
         fun x a₁ a₂ hne ↦ (isCompletePVM_map (π.comp ιA) (isCompletePVM_playerGen x)).2.1
           (eA a₁) (eA a₂) (eA.injective.ne hne),
         fun x ↦ by
           rw [Fintype.sum_equiv eA _ (fun i ↦ π (ιA (playerGen x i))) fun _ ↦ rfl]
           exact (isCompletePVM_map (π.comp ιA) (isCompletePVM_playerGen x)).2.2⟩
      have hF : IsCompletePVMSystem H F :=
        ⟨fun y b ↦ (isCompletePVM_map (π.comp ιB) (isCompletePVM_playerGen y)).1 (eB b),
         fun y b₁ b₂ hne ↦ (isCompletePVM_map (π.comp ιB) (isCompletePVM_playerGen y)).2.1
           (eB b₁) (eB b₂) (eB.injective.ne hne),
         fun y ↦ by
           rw [Fintype.sum_equiv eB _ (fun j ↦ π (ιB (playerGen y j))) fun _ ↦ rfl]
           exact (isCompletePVM_map (π.comp ιB) (isCompletePVM_playerGen y)).2.2⟩
      refine ⟨H, inferInstance, inferInstance, inferInstance, E, F, Ω, hE, hF,
        fun x y a b ↦ by
          change π (ιA (playerGen x (eA a))) * π (ιB (playerGen y (eB b))) =
            π (ιB (playerGen y (eB b))) * π (ιA (playerGen x (eA a)))
          rw [← map_mul, prodGroupCStar_inl_comm_inr, map_mul],
        τ.norm_gnsVector hτ1, ?_⟩
      ext x y a b
      rw [pvmCorrelationTable_apply]
      dsimp [evalCorr]
      rw [← hτ_eval]
      have hvec : τ (ιA (playerGen x (eA a)) * ιB (playerGen y (eB b))) =
          ⟪Ω, (E x a * F y b) Ω⟫_ℂ := by
        calc τ (ιA (playerGen x (eA a)) * ιB (playerGen y (eB b)))
            = ⟪τ.gnsStarAlgHom 1 τ.gnsVector,
                τ.gnsStarAlgHom (ιA (playerGen x (eA a)) * ιB (playerGen y (eB b)))
                  τ.gnsVector⟫_ℂ := by
              rw [τ.inner_gnsStarAlgHom_gnsVector 1 _, star_one, one_mul]
          _ = ⟪Ω, (E x a * F y b) Ω⟫_ℂ := by
              rw [map_one, one_apply_eq_self, map_mul]
      rw [hvec]
  rw [himg]
  exact (TauCeti.isCompact_stateSpace.image heval_cont).isClosed

/-- The set $C_{qc}^s(X \mid m) = C_{qc}(X, X, \mathrm{Fin}\, m, \mathrm{Fin}\, m) \cap C^s$ of
synchronous commuting-operator quantum correlations. -/
def SynchronousCommutingCorrelations (X : Type*) (m : ℕ) :
    Set (BipartiteCorrelation X X (Fin m) (Fin m)) :=
  CommutingOperatorCorrelations X X (Fin m) (Fin m) ∩ SynchronousCorrelations X (Fin m)

/-- The set $C_q^s(X \mid m) = C_q(X, X, \mathrm{Fin}\, m, \mathrm{Fin}\, m) \cap C^s$ of
finite-dimensional synchronous quantum correlations. -/
def SynchronousFiniteTensorCorrelations (X : Type*) (m : ℕ) :
    Set (BipartiteCorrelation X X (Fin m) (Fin m)) :=
  FiniteTensorCorrelations X X (Fin m) (Fin m) ∩ SynchronousCorrelations X (Fin m)

/-- The set $C_{qa}^s(X \mid m) = C_{qa}(X, X, \mathrm{Fin}\, m, \mathrm{Fin}\, m) \cap C^s$ of
approximate finite-dimensional synchronous quantum correlations. -/
def SynchronousApproxTensorCorrelations (X : Type*) (m : ℕ) :
    Set (BipartiteCorrelation X X (Fin m) (Fin m)) :=
  ApproxTensorCorrelations X X (Fin m) (Fin m) ∩ SynchronousCorrelations X (Fin m)

/-- Finite-dimensional synchronous correlations sit inside their topological closure. -/
theorem synchronousFiniteTensorCorrelations_subset_closure (X : Type*) (m : ℕ) :
    SynchronousFiniteTensorCorrelations X m ⊆ closure (SynchronousFiniteTensorCorrelations X m) :=
  subset_closure

/-- The closure of finite-dimensional synchronous correlations is contained in $C_{qa}^s(X \mid m)$.
-/
theorem closure_synchronousFiniteTensorCorrelations_subset_synchronousApprox
    (X : Type*) (m : ℕ) :
    closure (SynchronousFiniteTensorCorrelations X m) ⊆
      SynchronousApproxTensorCorrelations X m := by
  refine closure_minimal ?_
    ((isClosed_approxTensorCorrelations X X (Fin m) (Fin m)).inter
      (isClosed_synchronousCorrelations X (Fin m)))
  exact Set.inter_subset_inter_left _
    (finiteTensorCorrelations_subset_approxTensorCorrelations X X (Fin m) (Fin m))

/-- Approximate finite-dimensional synchronous correlations are contained in $C_{qc}^s(X \mid m)$.
-/
theorem synchronousApproxTensorCorrelations_subset_synchronousCommuting
    (X : Type) (m : ℕ) :
    SynchronousApproxTensorCorrelations X m ⊆ SynchronousCommutingCorrelations X m := by
  refine Set.inter_subset_inter_left _ ?_
  exact closure_minimal
    (finiteTensorCorrelations_subset_commutingOperatorCorrelations X X (Fin m) (Fin m))
    (isClosed_commutingOperatorCorrelations X X (Fin m) (Fin m))

/-- Two-moment correlation table $p(a, b \mid x, y) = \mathrm{Re}\,\tau(e(a \mid x) e(b \mid y))$
associated with a state $\tau$ on $C^*(X \mid m)$. -/
def playerTwoMomentCorrelation {X : Type*} (m : ℕ) [NeZero m]
    (τ : PlayerAlgebra X m →ₚ[ℂ] ℂ) : BipartiteCorrelation X X (Fin m) (Fin m) :=
  fun x y a b ↦ (τ (playerGen x a * playerGen y b)).re

@[simp, grind =]
theorem playerTwoMomentCorrelation_apply {X : Type*} (m : ℕ) [NeZero m]
    (τ : PlayerAlgebra X m →ₚ[ℂ] ℂ) (x y : X) (a b : Fin m) :
    playerTwoMomentCorrelation m τ x y a b = (τ (playerGen x a * playerGen y b)).re :=
  rfl

/-- Two-moment correlation table
$p(a, b \mid x, y) = \mathrm{Re}\,\tau_B(q(e(a \mid x) e(b \mid y)))$ associated with a unital
$*$-algebra homomorphism $q : C^*(X \mid m) \to_{\star\mathrm{alg}} B$ and a positive linear
functional $\tau_B$ on $B$. -/
def quotientTwoMomentCorrelation {X B : Type*} [CStarAlgebra B] [PartialOrder B]
    (m : ℕ) [NeZero m] (q : PlayerAlgebra X m →⋆ₐ[ℂ] B)
    (τ : B →ₚ[ℂ] ℂ) : BipartiteCorrelation X X (Fin m) (Fin m) :=
  fun x y a b ↦ (τ (q (playerGen x a * playerGen y b))).re

@[simp, grind =]
theorem quotientTwoMomentCorrelation_apply {X B : Type*} [CStarAlgebra B] [PartialOrder B]
    (m : ℕ) [NeZero m] (q : PlayerAlgebra X m →⋆ₐ[ℂ] B)
    (τ : B →ₚ[ℂ] ℂ) (x y : X) (a b : Fin m) :
    quotientTwoMomentCorrelation m q τ x y a b = (τ (q (playerGen x a * playerGen y b))).re :=
  rfl

lemma isSynchronousCorrelation_playerTwoMomentCorrelation {X : Type*} (m : ℕ) [NeZero m]
    (τ : PlayerAlgebra X m →ₚ[ℂ] ℂ) :
    IsSynchronousCorrelation (playerTwoMomentCorrelation m τ) := by
  intro x a b hab
  rw [playerTwoMomentCorrelation_apply, (isCompletePVM_playerGen x).2.1 a b hab, map_zero,
    Complex.zero_re]

lemma isSynchronousCorrelation_quotientTwoMomentCorrelation {X B : Type*} [CStarAlgebra B]
    [PartialOrder B] (m : ℕ) [NeZero m]
    (q : PlayerAlgebra X m →⋆ₐ[ℂ] B) (τ : B →ₚ[ℂ] ℂ) :
    IsSynchronousCorrelation (quotientTwoMomentCorrelation m q τ) := by
  intro x a b hab
  rw [quotientTwoMomentCorrelation_apply, (isCompletePVM_playerGen x).2.1 a b hab, map_zero,
    map_zero, Complex.zero_re]

/-- For any tracial state $\tau$ on $C^*(X \mid m)$, every two-moment $\tau(e(a \mid x)e(b \mid y))$
is nonnegative real, so taking the real part in `playerTwoMomentCorrelation` loses no information.
-/
theorem tracialState_playerGen_mul_eq_ofReal {X : Type*} {m : ℕ} [NeZero m]
    {τ : PlayerAlgebra X m →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (x y : X) (a b : Fin m) :
    0 ≤ τ (playerGen x a * playerGen y b) ∧
      ((playerTwoMomentCorrelation m τ x y a b : ℝ) : ℂ) =
        τ (playerGen x a * playerGen y b) := by
  have heq : τ (playerGen x a * playerGen y b) =
      τ (star (playerGen y b * playerGen x a) * (playerGen y b * playerGen x a)) := by
    calc τ (playerGen x a * playerGen y b)
        = τ ((playerGen x a * playerGen x a) * (playerGen y b * playerGen y b)) := by
          rw [playerGen_mul_self, playerGen_mul_self]
      _ = τ (playerGen x a * (playerGen x a * playerGen y b * playerGen y b)) := by
          simp only [mul_assoc]
      _ = τ ((playerGen x a * playerGen y b * playerGen y b) * playerGen x a) :=
          hτ.map_mul_comm _ _
      _ = τ (star (playerGen y b * playerGen x a) * (playerGen y b * playerGen x a)) := by
          simp only [star_mul, star_playerGen, mul_assoc]
  have hnn : 0 ≤ τ (playerGen x a * playerGen y b) := by
    rw [heq]
    exact τ.map_nonneg (star_mul_self_nonneg _)
  exact ⟨hnn, Complex.ext rfl (by simpa [Complex.ofReal_im] using (Complex.nonneg_iff.mp hnn).2)⟩

end SynchronousCorrelationDefs

section GNSRightAction

/-- Tomita modular conjugation $J : [a] \mapsto [a^*]$ on the GNS Hilbert space of a tracial
state $\tau$. -/
def gnsModularConj {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState) : τ.GNS →ₗᵢ⋆[ℂ] τ.GNS :=
  LinearMap.extendOfIsometry
    { toFun := fun a ↦ τ.toGNS (star a)
      map_add' := fun a b ↦ by rw [star_add, map_add]
      map_smul' := fun c a ↦ by rw [star_smul, map_smul]; rfl }
    (e := τ.toGNS.toLinearMap)
    τ.denseRange_toGNS
    (fun a ↦ by
      have hsq : (‖τ.toGNS (star a)‖ ^ 2 : ℂ) = (‖τ.toGNS a‖ ^ 2 : ℂ) := by
        simp only [PositiveLinearMap.toGNS_apply, UniformSpace.Completion.norm_coe,
          PositiveLinearMap.preGNS_norm_sq, PositiveLinearMap.ofPreGNS_toPreGNS, star_star]
        exact hτ.map_mul_comm a (star a)
      have hsq_r : ‖τ.toGNS (star a)‖ ^ 2 = ‖τ.toGNS a‖ ^ 2 := by exact_mod_cast hsq
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_r)

/-- Right GNS multiplication operator $R(a) = J L(a^*) J$ on the GNS Hilbert space of a tracial
state $\tau$. -/
def gnsRightOp {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState) (a : A) : τ.GNS →L[ℂ] τ.GNS :=
  (gnsModularConj τ hτ).toContinuousLinearMap.comp
    ((τ.gnsStarAlgHom (star a)).comp (gnsModularConj τ hτ).toContinuousLinearMap)

lemma gnsStarAlgHom_apply_gnsVector {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (a : A) :
    τ.gnsStarAlgHom a τ.gnsVector = τ.toGNS a := by
  rw [PositiveLinearMap.toGNS_apply]
  exact τ.gnsNonUnitalStarAlgHom_apply_gnsVector a

lemma gnsModularConj_gnsStarAlgHom {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState) (a : A) :
    gnsModularConj τ hτ (τ.gnsStarAlgHom a τ.gnsVector) =
      τ.gnsStarAlgHom (star a) τ.gnsVector := by
  rw [gnsStarAlgHom_apply_gnsVector, gnsStarAlgHom_apply_gnsVector]
  exact LinearMap.extendOfIsometry_eq _ _ _ a

lemma gnsModularConj_involutive {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState) (ξ : τ.GNS) :
    gnsModularConj τ hτ (gnsModularConj τ hτ ξ) = ξ := by
  refine τ.denseRange_gnsStarAlgHom_gnsVector.induction ?_
    (isClosed_eq ((gnsModularConj τ hτ).continuous.comp (gnsModularConj τ hτ).continuous)
      continuous_id) ξ
  rintro _ ⟨a, rfl⟩
  rw [gnsModularConj_gnsStarAlgHom, gnsModularConj_gnsStarAlgHom, star_star]

lemma gnsModularConj_inner {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState) (ξ η : τ.GNS) :
    ⟪gnsModularConj τ hτ ξ, gnsModularConj τ hτ η⟫_ℂ = ⟪η, ξ⟫_ℂ := by
  refine τ.denseRange_gnsStarAlgHom_gnsVector.induction ?_
    (isClosed_eq ((gnsModularConj τ hτ).continuous.inner continuous_const)
      (continuous_const.inner continuous_id)) ξ
  rintro _ ⟨a, rfl⟩
  refine τ.denseRange_gnsStarAlgHom_gnsVector.induction ?_
    (isClosed_eq (continuous_const.inner (gnsModularConj τ hτ).continuous)
      (continuous_id.inner continuous_const)) η
  rintro _ ⟨b, rfl⟩
  rw [gnsModularConj_gnsStarAlgHom, gnsModularConj_gnsStarAlgHom,
    τ.inner_gnsStarAlgHom_gnsVector, τ.inner_gnsStarAlgHom_gnsVector, star_star, hτ.map_mul_comm]

lemma gnsRightOp_gnsStarAlgHom {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState) (a b : A) :
    gnsRightOp τ hτ a (τ.gnsStarAlgHom b τ.gnsVector) =
      τ.gnsStarAlgHom (b * a) τ.gnsVector := by
  change gnsModularConj τ hτ
      (τ.gnsStarAlgHom (star a) (gnsModularConj τ hτ (τ.gnsStarAlgHom b τ.gnsVector))) =
    τ.gnsStarAlgHom (b * a) τ.gnsVector
  rw [gnsModularConj_gnsStarAlgHom, ← mul_apply_eq_comp, ← map_mul,
    gnsModularConj_gnsStarAlgHom, star_mul, star_star, star_star]

lemma gnsRightOp_gnsVector {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState) (a : A) :
    gnsRightOp τ hτ a τ.gnsVector = τ.gnsStarAlgHom a τ.gnsVector := by
  simpa [map_one] using gnsRightOp_gnsStarAlgHom τ hτ a 1

lemma gnsRightOp_star {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState) (a : A) :
    gnsRightOp τ hτ (star a) = star (gnsRightOp τ hτ a) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  intro ξ η
  calc ⟪gnsRightOp τ hτ (star a) ξ, η⟫_ℂ
      = ⟪gnsModularConj τ hτ η, τ.gnsStarAlgHom a (gnsModularConj τ hτ ξ)⟫_ℂ := by
        change ⟪gnsModularConj τ hτ
            (τ.gnsStarAlgHom (star (star a)) (gnsModularConj τ hτ ξ)), η⟫_ℂ = _
        rw [star_star, ← gnsModularConj_inner, gnsModularConj_involutive]
    _ = ⟪τ.gnsStarAlgHom (star a) (gnsModularConj τ hτ η), gnsModularConj τ hτ ξ⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star]
    _ = ⟪ξ, gnsRightOp τ hτ a η⟫_ℂ := by
        change _ = ⟪ξ, gnsModularConj τ hτ
          (τ.gnsStarAlgHom (star a) (gnsModularConj τ hτ η))⟫_ℂ
        rw [← gnsModularConj_inner, gnsModularConj_involutive]

lemma gnsRightOp_mul {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState) (a b : A) :
    gnsRightOp τ hτ a * gnsRightOp τ hτ b = gnsRightOp τ hτ (b * a) := by
  ext ξ
  change gnsModularConj τ hτ (τ.gnsStarAlgHom (star a) (gnsModularConj τ hτ
      (gnsModularConj τ hτ (τ.gnsStarAlgHom (star b) (gnsModularConj τ hτ ξ))))) =
    gnsModularConj τ hτ (τ.gnsStarAlgHom (star (b * a)) (gnsModularConj τ hτ ξ))
  rw [gnsModularConj_involutive, ← mul_apply_eq_comp, ← map_mul, star_mul]

@[simp]
lemma gnsRightOp_zero {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState) :
    gnsRightOp τ hτ 0 = 0 := by
  ext ξ
  change gnsModularConj τ hτ (τ.gnsStarAlgHom (star (0 : A)) (gnsModularConj τ hτ ξ)) = 0
  simp

lemma gnsStarAlgHom_comm_gnsRightOp {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState) (a b : A) :
    τ.gnsStarAlgHom a * gnsRightOp τ hτ b = gnsRightOp τ hτ b * τ.gnsStarAlgHom a := by
  ext ξ
  refine τ.denseRange_gnsStarAlgHom_gnsVector.induction ?_
    (isClosed_eq (τ.gnsStarAlgHom a * gnsRightOp τ hτ b).continuous
      (gnsRightOp τ hτ b * τ.gnsStarAlgHom a).continuous) ξ
  rintro _ ⟨c, rfl⟩
  calc (τ.gnsStarAlgHom a * gnsRightOp τ hτ b) (τ.gnsStarAlgHom c τ.gnsVector)
      = τ.gnsStarAlgHom a (gnsRightOp τ hτ b (τ.gnsStarAlgHom c τ.gnsVector)) := rfl
    _ = τ.gnsStarAlgHom a (τ.gnsStarAlgHom (c * b) τ.gnsVector) := by
        rw [gnsRightOp_gnsStarAlgHom]
    _ = τ.gnsStarAlgHom (a * c * b) τ.gnsVector := by
        rw [← mul_apply_eq_comp, ← map_mul, mul_assoc]
    _ = gnsRightOp τ hτ b (τ.gnsStarAlgHom (a * c) τ.gnsVector) := by
        rw [gnsRightOp_gnsStarAlgHom]
    _ = (gnsRightOp τ hτ b * τ.gnsStarAlgHom a) (τ.gnsStarAlgHom c τ.gnsVector) := by
        rw [map_mul]
        rfl

end GNSRightAction

section CommutingTraceCharacterization

lemma isCompletePVM_toSystem {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {m : ℕ}
    {E : X → Fin m → H →L[ℂ] H} (hE : ∀ x, IsCompletePVM (E x)) :
    IsCompletePVMSystem H E :=
  ⟨fun x a ↦ (hE x).1 a, fun x a₁ a₂ hne ↦ (hE x).2.1 a₁ a₂ hne, fun x ↦ (hE x).2.2⟩

lemma isCompletePVMSystem_toPVM {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {m : ℕ}
    {E : X → Fin m → H →L[ℂ] H} (hE : IsCompletePVMSystem H E) (x : X) :
    IsCompletePVM (E x) :=
  ⟨hE.1 x, hE.2.1 x, hE.2.2 x⟩

/-- Forward GNS + Tomita modular conjugation construction: any tracial state `τ` on
`PlayerAlgebra X m` (`X : Type`) produces a synchronous commuting-operator correlation equal to
`playerTwoMomentCorrelation m τ`. -/
theorem mem_synchronousCommutingCorrelations_of_isTracialState {X : Type} (m : ℕ) [NeZero m]
    {τ : PlayerAlgebra X m →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) :
    playerTwoMomentCorrelation m τ ∈ SynchronousCommutingCorrelations X m := by
  refine ⟨?_, isSynchronousCorrelation_playerTwoMomentCorrelation m τ⟩
  let L := τ.gnsStarAlgHom
  let R := gnsRightOp τ hτ
  let Ω := τ.gnsVector
  have hR_sum : ∀ x : X, ∑ b : Fin m, R (playerGen x b) = 1 := fun x ↦ by
    ext ξ
    rw [sum_apply, one_apply_eq_self]
    have hsum_op : ∑ b : Fin m, τ.gnsStarAlgHom (star (playerGen x b)) = 1 := by
      rw [← map_sum, ← star_sum, (isCompletePVM_playerGen x).2.2, star_one, map_one]
    calc (∑ b : Fin m, R (playerGen x b) ξ)
        = gnsModularConj τ hτ (∑ b : Fin m,
            (τ.gnsStarAlgHom (star (playerGen x b))) (gnsModularConj τ hτ ξ)) := by
          rw [map_sum]
          rfl
      _ = gnsModularConj τ hτ (gnsModularConj τ hτ ξ) := by
          rw [← sum_apply, hsum_op, one_apply_eq_self]
      _ = ξ := gnsModularConj_involutive τ hτ ξ
  have hF_sys : IsCompletePVMSystem τ.GNS (fun y b ↦ R (playerGen y b)) := by
    refine ⟨fun y b ↦ ⟨?_, ?_⟩, fun y b₁ b₂ hne ↦ ?_, hR_sum⟩
    · change R (playerGen y b) * R (playerGen y b) = R (playerGen y b)
      rw [gnsRightOp_mul, (isCompletePVM_playerGen y).1 b |>.isIdempotentElem.eq]
    · change star (R (playerGen y b)) = R (playerGen y b)
      rw [← gnsRightOp_star, (isCompletePVM_playerGen y).1 b |>.isSelfAdjoint.star_eq]
    · rw [gnsRightOp_mul, (isCompletePVM_playerGen y).2.1 b₂ b₁ hne.symm, gnsRightOp_zero]
  refine ⟨τ.GNS, inferInstance, inferInstance, inferInstance,
    fun x a ↦ L (playerGen x a), fun y b ↦ R (playerGen y b), Ω,
    isCompletePVM_toSystem (fun x ↦ isCompletePVM_map L (isCompletePVM_playerGen x)),
    hF_sys, fun x y a b ↦ gnsStarAlgHom_comm_gnsRightOp τ hτ _ _,
    τ.norm_gnsVector hτ.map_one, ?_⟩
  ext x y a b
  rw [pvmCorrelationTable_apply, playerTwoMomentCorrelation_apply]
  congr 1
  symm
  change ⟪Ω, L (playerGen x a) (R (playerGen y b) Ω)⟫_ℂ = τ (playerGen x a * playerGen y b)
  have hΩ1 : Ω = L 1 Ω := by
    change τ.gnsVector = τ.gnsStarAlgHom 1 τ.gnsVector
    rw [map_one]
    rfl
  rw [gnsRightOp_gnsVector]
  nth_rw 1 [hΩ1]
  rw [← mul_apply_eq_comp, ← map_mul, τ.inner_gnsStarAlgHom_gnsVector]
  simp

lemma eq_apply_of_commute_completePVM {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {m : ℕ}
    {E F : X → Fin m → H →L[ℂ] H} (hE : IsCompletePVMSystem H E) (hF : IsCompletePVMSystem H F)
    (hcomm : ∀ x y a b, E x a * F y b = F y b * E x a) {ξ : H}
    (hsync : ∀ x a b, a ≠ b → (⟪ξ, (E x a * F x b) ξ⟫_ℂ).re = 0)
    (x : X) (a : Fin m) :
    E x a ξ = F x a ξ := by
  have hproj_norm : ∀ P : H →L[ℂ] H, IsStarProjection P →
      ⟪ξ, P ξ⟫_ℂ = ((‖P ξ‖ ^ 2 : ℝ) : ℂ) := fun P hP ↦ by
    calc ⟪ξ, P ξ⟫_ℂ = ⟪ξ, (star P) (P ξ)⟫_ℂ := by
          rw [hP.isSelfAdjoint.star_eq]
          exact congrArg (⟪ξ, ·⟫_ℂ) (DFunLike.congr_fun hP.isIdempotentElem.eq ξ).symm
      _ = ((‖P ξ‖ ^ 2 : ℝ) : ℂ) := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
            inner_self_eq_norm_sq_to_K]
          norm_cast
  have hEF_proj : ∀ y c d, IsStarProjection (E y c * F y d) := fun y c d ↦
    ⟨by change (E y c * F y d) * (E y c * F y d) = E y c * F y d
        calc (E y c * F y d) * (E y c * F y d)
            = E y c * (F y d * E y c) * F y d := by simp [mul_assoc]
          _ = (E y c * E y c) * (F y d * F y d) := by rw [← hcomm y y c d]; simp [mul_assoc]
          _ = E y c * F y d := by
              rw [(hE.1 y c).isIdempotentElem.eq, (hF.1 y d).isIdempotentElem.eq],
     by change star (E y c * F y d) = E y c * F y d
        rw [star_mul, (hE.1 y c).isSelfAdjoint.star_eq, (hF.1 y d).isSelfAdjoint.star_eq,
          hcomm y y c d]⟩
  have hEF_zero : ∀ c d, c ≠ d → (E x c * F x d) ξ = 0 := fun c d hcd ↦ by
    have hre : ‖(E x c * F x d) ξ‖ ^ 2 = (⟪ξ, (E x c * F x d) ξ⟫_ℂ).re := by
      rw [hproj_norm (E x c * F x d) (hEF_proj x c d), Complex.ofReal_re]
    rw [hsync x c d hcd] at hre
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hre)
  have hdiag : (⟪ξ, (E x a * F x a) ξ⟫_ℂ).re = ‖E x a ξ‖ ^ 2 := by
    have h1 : E x a = ∑ b : Fin m, E x a * F x b := by
      rw [← Finset.mul_sum, hF.2.2 x, mul_one]
    have h2 : (⟪ξ, E x a ξ⟫_ℂ).re = ∑ b : Fin m, (⟪ξ, (E x a * F x b) ξ⟫_ℂ).re := by
      conv_lhs => rw [h1]
      simp only [sum_apply, inner_sum, Complex.re_sum]
    have h3 : (∑ b : Fin m, (⟪ξ, (E x a * F x b) ξ⟫_ℂ).re) =
        (⟪ξ, (E x a * F x a) ξ⟫_ℂ).re :=
      Finset.sum_eq_single a
        (fun b _ hba ↦ by rw [hEF_zero a b hba.symm, inner_zero_right, Complex.zero_re])
        (fun ha ↦ (ha (Finset.mem_univ a)).elim)
    rw [hproj_norm (E x a) (hE.1 x a), Complex.ofReal_re] at h2
    exact (h2.trans h3).symm
  have hdiagF : (⟪ξ, (E x a * F x a) ξ⟫_ℂ).re = ‖F x a ξ‖ ^ 2 := by
    have h1 : F x a = ∑ b : Fin m, E x b * F x a := by
      rw [← Finset.sum_mul, hE.2.2 x, one_mul]
    have h2 : (⟪ξ, F x a ξ⟫_ℂ).re = ∑ b : Fin m, (⟪ξ, (E x b * F x a) ξ⟫_ℂ).re := by
      conv_lhs => rw [h1]
      simp only [sum_apply, inner_sum, Complex.re_sum]
    have h3 : (∑ b : Fin m, (⟪ξ, (E x b * F x a) ξ⟫_ℂ).re) =
        (⟪ξ, (E x a * F x a) ξ⟫_ℂ).re :=
      Finset.sum_eq_single a
        (fun b _ hba ↦ by rw [hEF_zero b a hba, inner_zero_right, Complex.zero_re])
        (fun ha ↦ (ha (Finset.mem_univ a)).elim)
    rw [hproj_norm (F x a) (hF.1 x a), Complex.ofReal_re] at h2
    exact (h2.trans h3).symm
  have hcross : (⟪E x a ξ, F x a ξ⟫_ℂ).re = (⟪ξ, (E x a * F x a) ξ⟫_ℂ).re := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      (hE.1 x a).isSelfAdjoint.star_eq, ← mul_apply_eq_comp]
  have hnorm_sub : ‖E x a ξ - F x a ξ‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ) (E x a ξ) (F x a ξ), RCLike.re_eq_complex_re,
      ← hdiag, ← hdiagF, hcross]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sub))

private def genProd {X : Type*} (m : ℕ) [NeZero m] :
    List (X × Fin m) → PlayerAlgebra X m
  | [] => 1
  | (x, a) :: xs => playerGen x a * genProd m xs

private lemma genProd_mem_adjoin {X : Type*} (m : ℕ) [NeZero m] (L : List (X × Fin m)) :
    genProd m L ∈ StarAlgebra.adjoin ℂ (playerAlgebraGenSet X m) := by
  induction L with
  | nil => exact (StarAlgebra.adjoin ℂ (playerAlgebraGenSet X m)).one_mem
  | cons p xs ih =>
    exact (StarAlgebra.adjoin ℂ (playerAlgebraGenSet X m)).mul_mem
      (StarAlgebra.subset_adjoin (R := ℂ) (playerAlgebraGenSet X m) ⟨p.1, p.2, rfl⟩) ih

private lemma genProd_append {X : Type*} (m : ℕ) [NeZero m]
    (L₁ L₂ : List (X × Fin m)) :
    genProd m (L₁ ++ L₂) = genProd m L₁ * genProd m L₂ := by
  induction L₁ with
  | nil => simp [genProd]
  | cons p xs ih => simp [genProd, ih, mul_assoc]

private lemma star_genProd {X : Type*} (m : ℕ) [NeZero m] (L : List (X × Fin m)) :
    star (genProd m L) = genProd m L.reverse := by
  induction L with
  | nil => simp [genProd]
  | cons p xs ih =>
    rw [genProd, star_mul, ih, (isCompletePVM_playerGen p.1).1 p.2 |>.isSelfAdjoint.star_eq,
      List.reverse_cons, genProd_append, genProd, genProd, mul_one]

private lemma adjoin_eq_span_genProd {X : Type*} (m : ℕ) [NeZero m] :
    (StarAlgebra.adjoin ℂ (playerAlgebraGenSet X m)).toSubalgebra.toSubmodule =
      Submodule.span ℂ (Set.range (genProd m)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · let W : Submodule ℂ (PlayerAlgebra X m) := Submodule.span ℂ (Set.range (genProd m))
    let S' : StarSubalgebra ℂ (PlayerAlgebra X m) :=
      { carrier := W
        add_mem' := W.add_mem
        zero_mem' := W.zero_mem
        mul_mem' := fun {u v} hu hv ↦ by
          change u ∈ W at hu
          change v ∈ W at hv
          induction hu using Submodule.span_induction with
          | mem x hx =>
            rcases hx with ⟨L₁, rfl⟩
            induction hv using Submodule.span_induction with
            | mem y hy =>
              rcases hy with ⟨L₂, rfl⟩
              rw [← genProd_append]
              exact Submodule.subset_span ⟨L₁ ++ L₂, rfl⟩
            | zero => simp [W.zero_mem]
            | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact W.add_mem ih₁ ih₂
            | smul c y _ ih => rw [mul_smul_comm]; exact W.smul_mem c ih
          | zero => simp [W.zero_mem]
          | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact W.add_mem ih₁ ih₂
          | smul c x _ ih => rw [smul_mul_assoc]; exact W.smul_mem c ih
        algebraMap_mem' := fun c ↦ by
          rw [Algebra.algebraMap_eq_smul_one]
          exact W.smul_mem c (Submodule.subset_span ⟨[], rfl⟩)
        star_mem' := fun {u} hu ↦ by
          change u ∈ W at hu
          induction hu using Submodule.span_induction with
          | mem x hx =>
            rcases hx with ⟨L, rfl⟩
            rw [star_genProd]
            exact Submodule.subset_span ⟨L.reverse, rfl⟩
          | zero => simp [W.zero_mem]
          | add x₁ x₂ _ _ ih₁ ih₂ => rw [star_add]; exact W.add_mem ih₁ ih₂
          | smul c x _ ih =>
            have hsc : star (c • x) = star c • star x := star_smul c x
            rw [hsc]
            exact W.smul_mem (star c) ih }
    have hle : StarAlgebra.adjoin ℂ (playerAlgebraGenSet X m) ≤ S' := by
      refine StarAlgebra.adjoin_le ?_
      rintro _ ⟨x, a, rfl⟩
      exact Submodule.subset_span ⟨[(x, a)], by simp [genProd]⟩
    exact hle
  · rintro _ ⟨L, rfl⟩
    exact genProd_mem_adjoin m L

private def listProdCLM {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {m : ℕ}
    (E : X → Fin m → H →L[ℂ] H) : List (X × Fin m) → (H →L[ℂ] H)
  | [] => 1
  | (x, a) :: xs => E x a * listProdCLM E xs

private def listRevProdCLM {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {m : ℕ}
    (F : X → Fin m → H →L[ℂ] H) : List (X × Fin m) → (H →L[ℂ] H)
  | [] => 1
  | (x, a) :: xs => listRevProdCLM F xs * F x a

private lemma listProdCLM_append {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {m : ℕ} (E : X → Fin m → H →L[ℂ] H) (L₁ L₂ : List (X × Fin m)) :
    listProdCLM E (L₁ ++ L₂) = listProdCLM E L₁ * listProdCLM E L₂ := by
  induction L₁ with
  | nil => simp [listProdCLM]
  | cons p xs ih => simp [listProdCLM, ih, mul_assoc]

private lemma listRevProdCLM_append {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {m : ℕ} (F : X → Fin m → H →L[ℂ] H) (L₁ L₂ : List (X × Fin m)) :
    listRevProdCLM F (L₁ ++ L₂) = listRevProdCLM F L₂ * listRevProdCLM F L₁ := by
  induction L₁ with
  | nil => simp [listRevProdCLM]
  | cons p xs ih => simp [listRevProdCLM, ih, mul_assoc]

private lemma star_listProdCLM {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {m : ℕ} (E : X → Fin m → H →L[ℂ] H)
    (hE : ∀ x a, IsStarProjection (E x a)) (L : List (X × Fin m)) :
    star (listProdCLM E L) = listProdCLM E L.reverse := by
  induction L with
  | nil => simp [listProdCLM]
  | cons p xs ih =>
    rw [listProdCLM, star_mul, ih, (hE p.1 p.2).isSelfAdjoint.star_eq, List.reverse_cons,
      listProdCLM_append, listProdCLM, listProdCLM, mul_one]

private lemma star_listRevProdCLM {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {m : ℕ} (F : X → Fin m → H →L[ℂ] H)
    (hF : ∀ y b, IsStarProjection (F y b)) (L : List (X × Fin m)) :
    star (listRevProdCLM F L) = listRevProdCLM F L.reverse := by
  induction L with
  | nil => simp [listRevProdCLM]
  | cons p xs ih =>
    rw [listRevProdCLM, star_mul, ih, (hF p.1 p.2).isSelfAdjoint.star_eq, List.reverse_cons,
      listRevProdCLM_append, listRevProdCLM, listRevProdCLM, one_mul]

private lemma commute_listRevProdCLM {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {m : ℕ} (E F : X → Fin m → H →L[ℂ] H)
    (hcomm : ∀ x y a b, E x a * F y b = F y b * E x a) (x : X) (a : Fin m)
    (L : List (X × Fin m)) :
    E x a * listRevProdCLM F L = listRevProdCLM F L * E x a := by
  induction L with
  | nil => simp [listRevProdCLM]
  | cons p xs ih =>
    rw [listRevProdCLM, ← mul_assoc, ih, mul_assoc, hcomm x p.1 a p.2, ← mul_assoc]

private lemma listProdCLM_apply_eq_listRevProdCLM {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {m : ℕ} (E F : X → Fin m → H →L[ℂ] H)
    (hcomm : ∀ x y a b, E x a * F y b = F y b * E x a) {ξ : H}
    (heq : ∀ x a, E x a ξ = F x a ξ) (L : List (X × Fin m)) :
    listProdCLM E L ξ = listRevProdCLM F L ξ := by
  induction L with
  | nil => rfl
  | cons p xs ih =>
    rw [listProdCLM, listRevProdCLM, mul_apply_eq_comp, mul_apply_eq_comp, ih,
      ← mul_apply_eq_comp, commute_listRevProdCLM E F hcomm p.1 p.2 xs,
      mul_apply_eq_comp, heq p.1 p.2]

private lemma map_genProd {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {m : ℕ} [NeZero m] (π : PlayerAlgebra X m →⋆ₐ[ℂ] (H →L[ℂ] H))
    (L : List (X × Fin m)) :
    π (genProd m L) = listProdCLM (fun x a ↦ π (playerGen x a)) L := by
  induction L with
  | nil => simp [genProd, listProdCLM]
  | cons p xs ih => simp [genProd, listProdCLM, ih]

lemma isTracialState_vectorState_of_commute {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {m : ℕ} [NeZero m]
    (π : PlayerAlgebra X m →⋆ₐ[ℂ] (H →L[ℂ] H)) (F : X → Fin m → H →L[ℂ] H)
    (hF : ∀ y b, IsStarProjection (F y b))
    (hcomm : ∀ x y a b, π (playerGen x a) * F y b = F y b * π (playerGen x a))
    {ξ : H} (hξ : ‖ξ‖ = 1) (heq : ∀ x a, π (playerGen x a) ξ = F x a ξ) :
    (vectorPositiveMap π ξ).IsTracialState := by
  let τ : PlayerAlgebra X m →ₚ[ℂ] ℂ := vectorPositiveMap π ξ
  change τ.IsTracialState
  let E : X → Fin m → H →L[ℂ] H := fun x a ↦ π (playerGen x a)
  have hE : ∀ x a, IsStarProjection (E x a) := fun x a ↦
    ⟨by change π (playerGen x a) * π (playerGen x a) = π (playerGen x a)
        rw [← map_mul, (isCompletePVM_playerGen x).1 a |>.isIdempotentElem.eq],
     by change star (π (playerGen x a)) = π (playerGen x a)
        rw [← map_star, (isCompletePVM_playerGen x).1 a |>.isSelfAdjoint.star_eq]⟩
  have hgen_comm : ∀ L₁ L₂ : List (X × Fin m),
      τ (genProd m L₁ * genProd m L₂) = τ (genProd m L₂ * genProd m L₁) := by
    intro L₁ L₂
    change ⟪ξ, π (genProd m L₁ * genProd m L₂) ξ⟫_ℂ =
      ⟪ξ, π (genProd m L₂ * genProd m L₁) ξ⟫_ℂ
    rw [← genProd_append, ← genProd_append, map_genProd, map_genProd]
    calc ⟪ξ, listProdCLM E (L₁ ++ L₂) ξ⟫_ℂ
        = ⟪ξ, (listProdCLM E L₁ * listProdCLM E L₂) ξ⟫_ℂ := by rw [listProdCLM_append]
      _ = ⟪(star (listProdCLM E L₁)) ξ, listProdCLM E L₂ ξ⟫_ℂ := by
          rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
            ← ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪listProdCLM E L₁.reverse ξ, listProdCLM E L₂ ξ⟫_ℂ := by rw [star_listProdCLM E hE]
      _ = ⟪listRevProdCLM F L₁.reverse ξ, listRevProdCLM F L₂ ξ⟫_ℂ := by
          rw [listProdCLM_apply_eq_listRevProdCLM E F hcomm heq L₁.reverse,
            listProdCLM_apply_eq_listRevProdCLM E F hcomm heq L₂]
      _ = ⟪(star (listRevProdCLM F L₁)) ξ, listRevProdCLM F L₂ ξ⟫_ℂ := by
          rw [star_listRevProdCLM F hF]
      _ = ⟪ξ, (listRevProdCLM F L₁ * listRevProdCLM F L₂) ξ⟫_ℂ := by
          rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪ξ, listRevProdCLM F (L₂ ++ L₁) ξ⟫_ℂ := by rw [listRevProdCLM_append]
      _ = ⟪ξ, listProdCLM E (L₂ ++ L₁) ξ⟫_ℂ := by
          rw [listProdCLM_apply_eq_listRevProdCLM E F hcomm heq (L₂ ++ L₁)]
  have hspan_comm : ∀ u v : PlayerAlgebra X m,
      u ∈ Submodule.span ℂ (Set.range (genProd m)) →
      v ∈ Submodule.span ℂ (Set.range (genProd m)) →
      τ (u * v) = τ (v * u) := by
    intro u v hu hv
    induction hu using Submodule.span_induction generalizing v with
    | mem x hx =>
      rcases hx with ⟨L₁, rfl⟩
      induction hv using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨L₂, rfl⟩
        exact hgen_comm L₁ L₂
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add, add_mul, map_add, map_add, ih₁, ih₂]
      | smul c y _ ih => rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, ih]
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul, mul_add, map_add, map_add, @ih₁ v hv, @ih₂ v hv]
    | smul c x _ ih => rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, @ih v hv]
  have hadj_comm : ∀ u v : PlayerAlgebra X m,
      u ∈ StarAlgebra.adjoin ℂ (playerAlgebraGenSet X m) →
      v ∈ StarAlgebra.adjoin ℂ (playerAlgebraGenSet X m) →
      τ (u * v) = τ (v * u) := fun u v hu hv ↦
    hspan_comm u v ((adjoin_eq_span_genProd m) ▸ hu) ((adjoin_eq_span_genProd m) ▸ hv)
  have hτ_cont : Continuous τ := by
    refine AddMonoidHomClass.continuous_of_bound τ 1 fun u ↦ ?_
    change ‖⟪ξ, π u ξ⟫_ℂ‖ ≤ 1 * ‖u‖
    rw [one_mul]
    calc ‖⟪ξ, π u ξ⟫_ℂ‖ ≤ ‖ξ‖ * ‖π u ξ‖ := norm_inner_le_norm _ _
      _ ≤ ‖ξ‖ * (‖π u‖ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left ((π u).le_opNorm ξ) (norm_nonneg ξ)
      _ ≤ ‖u‖ := by
          rw [hξ, one_mul, mul_one]
          exact NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom u
  refine ⟨?_, fun u v ↦ ?_⟩
  · change ⟪ξ, π 1 ξ⟫_ℂ = 1
    rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hξ]
    simp
  · have h_adj_all : ∀ x ∈ StarAlgebra.adjoin ℂ (playerAlgebraGenSet X m),
        ∀ y : PlayerAlgebra X m, τ (x * y) = τ (y * x) := by
      intro x hx
      refine (dense_adjoin_playerGen X m).induction ?_
        (isClosed_eq (hτ_cont.comp (continuous_const.mul continuous_id))
          (hτ_cont.comp (continuous_id.mul continuous_const)))
      intro y hy
      exact hadj_comm x y hx hy
    have h_all : ∀ y x : PlayerAlgebra X m, τ (x * y) = τ (y * x) := by
      intro y
      refine (dense_adjoin_playerGen X m).induction ?_
        (isClosed_eq (hτ_cont.comp (continuous_id.mul continuous_const))
          (hτ_cont.comp (continuous_const.mul continuous_id)))
      intro x hx
      exact h_adj_all x hx y
    exact h_all v u

/-- Every synchronous commuting-operator correlation `p` arises from a tracial state `τ` on
`PlayerAlgebra X m` restricted to two-moments `p(a, b | x, y) = Re τ(e(a | x) e(b | y))`. -/
theorem exists_tracialState_of_mem_synchronousCommutingCorrelations {X : Type*} (m : ℕ) [NeZero m]
    {p : BipartiteCorrelation X X (Fin m) (Fin m)}
    (hp : p ∈ SynchronousCommutingCorrelations X m) :
    ∃ τ : PlayerAlgebra X m →ₚ[ℂ] ℂ, τ.IsTracialState ∧ p = playerTwoMomentCorrelation m τ := by
  obtain ⟨⟨H, _, _, _, E, F, ξ, hE, hF, hcomm, hξ, rfl⟩, hsync⟩ := hp
  have heq : ∀ x a, E x a ξ = F x a ξ :=
    eq_apply_of_commute_completePVM hE hF hcomm hsync
  let π : PlayerAlgebra X m →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    playerAlgebraLift X m ⟨E, isCompletePVMSystem_toPVM hE⟩
  have hπ_gen : ∀ x a, π (playerGen x a) = E x a :=
    playerAlgebraLift_apply X m ⟨E, isCompletePVMSystem_toPVM hE⟩
  let τ : PlayerAlgebra X m →ₚ[ℂ] ℂ := vectorPositiveMap π ξ
  have htr : τ.IsTracialState :=
    isTracialState_vectorState_of_commute π F (fun y b ↦ hF.1 y b)
      (fun x y a b ↦ by rw [hπ_gen x a]; exact hcomm x y a b) hξ
      (fun x a ↦ by rw [hπ_gen x a]; exact heq x a)
  refine ⟨τ, htr, ?_⟩
  ext x y a b
  rw [pvmCorrelationTable_apply, playerTwoMomentCorrelation_apply]
  congr 1
  change ⟪ξ, (E x a * F y b) ξ⟫_ℂ = ⟪ξ, π (playerGen x a * playerGen y b) ξ⟫_ℂ
  rw [map_mul, hπ_gen x a, hπ_gen y b, mul_apply_eq_comp, mul_apply_eq_comp, heq y b]

/-- A correlation $p : X \times X \times \mathrm{Fin}\, m \times \mathrm{Fin}\, m \to \mathbb{R}$
lies in $C_{qc}^s(X \mid m)$ if and only if there exists a tracial state $\tau$ on
$C^*(X \mid m)$ such that $p(a, b \mid x, y) = \mathrm{Re}\,\tau(e(a \mid x) e(b \mid y))$. -/
theorem mem_synchronousCommutingCorrelations_iff_exists_tracialState {X : Type} (m : ℕ)
    [NeZero m] (p : BipartiteCorrelation X X (Fin m) (Fin m)) :
    p ∈ SynchronousCommutingCorrelations X m ↔
      ∃ τ : PlayerAlgebra X m →ₚ[ℂ] ℂ, τ.IsTracialState ∧ p = playerTwoMomentCorrelation m τ :=
  ⟨exists_tracialState_of_mem_synchronousCommutingCorrelations m,
    by rintro ⟨τ, htr, rfl⟩; exact mem_synchronousCommutingCorrelations_of_isTracialState m htr⟩

end CommutingTraceCharacterization

end Papers.arxiv_2209_07940

end
