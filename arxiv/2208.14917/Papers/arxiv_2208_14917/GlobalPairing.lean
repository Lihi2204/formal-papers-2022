module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "Varadhan's Decomposition of Shift-Invariant Closed Uniform Forms
for Large Scale Interacting Systems on General Crystal Lattices", arXiv:2208.14917 (v1),
https://arxiv.org/abs/2208.14917v1. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2208_14917.CocycleSplitting
public import Papers.arxiv_2208_14917.PairingIndependence

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global Pairing, Cocycle Condition, and Symmetry

Formalizes `\label{def: pairing}`, and `\label{lem: symmetric}` of
`arXiv:2208.14917v1` (§3.1 and §4.3):
- `globalPairing` on `conservedImageMonoid` via canonically left-to-right ordered block balls;
- independence over arbitrary separated block balls in `1 < L.dim` and over left-to-right
  ordered separated block balls in `L.dim = 1` (see `PairingCounterexample.lean` for the `dim = 1`
  order-dependence erratum);
- additive `2`-cocycle condition `\label{prop: cocycle}`;
- symmetry of `globalPairing` for `1 < L.dim`.
-/

@[expose] public section
universe u v w uS
namespace Papers.arxiv_2208_14917
open SymMultigraph Multiplicative

section GlobalPairing
variable {S : Type uS} {I : Interaction S} {base : S}
  {G : Type w} [CommGroup G] [Group.FG G] {L : CrystalLattice.{u, v, w} G}

/-- Global pairing `h_f(α, β)` defined on `conservedImageMonoid I base` using canonically
left-to-right ordered separated block balls along axis `0`. -/
noncomputable def globalPairing (C : BlockCoordinate L L.dim)
    (f : PointedConfig S base L.toSymMultigraph.V → ℝ) (R : ℕ)
    (α β : conservedImageMonoid I base) : ℝ := by
  classical
  let k := max
    (Nat.find ((mem_conservedImageMonoid (I := I) (base := base)).mp α.2))
    (Nat.find ((mem_conservedImageMonoid (I := I) (base := base)).mp β.2))
  exact localPairing I base f
    (C.blockBall (axisShiftVert C (-((R : ℤ) + (k : ℤ) + 1))) k)
    (C.blockBall (axisShiftVert C ((R : ℤ) + (k : ℤ) + 1)) k)
    α.1 β.1

private lemma axisShift_blockDist (C : BlockCoordinate L L.dim)
    (hEE : C.IsEssentiallyEuclideanCoord) (a b : ℤ) :
    C.blockDist (axisShiftVert C a) (axisShiftVert C b) = (a - b).natAbs := by
  have hed : (C.blockDist (axisShiftVert C a) (axisShiftVert C b) : ℕ∞) =
      ∑ i : Fin L.dim,
        (C.coord (axisShiftVert C a) i - C.coord (axisShiftVert C b) i).natAbs := by
    rw [C.coe_blockDist_eq_blockEdist, BlockCoordinate.blockEdist_def, hEE,
      edist_euclideanMultigraph]
  have hnat : C.blockDist (axisShiftVert C a) (axisShiftVert C b) =
      ∑ i : Fin L.dim,
        (C.coord (axisShiftVert C a) i - C.coord (axisShiftVert C b) i).natAbs := by
    exact_mod_cast hed
  rw [hnat, Finset.sum_eq_single ⟨0, L.rank_pos⟩
    (fun i _ hi ↦ by simp [coord_axisShiftVert, hi])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp only [coord_axisShiftVert, ↓reduceIte]

section GlobalPairingProps
variable (C : BlockCoordinate L L.dim) (hIQ : I.IsIrreduciblyQuantified base)
  (hEE : C.IsEssentiallyEuclideanCoord)
  {R : ℕ} {f : PointedConfig S base L.toSymMultigraph.V → ℝ}
  (hf : IsRUniformForm R (formDiff I base L.toSymMultigraph f))

include hIQ hEE hf

/-- Independence of `localPairing` in dimension `> 1` over arbitrary separated block balls
`(D₁, D₂)`. -/
theorem localPairing_eq_of_one_lt_dim (hd : 1 < L.dim)
    {x₁ x₂ x₁' x₂' : L.toSymMultigraph.V} {r₁ r₂ r₁' r₂' k₁ k₂ : ℕ}
    (hk₁ : k₁ ≤ (C.blockBall x₁ r₁).ncard) (hk₂ : k₂ ≤ (C.blockBall x₂ r₂).ncard)
    (hk₁' : k₁ ≤ (C.blockBall x₁' r₁').ncard) (hk₂' : k₂ ≤ (C.blockBall x₂' r₂').ncard)
    (hsep : C.blockBall x₂ r₂ ⊆ Set.univ \ C.blockSetBall (C.blockBall x₁ r₁) R)
    (hsep' : C.blockBall x₂' r₂' ⊆ Set.univ \ C.blockSetBall (C.blockBall x₁' r₁') R)
    {α β : Module.Dual ℝ (ConservedSubspace I base)}
    (hα : α ∈ conservedImageCard I base k₁) (hβ : β ∈ conservedImageCard I base k₂) :
    localPairing I base f (C.blockBall x₁ r₁) (C.blockBall x₂ r₂) α β =
      localPairing I base f (C.blockBall x₁' r₁') (C.blockBall x₂' r₂') α β := by
  let D₁ := C.blockBall x₁ r₁; let D₂ := C.blockBall x₂ r₂
  let D₁' := C.blockBall x₁' r₁'; let D₂' := C.blockBall x₂' r₂'
  let k := max k₁ k₂
  obtain ⟨z, _, hzdisj⟩ := exists_far_blockBall C hEE R k
    (C.blockSetBall D₁ R ∪ C.blockSetBall D₁' R)
    (((C.blockBall_finite x₁ (r₁ + R)).subset (by rw [C.blockSetBall_blockBall])).union
      ((C.blockBall_finite x₁' (r₁' + R)).subset (by rw [C.blockSetBall_blockBall])))
  let D₂'' := C.blockBall z k
  have hD₂''_sub1 : D₂'' ⊆ Set.univ \ C.blockSetBall D₁ R := fun y hy ↦ by
    have hsub := hzdisj hy
    refine ⟨trivial, fun hm ↦ hsub.2 (C.mem_blockSetBall.mpr ⟨y, Or.inl hm, by simp⟩)⟩
  have hD₂''_sub1' : D₂'' ⊆ Set.univ \ C.blockSetBall D₁' R := fun y hy ↦ by
    have hsub := hzdisj hy
    refine ⟨trivial, fun hm ↦ hsub.2 (C.mem_blockSetBall.mpr ⟨y, Or.inr hm, by simp⟩)⟩
  have hD₂''_X1 : D₂'' ⊆ Set.univ \ L.toSymMultigraph.setBall D₁ R := fun y hy ↦
    ⟨trivial, fun hm ↦ (hD₂''_sub1 hy).2 (setBall_subset_blockSetBall C D₁ R hm)⟩
  have hY1 := (C.isConnectedSubset_compl_blockSetBall_blockBall_of_one_lt hEE hd x₁ r₁ R).2
  have hY1' := (C.isConnectedSubset_compl_blockSetBall_blockBall_of_one_lt hEE hd x₁' r₁' R).2
  have hY2'' := (C.isConnectedSubset_compl_blockSetBall_blockBall_of_one_lt hEE hd z k R).2
  have hk₁'' : k₁ ≤ D₂''.ncard :=
    (le_max_left k₁ k₂).trans (Nat.le_trans (Nat.le_succ k) (add_one_le_ncard_blockBall C z k))
  have hk₂'' : k₂ ≤ D₂''.ncard :=
    (le_max_right k₁ k₂).trans (Nat.le_trans (Nat.le_succ k) (add_one_le_ncard_blockBall C z k))
  have hstep1 : localPairing I base f D₁ D₂ α β = localPairing I base f D₁ D₂'' α β :=
    localPairing_eq_of_subset_connected_compl L.isLocallyFinite hIQ hf
      (C.blockBall_isConnectedSubset x₁ r₁) (C.blockBall_isConnectedSubset x₂ r₂)
      (C.blockBall_isConnectedSubset z k) (C.blockBall_finite x₁ r₁) (C.blockBall_finite x₂ r₂)
      (C.blockBall_finite z k) hY1 (fun y hy ↦ ⟨trivial, fun hm ↦
        hy.2 (setBall_subset_blockSetBall C D₁ R hm)⟩) hsep hD₂''_sub1
      (conservedImageCard_mono I base hk₁ hα)
      (conservedImageCard_mono I base (le_min hk₂ hk₂'') hβ)
  have hD₁_sub_D₂'' : D₁ ⊆ Set.univ \ C.blockSetBall D₂'' R := fun y hy ↦
    ⟨trivial, fun hm ↦ by
      obtain ⟨w, hw, hwy⟩ := C.mem_blockSetBall.mp hm
      exact (hD₂''_sub1 hw).2 (C.mem_blockSetBall.mpr ⟨y, hy, C.blockDist_comm y w ▸ hwy⟩)⟩
  have hD₁'_sub_D₂'' : D₁' ⊆ Set.univ \ C.blockSetBall D₂'' R := fun y hy ↦
    ⟨trivial, fun hm ↦ by
      obtain ⟨w, hw, hwy⟩ := C.mem_blockSetBall.mp hm
      exact (hD₂''_sub1' hw).2 (C.mem_blockSetBall.mpr ⟨y, hy, C.blockDist_comm y w ▸ hwy⟩)⟩
  have hD₁'_compl_D₂'' : D₁' ⊆ Set.univ \ L.toSymMultigraph.setBall D₂'' R := fun y hy ↦
    ⟨trivial, fun hm ↦ (hD₁'_sub_D₂'' hy).2 (setBall_subset_blockSetBall C D₂'' R hm)⟩
  have hdist1_2'' : (R : ℕ∞) < L.toSymMultigraph.setEdist D₁ D₂'' :=
    lt_setEdist_of_subset_compl_setBall hD₂''_X1
  have hsym1 : localPairing I base f D₁ D₂'' α β = localPairing I base f D₂'' D₁ β α :=
    localPairing_symm L.isLocallyFinite hIQ hf
      (C.blockBall_isConnectedSubset x₁ r₁) (C.blockBall_isConnectedSubset z k) hdist1_2'' α β
  have hsym2 : localPairing I base f D₂'' D₁' β α = localPairing I base f D₁' D₂'' α β :=
    localPairing_symm L.isLocallyFinite hIQ hf
      (C.blockBall_isConnectedSubset z k) (C.blockBall_isConnectedSubset x₁' r₁')
      (lt_setEdist_of_subset_compl_setBall hD₁'_compl_D₂'') β α
  have hstep2 : localPairing I base f D₂'' D₁ β α = localPairing I base f D₂'' D₁' β α :=
    localPairing_eq_of_subset_connected_compl L.isLocallyFinite hIQ hf
      (C.blockBall_isConnectedSubset z k) (C.blockBall_isConnectedSubset x₁ r₁)
      (C.blockBall_isConnectedSubset x₁' r₁') (C.blockBall_finite z k) (C.blockBall_finite x₁ r₁)
      (C.blockBall_finite x₁' r₁') hY2'' (fun y hy ↦ ⟨trivial, fun hm ↦
        hy.2 (setBall_subset_blockSetBall C D₂'' R hm)⟩) hD₁_sub_D₂'' hD₁'_sub_D₂''
      (conservedImageCard_mono I base hk₂'' hβ)
      (conservedImageCard_mono I base (le_min hk₁ hk₁') hα)
  have hstep3 : localPairing I base f D₁' D₂'' α β = localPairing I base f D₁' D₂' α β :=
    localPairing_eq_of_subset_connected_compl L.isLocallyFinite hIQ hf
      (C.blockBall_isConnectedSubset x₁' r₁') (C.blockBall_isConnectedSubset z k)
      (C.blockBall_isConnectedSubset x₂' r₂') (C.blockBall_finite x₁' r₁') (C.blockBall_finite z k)
      (C.blockBall_finite x₂' r₂') hY1' (fun y hy ↦ ⟨trivial, fun hm ↦
        hy.2 (setBall_subset_blockSetBall C D₁' R hm)⟩) hD₂''_sub1' hsep'
      (conservedImageCard_mono I base hk₁' hα)
      (conservedImageCard_mono I base (le_min hk₂'' hk₂') hβ)
  exact hstep1.trans (hsym1.trans (hstep2.trans (hsym2.trans hstep3)))

/-- Independence of `globalPairing` over arbitrary left-to-right ordered separated block balls
`(C.blockBall x₁ r₁, C.blockBall x₂ r₂)` in any dimension `L.dim ≥ 1`. -/
theorem globalPairing_eq_localPairing_of_ordered
    {x₁ x₂ : L.toSymMultigraph.V} {r₁ r₂ : ℕ}
    (hord : C.coord x₁ ⟨0, L.rank_pos⟩ + (r₁ : ℤ) + (R : ℤ) <
      C.coord x₂ ⟨0, L.rank_pos⟩ - (r₂ : ℤ))
    {α β : conservedImageMonoid I base}
    (hα : α.1 ∈ conservedImageCard I base (C.blockBall x₁ r₁).ncard)
    (hβ : β.1 ∈ conservedImageCard I base (C.blockBall x₂ r₂).ncard) :
    localPairing I base f (C.blockBall x₁ r₁) (C.blockBall x₂ r₂) α.1 β.1 =
      globalPairing C f R α β := by
  classical
  let k₁ := Nat.find ((mem_conservedImageMonoid (I := I) (base := base)).mp α.2)
  let k₂ := Nat.find ((mem_conservedImageMonoid (I := I) (base := base)).mp β.2)
  let k₀ := max k₁ k₂
  have hk₁spec : α.1 ∈ conservedImageCard I base k₁ :=
    Nat.find_spec ((mem_conservedImageMonoid (I := I) (base := base)).mp α.2)
  have hk₂spec : β.1 ∈ conservedImageCard I base k₂ :=
    Nat.find_spec ((mem_conservedImageMonoid (I := I) (base := base)).mp β.2)
  have hk₁ : k₁ ≤ (C.blockBall x₁ r₁).ncard := Nat.find_min' _ hα
  have hk₂ : k₂ ≤ (C.blockBall x₂ r₂).ncard := Nat.find_min' _ hβ
  let a₁ := axisShiftVert C (-((R : ℤ) + (k₀ : ℤ) + 1))
  let a₂ := axisShiftVert C ((R : ℤ) + (k₀ : ℤ) + 1)
  have hk₁' : k₁ ≤ (C.blockBall a₁ k₀).ncard :=
    (le_max_left k₁ k₂).trans (Nat.le_trans (Nat.le_succ k₀) (add_one_le_ncard_blockBall C a₁ k₀))
  have hk₂' : k₂ ≤ (C.blockBall a₂ k₀).ncard :=
    (le_max_right k₁ k₂).trans (Nat.le_trans (Nat.le_succ k₀) (add_one_le_ncard_blockBall C a₂ k₀))
  have hsep : C.blockBall x₂ r₂ ⊆ Set.univ \ C.blockSetBall (C.blockBall x₁ r₁) R :=
    blockBall_subset_compl_blockSetBall_of_coord0 hEE (by rw [abs_of_neg (by omega)]; omega)
  have hsep' : C.blockBall a₂ k₀ ⊆ Set.univ \ C.blockSetBall (C.blockBall a₁ k₀) R :=
    blockBall_subset_compl_blockSetBall_of_coord0 hEE <| by
      simp only [a₁, a₂, coord_axisShiftVert, ↓reduceIte]; rw [abs_of_neg (by omega)]; omega
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt L.rank_pos) with hd | hd1
  · exact localPairing_eq_of_one_lt_dim C hIQ hEE hf hd hk₁ hk₂ hk₁' hk₂' hsep hsep'
      hk₁spec hk₂spec
  · have hd1' : L.dim = 1 := hd1.symm
    have hdp : 0 < L.dim := L.rank_pos
    let D₁ := C.blockBall x₁ r₁; let D₂ := C.blockBall x₂ r₂
    let D₁' := C.blockBall a₁ k₀; let D₂' := C.blockBall a₂ k₀
    let M_R : ℤ := max (C.coord x₁ ⟨0, L.rank_pos⟩ + (r₁ : ℤ))
      (C.coord a₁ ⟨0, L.rank_pos⟩ + (k₀ : ℤ)) + (R : ℤ) + (k₀ : ℤ) + 2
    let z_R := axisShiftVert C M_R
    let D₂'' := C.blockBall z_R k₀
    have hD₂_ray : D₂ ⊆ C.rightRay hdp x₁ (r₁ + R) := fun y hy ↦ by
      rw [C.mem_rightRay hdp]; have hb := blockDist_coord0_bound C hEE hdp hy; omega
    have hD₂''_ray1 : D₂'' ⊆ C.rightRay hdp x₁ (r₁ + R) := fun y hy ↦ by
      rw [C.mem_rightRay hdp]; have hb := blockDist_coord0_bound C hEE hdp hy
      simp only [z_R, coord_axisShiftVert, ↓reduceIte] at hb
      have hm := le_max_left (C.coord x₁ ⟨0, L.rank_pos⟩ + (r₁ : ℤ))
        (C.coord a₁ ⟨0, L.rank_pos⟩ + (k₀ : ℤ))
      omega
    have hD₂''_ray1' : D₂'' ⊆ C.rightRay hdp a₁ (k₀ + R) := fun y hy ↦ by
      rw [C.mem_rightRay hdp]; have hb := blockDist_coord0_bound C hEE hdp hy
      simp only [z_R, coord_axisShiftVert, ↓reduceIte] at hb
      have hm := le_max_right (C.coord x₁ ⟨0, L.rank_pos⟩ + (r₁ : ℤ))
        (C.coord a₁ ⟨0, L.rank_pos⟩ + (k₀ : ℤ))
      omega
    have hD₂'_ray1' : D₂' ⊆ C.rightRay hdp a₁ (k₀ + R) := fun y hy ↦ by
      rw [C.mem_rightRay hdp]; have hb := blockDist_coord0_bound C hEE hdp hy
      simp only [a₁, a₂, coord_axisShiftVert, ↓reduceIte] at hb ⊢; omega
    have hD₁_ray2'' : D₁ ⊆ C.leftRay hdp z_R (k₀ + R) := fun y hy ↦ by
      rw [C.mem_leftRay hdp]; have hb := blockDist_coord0_bound C hEE hdp hy
      simp only [z_R, coord_axisShiftVert, ↓reduceIte]
      have hm := le_max_left (C.coord x₁ ⟨0, L.rank_pos⟩ + (r₁ : ℤ))
        (C.coord a₁ ⟨0, L.rank_pos⟩ + (k₀ : ℤ))
      omega
    have hD₁'_ray2'' : D₁' ⊆ C.leftRay hdp z_R (k₀ + R) := fun y hy ↦ by
      rw [C.mem_leftRay hdp]; have hb := blockDist_coord0_bound C hEE hdp hy
      simp only [z_R, coord_axisShiftVert, ↓reduceIte]
      have hm := le_max_right (C.coord x₁ ⟨0, L.rank_pos⟩ + (r₁ : ℤ))
        (C.coord a₁ ⟨0, L.rank_pos⟩ + (k₀ : ℤ))
      omega
    have hrays1 := C.compl_blockBall_eq_union_rays_of_dim_one hEE hd1' x₁ (r₁ + R)
    have hrays1' := C.compl_blockBall_eq_union_rays_of_dim_one hEE hd1' a₁ (k₀ + R)
    have hrays2'' := C.compl_blockBall_eq_union_rays_of_dim_one hEE hd1' z_R (k₀ + R)
    have hR1_disj : C.rightRay hdp x₁ (r₁ + R) ⊆ Set.univ \ L.toSymMultigraph.setBall D₁ R :=
      fun y hy ↦ ⟨trivial, fun hm ↦ by
        have hm' : y ∈ C.blockBall x₁ (r₁ + R) := by
          rw [← C.blockSetBall_blockBall]; exact setBall_subset_blockSetBall C D₁ R hm
        have hmem : y ∈ Set.univ \ C.blockBall x₁ (r₁ + R) := by rw [hrays1.1]; exact Or.inr hy
        exact hmem.2 hm'⟩
    have hR1'_disj : C.rightRay hdp a₁ (k₀ + R) ⊆ Set.univ \ L.toSymMultigraph.setBall D₁' R :=
      fun y hy ↦ ⟨trivial, fun hm ↦ by
        have hm' : y ∈ C.blockBall a₁ (k₀ + R) := by
          rw [← C.blockSetBall_blockBall]; exact setBall_subset_blockSetBall C D₁' R hm
        have hmem : y ∈ Set.univ \ C.blockBall a₁ (k₀ + R) := by rw [hrays1'.1]; exact Or.inr hy
        exact hmem.2 hm'⟩
    have hL2''_disj : C.leftRay hdp z_R (k₀ + R) ⊆ Set.univ \ L.toSymMultigraph.setBall D₂'' R :=
      fun y hy ↦ ⟨trivial, fun hm ↦ by
        have hm' : y ∈ C.blockBall z_R (k₀ + R) := by
          rw [← C.blockSetBall_blockBall]; exact setBall_subset_blockSetBall C D₂'' R hm
        have hmem : y ∈ Set.univ \ C.blockBall z_R (k₀ + R) := by rw [hrays2''.1]; exact Or.inl hy
        exact hmem.2 hm'⟩
    have hk₁'' : k₁ ≤ D₂''.ncard :=
      (le_max_left k₁ k₂).trans
        (Nat.le_trans (Nat.le_succ k₀) (add_one_le_ncard_blockBall C z_R k₀))
    have hk₂'' : k₂ ≤ D₂''.ncard :=
      (le_max_right k₁ k₂).trans
        (Nat.le_trans (Nat.le_succ k₀) (add_one_le_ncard_blockBall C z_R k₀))
    have hstep1 : localPairing I base f D₁ D₂ α.1 β.1 = localPairing I base f D₁ D₂'' α.1 β.1 :=
      localPairing_eq_of_subset_connected_compl L.isLocallyFinite hIQ hf
        (C.blockBall_isConnectedSubset x₁ r₁) (C.blockBall_isConnectedSubset x₂ r₂)
        (C.blockBall_isConnectedSubset z_R k₀) (C.blockBall_finite x₁ r₁)
        (C.blockBall_finite x₂ r₂) (C.blockBall_finite z_R k₀) hrays1.2.2.2.2.2.1 hR1_disj
        hD₂_ray hD₂''_ray1
        (conservedImageCard_mono I base hk₁ hk₁spec)
        (conservedImageCard_mono I base (le_min hk₂ hk₂'') hk₂spec)
    have hsym1 : localPairing I base f D₁ D₂'' α.1 β.1 =
        localPairing I base f D₂'' D₁ β.1 α.1 :=
      localPairing_symm L.isLocallyFinite hIQ hf
        (C.blockBall_isConnectedSubset x₁ r₁) (C.blockBall_isConnectedSubset z_R k₀)
        (lt_setEdist_of_subset_compl_setBall (fun _ hy ↦ hR1_disj (hD₂''_ray1 hy))) α.1 β.1
    have hsym2 : localPairing I base f D₂'' D₁' β.1 α.1 =
        localPairing I base f D₁' D₂'' α.1 β.1 :=
      localPairing_symm L.isLocallyFinite hIQ hf
        (C.blockBall_isConnectedSubset z_R k₀) (C.blockBall_isConnectedSubset a₁ k₀)
        (lt_setEdist_of_subset_compl_setBall (fun _ hy ↦ hL2''_disj (hD₁'_ray2'' hy))) β.1 α.1
    have hstep2 : localPairing I base f D₂'' D₁ β.1 α.1 =
        localPairing I base f D₂'' D₁' β.1 α.1 :=
      localPairing_eq_of_subset_connected_compl L.isLocallyFinite hIQ hf
        (C.blockBall_isConnectedSubset z_R k₀) (C.blockBall_isConnectedSubset x₁ r₁)
        (C.blockBall_isConnectedSubset a₁ k₀) (C.blockBall_finite z_R k₀)
        (C.blockBall_finite x₁ r₁) (C.blockBall_finite a₁ k₀)
        hrays2''.2.2.2.2.1 hL2''_disj hD₁_ray2'' hD₁'_ray2''
        (conservedImageCard_mono I base hk₂'' hk₂spec)
        (conservedImageCard_mono I base (le_min hk₁ hk₁') hk₁spec)
    have hstep3 : localPairing I base f D₁' D₂'' α.1 β.1 =
        localPairing I base f D₁' D₂' α.1 β.1 :=
      localPairing_eq_of_subset_connected_compl L.isLocallyFinite hIQ hf
        (C.blockBall_isConnectedSubset a₁ k₀) (C.blockBall_isConnectedSubset z_R k₀)
        (C.blockBall_isConnectedSubset a₂ k₀) (C.blockBall_finite a₁ k₀)
        (C.blockBall_finite z_R k₀) (C.blockBall_finite a₂ k₀)
        hrays1'.2.2.2.2.2.1 hR1'_disj hD₂''_ray1' hD₂'_ray1'
        (conservedImageCard_mono I base hk₁' hk₁spec)
        (conservedImageCard_mono I base (le_min hk₂'' hk₂') hk₂spec)
    exact hstep1.trans (hsym1.trans (hstep2.trans (hsym2.trans hstep3)))

/-- In dimension `> 1`, `globalPairing C f R α β` agrees with `localPairing` on any separated pair
of block balls realizing `α` and `β`. -/
theorem globalPairing_eq_localPairing_of_one_lt_dim (hd : 1 < L.dim)
    {x₁ x₂ : L.toSymMultigraph.V} {r₁ r₂ : ℕ}
    (hsep : C.blockBall x₂ r₂ ⊆ Set.univ \ C.blockSetBall (C.blockBall x₁ r₁) R)
    {α β : conservedImageMonoid I base}
    (hα : α.1 ∈ conservedImageCard I base (C.blockBall x₁ r₁).ncard)
    (hβ : β.1 ∈ conservedImageCard I base (C.blockBall x₂ r₂).ncard) :
    localPairing I base f (C.blockBall x₁ r₁) (C.blockBall x₂ r₂) α.1 β.1 =
      globalPairing C f R α β := by
  classical
  let k₁ := Nat.find ((mem_conservedImageMonoid (I := I) (base := base)).mp α.2)
  let k₂ := Nat.find ((mem_conservedImageMonoid (I := I) (base := base)).mp β.2)
  let k₀ := max k₁ k₂
  have hk₁spec : α.1 ∈ conservedImageCard I base k₁ :=
    Nat.find_spec ((mem_conservedImageMonoid (I := I) (base := base)).mp α.2)
  have hk₂spec : β.1 ∈ conservedImageCard I base k₂ :=
    Nat.find_spec ((mem_conservedImageMonoid (I := I) (base := base)).mp β.2)
  have hk₁ : k₁ ≤ (C.blockBall x₁ r₁).ncard := Nat.find_min' _ hα
  have hk₂ : k₂ ≤ (C.blockBall x₂ r₂).ncard := Nat.find_min' _ hβ
  let a₁ := axisShiftVert C (-((R : ℤ) + (k₀ : ℤ) + 1))
  let a₂ := axisShiftVert C ((R : ℤ) + (k₀ : ℤ) + 1)
  have hk₁' : k₁ ≤ (C.blockBall a₁ k₀).ncard :=
    (le_max_left k₁ k₂).trans (Nat.le_trans (Nat.le_succ k₀) (add_one_le_ncard_blockBall C a₁ k₀))
  have hk₂' : k₂ ≤ (C.blockBall a₂ k₀).ncard :=
    (le_max_right k₁ k₂).trans (Nat.le_trans (Nat.le_succ k₀) (add_one_le_ncard_blockBall C a₂ k₀))
  have hsep' : C.blockBall a₂ k₀ ⊆ Set.univ \ C.blockSetBall (C.blockBall a₁ k₀) R :=
    blockBall_subset_compl_blockSetBall_of_coord0 hEE <| by
      simp only [a₁, a₂, coord_axisShiftVert, ↓reduceIte]; rw [abs_of_neg (by omega)]; omega
  exact localPairing_eq_of_one_lt_dim C hIQ hEE hf hd hk₁ hk₂ hk₁' hk₂' hsep hsep' hk₁spec hk₂spec

/-- For `f` with `∂_X f ∈ C¹_R(S^X)`, `globalPairing` is an additive `2`-cocycle on
`conservedImageMonoid I base`. -/
theorem isAdditiveTwoCocycle_globalPairing :
    IsAdditiveTwoCocycle (globalPairing (I := I) C f R) := by
  classical
  intro α β γ
  let k := max
    (Nat.find ((mem_conservedImageMonoid (I := I) (base := base)).mp α.2))
    (max (Nat.find ((mem_conservedImageMonoid (I := I) (base := base)).mp β.2))
      (Nat.find ((mem_conservedImageMonoid (I := I) (base := base)).mp γ.2)))
  have hαk : α.1 ∈ conservedImageCard I base k :=
    conservedImageCard_mono I base (le_max_left _ _)
      (Nat.find_spec ((mem_conservedImageMonoid (I := I) (base := base)).mp α.2))
  have hβk : β.1 ∈ conservedImageCard I base k :=
    conservedImageCard_mono I base ((le_max_left _ _).trans (le_max_right _ _))
      (Nat.find_spec ((mem_conservedImageMonoid (I := I) (base := base)).mp β.2))
  have hγk : γ.1 ∈ conservedImageCard I base k :=
    conservedImageCard_mono I base ((le_max_right _ _).trans (le_max_right _ _))
      (Nat.find_spec ((mem_conservedImageMonoid (I := I) (base := base)).mp γ.2))
  let c₁ : ℤ := -2 * (R : ℤ) - 2 * (k : ℤ) - 2
  let c₂ : ℤ := 0
  let c₃ : ℤ := 2 * (R : ℤ) + 2 * (k : ℤ) + 2
  let c₁₂ : ℤ := -((R : ℤ) + (k : ℤ) + 1)
  let c₂₃ : ℤ := (R : ℤ) + (k : ℤ) + 1
  let v₁ := axisShiftVert C c₁; let v₂ := axisShiftVert C c₂; let v₃ := axisShiftVert C c₃
  let v₁₂ := axisShiftVert C c₁₂; let v₂₃ := axisShiftVert C c₂₃
  let D₁ := C.blockBall v₁ k; let D₂ := C.blockBall v₂ k; let D₃ := C.blockBall v₃ k
  let D₁₂ := C.blockBall v₁₂ (R + 2 * k + 1); let D₂₃ := C.blockBall v₂₃ (R + 2 * k + 1)
  have hD₁_sub : D₁ ⊆ D₁₂ := fun y hy ↦ by
    rw [C.mem_blockBall] at hy ⊢
    have hc12 : C.blockDist v₁₂ v₁ = R + k + 1 := by
      rw [axisShift_blockDist C hEE c₁₂ c₁]; dsimp only [c₁₂, c₁]; omega
    exact (C.blockDist_triangle v₁₂ v₁ y).trans (by omega)
  have hD₂_sub12 : D₂ ⊆ D₁₂ := fun y hy ↦ by
    rw [C.mem_blockBall] at hy ⊢
    have hc12 : C.blockDist v₁₂ v₂ = R + k + 1 := by
      rw [axisShift_blockDist C hEE c₁₂ c₂]; dsimp only [c₁₂, c₂]; omega
    exact (C.blockDist_triangle v₁₂ v₂ y).trans (by omega)
  have hD₂_sub23 : D₂ ⊆ D₂₃ := fun y hy ↦ by
    rw [C.mem_blockBall] at hy ⊢
    have hc23 : C.blockDist v₂₃ v₂ = R + k + 1 := by
      rw [axisShift_blockDist C hEE c₂₃ c₂]; dsimp only [c₂₃, c₂]; omega
    exact (C.blockDist_triangle v₂₃ v₂ y).trans (by omega)
  have hD₃_sub : D₃ ⊆ D₂₃ := fun y hy ↦ by
    rw [C.mem_blockBall] at hy ⊢
    have hc23 : C.blockDist v₂₃ v₃ = R + k + 1 := by
      rw [axisShift_blockDist C hEE c₂₃ c₃]; dsimp only [c₂₃, c₃]; omega
    exact (C.blockDist_triangle v₂₃ v₃ y).trans (by omega)
  have hord12 : C.coord v₁ ⟨0, L.rank_pos⟩ + (k : ℤ) + (R : ℤ) <
      C.coord v₂ ⟨0, L.rank_pos⟩ - (k : ℤ) := by
    simp only [v₁, v₂, coord_axisShiftVert, ↓reduceIte, c₁, c₂]; omega
  have hord23 : C.coord v₂ ⟨0, L.rank_pos⟩ + (k : ℤ) + (R : ℤ) <
      C.coord v₃ ⟨0, L.rank_pos⟩ - (k : ℤ) := by
    simp only [v₂, v₃, coord_axisShiftVert, ↓reduceIte, c₂, c₃]; omega
  have hord12_3 : C.coord v₁₂ ⟨0, L.rank_pos⟩ + ((R + 2 * k + 1 : ℕ) : ℤ) + (R : ℤ) <
      C.coord v₃ ⟨0, L.rank_pos⟩ - (k : ℤ) := by
    simp only [v₁₂, v₃, coord_axisShiftVert, ↓reduceIte, c₁₂, c₃]; omega
  have hord1_23 : C.coord v₁ ⟨0, L.rank_pos⟩ + (k : ℤ) + (R : ℤ) <
      C.coord v₂₃ ⟨0, L.rank_pos⟩ - ((R + 2 * k + 1 : ℕ) : ℤ) := by
    simp only [v₁, v₂₃, coord_axisShiftVert, ↓reduceIte, c₁, c₂₃]; omega
  have hd12 : Disjoint D₁ D₂ := Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
    have b1 := blockDist_coord0_bound C hEE L.rank_pos hz₁
    have b2 := blockDist_coord0_bound C hEE L.rank_pos hz₂
    simp only [v₁, v₂, coord_axisShiftVert, ↓reduceIte, c₁, c₂] at b1 b2; omega
  have hd23 : Disjoint D₂ D₃ := Set.disjoint_left.mpr fun z hz₂ hz₃ ↦ by
    have b2 := blockDist_coord0_bound C hEE L.rank_pos hz₂
    have b3 := blockDist_coord0_bound C hEE L.rank_pos hz₃
    simp only [v₂, v₃, coord_axisShiftVert, ↓reduceIte, c₂, c₃] at b2 b3; omega
  have hd12_3 : Disjoint D₁₂ D₃ := Set.disjoint_left.mpr fun z hz₁₂ hz₃ ↦ by
    have b1 := blockDist_coord0_bound C hEE L.rank_pos hz₁₂
    have b3 := blockDist_coord0_bound C hEE L.rank_pos hz₃
    simp only [v₁₂, v₃, coord_axisShiftVert, ↓reduceIte, c₁₂, c₃] at b1 b3; omega
  have hd1_23 : Disjoint D₁ D₂₃ := Set.disjoint_left.mpr fun z hz₁ hz₂₃ ↦ by
    have b1 := blockDist_coord0_bound C hEE L.rank_pos hz₁
    have b2 := blockDist_coord0_bound C hEE L.rank_pos hz₂₃
    simp only [v₁, v₂₃, coord_axisShiftVert, ↓reduceIte, c₁, c₂₃] at b1 b2; omega
  have hd13 : Disjoint D₁ D₃ := hd1_23.mono_right hD₃_sub
  obtain ⟨η₁, hη₁⟩ := exists_conservedEvalOn_eq_of_mem_conservedImageCard D₁
    (C.blockBall_finite v₁ k) (mem_conservedImageCard_blockBall C hαk v₁ le_rfl)
  obtain ⟨η₂, hη₂⟩ := exists_conservedEvalOn_eq_of_mem_conservedImageCard D₂
    (C.blockBall_finite v₂ k) (mem_conservedImageCard_blockBall C hβk v₂ le_rfl)
  obtain ⟨η₃, hη₃⟩ := exists_conservedEvalOn_eq_of_mem_conservedImageCard D₃
    (C.blockBall_finite v₃ k) (mem_conservedImageCard_blockBall C hγk v₃ le_rfl)
  let η : PointedConfig S base L.toSymMultigraph.V :=
    (gluePair D₁ η₁ (gluePair D₂ η₂ η₃)).restrict (D₁ ∪ D₂ ∪ D₃)
  have hres1 : η.restrict D₁ = η₁.restrict D₁ := by
    ext x; by_cases hx : x ∈ D₁ <;> simp [η, hx]
  have hres2 : η.restrict D₂ = η₂.restrict D₂ := by
    ext x; by_cases hx : x ∈ D₂
    · have hx1 : x ∉ D₁ := Set.disjoint_right.mp hd12 hx
      simp [η, hx, hx1]
    · simp [η, hx]
  have hres3 : η.restrict D₃ = η₃.restrict D₃ := by
    ext x; by_cases hx : x ∈ D₃
    · have hx1 : x ∉ D₁ := Set.disjoint_right.mp hd13 hx
      have hx2 : x ∉ D₂ := Set.disjoint_right.mp hd23 hx
      simp [η, hx, hx1, hx2]
    · simp [η, hx]
  have he1 : conservedEvalOn I D₁ η = α.1 := by
    rw [← conservedEvalOn_restrict_eq_of_subset Set.Subset.rfl η, hres1,
      conservedEvalOn_restrict_eq_of_subset Set.Subset.rfl η₁, hη₁]
  have he2 : conservedEvalOn I D₂ η = β.1 := by
    rw [← conservedEvalOn_restrict_eq_of_subset Set.Subset.rfl η, hres2,
      conservedEvalOn_restrict_eq_of_subset Set.Subset.rfl η₂, hη₂]
  have he3 : conservedEvalOn I D₃ η = γ.1 := by
    rw [← conservedEvalOn_restrict_eq_of_subset Set.Subset.rfl η, hres3,
      conservedEvalOn_restrict_eq_of_subset Set.Subset.rfl η₃, hη₃]
  have hcon_disj : ∀ {A B : Set L.toSymMultigraph.V}, Disjoint A B →
      conservedEvalOn I (A ∪ B) η = conservedEvalOn I A η + conservedEvalOn I B η :=
    fun {A B} hAB ↦ LinearMap.ext fun ξ ↦ by
      rw [LinearMap.add_apply, conservedEvalOn_apply, conservedEvalOn_apply, conservedEvalOn_apply,
        conservedSumOn_eq_sum, conservedSumOn_eq_sum, conservedSumOn_eq_sum,
        ← Finset.sum_union (Finset.disjoint_left.mpr fun x hxA hxB ↦
          Set.disjoint_left.mp hAB (Finset.mem_filter.mp hxA).2 (Finset.mem_filter.mp hxB).2)]
      refine Finset.sum_congr (Finset.ext fun x ↦ ?_) fun _ _ ↦ rfl
      simp only [Finset.mem_union, Finset.mem_filter, Set.mem_union]; tauto
  have hη_sup : η = η.restrict (D₁ ∪ D₂ ∪ D₃) := by
    ext x; by_cases hx : x ∈ D₁ ∪ D₂ ∪ D₃ <;> simp [η, hx]
  have hres12 : η.restrict D₁₂ = η.restrict (D₁ ∪ D₂) := by
    ext x; by_cases hx : x ∈ D₁ ∪ D₂
    · simp [hx, Set.union_subset hD₁_sub hD₂_sub12 hx]
    · by_cases hx12 : x ∈ D₁₂
      · have hx3 : x ∉ D₃ := Set.disjoint_left.mp hd12_3 hx12
        simp only [PointedConfig.restrict_apply_of_mem _ hx12,
          PointedConfig.restrict_apply_of_notMem _ hx]
        have hx1 : x ∉ D₁ := fun hm ↦ hx (Or.inl hm)
        have hx2 : x ∉ D₂ := fun hm ↦ hx (Or.inr hm)
        simp [η, hx1, hx2, hx3]
      · simp [hx12, hx]
  have hres23 : η.restrict D₂₃ = η.restrict (D₂ ∪ D₃) := by
    ext x; by_cases hx : x ∈ D₂ ∪ D₃
    · simp [hx, Set.union_subset hD₂_sub23 hD₃_sub hx]
    · by_cases hx23 : x ∈ D₂₃
      · have hx1 : x ∉ D₁ := Set.disjoint_right.mp hd1_23 hx23
        simp only [PointedConfig.restrict_apply_of_mem _ hx23,
          PointedConfig.restrict_apply_of_notMem _ hx]
        have hx2 : x ∉ D₂ := fun hm ↦ hx (Or.inl hm)
        have hx3 : x ∉ D₃ := fun hm ↦ hx (Or.inr hm)
        simp [η, hx1, hx2, hx3]
      · simp [hx23, hx]
  have he12 : conservedEvalOn I D₁₂ η = (α + β).1 := by
    have hD12_eq : conservedEvalOn I D₁₂ η = conservedEvalOn I (D₁ ∪ D₂) η := by
      refine LinearMap.ext fun ξ ↦ ?_
      rw [conservedEvalOn_apply, conservedEvalOn_apply, conservedSumOn_eq_sum,
        conservedSumOn_eq_sum]
      refine Finset.sum_congr (Finset.ext fun x ↦ ?_) fun _ _ ↦ rfl
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hxs, hx12⟩ ↦ ⟨hxs, ?_⟩,
        fun ⟨hxs, hxU⟩ ↦ ⟨hxs, Set.union_subset hD₁_sub hD₂_sub12 hxU⟩⟩
      have hx_supp : x ∈ D₁ ∪ D₂ ∪ D₃ := by
        by_contra hno
        exact PointedConfig.mem_support.mp hxs (by simp [η, hno])
      rcases hx_supp with hxU | hx3
      · exact hxU
      · exact absurd hx12 (Set.disjoint_right.mp hd12_3 hx3)
    rw [hD12_eq, hcon_disj hd12, he1, he2]; rfl
  have he23 : conservedEvalOn I D₂₃ η = (β + γ).1 := by
    have hD23_eq : conservedEvalOn I D₂₃ η = conservedEvalOn I (D₂ ∪ D₃) η := by
      refine LinearMap.ext fun ξ ↦ ?_
      rw [conservedEvalOn_apply, conservedEvalOn_apply, conservedSumOn_eq_sum,
        conservedSumOn_eq_sum]
      refine Finset.sum_congr (Finset.ext fun x ↦ ?_) fun _ _ ↦ rfl
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hxs, hx23⟩ ↦ ⟨hxs, ?_⟩,
        fun ⟨hxs, hxU⟩ ↦ ⟨hxs, Set.union_subset hD₂_sub23 hD₃_sub hxU⟩⟩
      have hx_supp : x ∈ D₁ ∪ D₂ ∪ D₃ := by
        by_contra hno
        exact PointedConfig.mem_support.mp hxs (by simp [η, hno])
      rcases hx_supp with (hx1 | hx2) | hx3
      · exact absurd hx23 (Set.disjoint_left.mp hd1_23 hx1)
      · exact Or.inl hx2
      · exact Or.inr hx3
    rw [hD23_eq, hcon_disj hd23, he2, he3]; rfl
  have hα_card : α.1 ∈ conservedImageCard I base D₁.ncard :=
    mem_conservedImageCard_blockBall C hαk v₁ le_rfl
  have hβ_card2 : β.1 ∈ conservedImageCard I base D₂.ncard :=
    mem_conservedImageCard_blockBall C hβk v₂ le_rfl
  have hγ_card : γ.1 ∈ conservedImageCard I base D₃.ncard :=
    mem_conservedImageCard_blockBall C hγk v₃ le_rfl
  have hαβ_card : (α + β).1 ∈ conservedImageCard I base D₁₂.ncard := by
    have hfin12 := C.blockBall_finite v₁₂ (R + 2 * k + 1)
    change ↑(α + β) ∈ conservedImageCard I base D₁₂.ncard
    rw [← he12]
    have hc12 := conservedEvalOn_coe_finset I hfin12.toFinset η
    rw [hfin12.coe_toFinset] at hc12
    rw [hc12, Set.ncard_eq_toFinset_card _ hfin12, ← range_conservedEvalFin_finset_eq I base]
    exact ⟨η.projFinset hfin12.toFinset, rfl⟩
  have hβγ_card : (β + γ).1 ∈ conservedImageCard I base D₂₃.ncard := by
    have hfin23 := C.blockBall_finite v₂₃ (R + 2 * k + 1)
    change ↑(β + γ) ∈ conservedImageCard I base D₂₃.ncard
    rw [← he23]
    have hc23 := conservedEvalOn_coe_finset I hfin23.toFinset η
    rw [hfin23.coe_toFinset] at hc23
    rw [hc23, Set.ncard_eq_toFinset_card _ hfin23, ← range_conservedEvalFin_finset_eq I base]
    exact ⟨η.projFinset hfin23.toFinset, rfl⟩
  have hdist12 : (R : ℕ∞) < L.toSymMultigraph.setEdist D₁ D₂ :=
    (lt_blockSetEdist_of_subset_compl_blockSetBall C
      (blockBall_subset_compl_blockSetBall_of_coord0 hEE <| by
        simp only [v₁, v₂, coord_axisShiftVert, ↓reduceIte, c₁, c₂]
        rw [abs_of_neg (by omega)]; omega)).2
  have hdist23 : (R : ℕ∞) < L.toSymMultigraph.setEdist D₂ D₃ :=
    (lt_blockSetEdist_of_subset_compl_blockSetBall C
      (blockBall_subset_compl_blockSetBall_of_coord0 hEE <| by
        simp only [v₂, v₃, coord_axisShiftVert, ↓reduceIte, c₂, c₃]
        rw [abs_of_neg (by omega)]; omega)).2
  have hdist12_3 : (R : ℕ∞) < L.toSymMultigraph.setEdist D₁₂ D₃ :=
    (lt_blockSetEdist_of_subset_compl_blockSetBall C
      (blockBall_subset_compl_blockSetBall_of_coord0 hEE <| by
        simp only [v₁₂, v₃, coord_axisShiftVert, ↓reduceIte, c₁₂, c₃]
        rw [abs_of_neg (by omega)]; omega)).2
  have hdist1_23 : (R : ℕ∞) < L.toSymMultigraph.setEdist D₁ D₂₃ :=
    (lt_blockSetEdist_of_subset_compl_blockSetBall C
      (blockBall_subset_compl_blockSetBall_of_coord0 hEE <| by
        simp only [v₁, v₂₃, coord_axisShiftVert, ↓reduceIte, c₁, c₂₃]
        rw [abs_of_neg (by omega)]; omega)).2
  have hp12 : globalPairing C f R α β =
      trunc base (D₁ ∪ D₂) f η - trunc base D₁ f η - trunc base D₂ f η := by
    rw [← globalPairing_eq_localPairing_of_ordered C hIQ hEE hf hord12 hα_card hβ_card2,
      ← he1, ← he2, ← localPairing_conservedEvalOn L.isLocallyFinite hIQ hf
        (C.blockBall_isConnectedSubset v₁ k) (C.blockBall_isConnectedSubset v₂ k) hdist12 η]
  have hp23 : globalPairing C f R β γ =
      trunc base (D₂ ∪ D₃) f η - trunc base D₂ f η - trunc base D₃ f η := by
    rw [← globalPairing_eq_localPairing_of_ordered C hIQ hEE hf hord23 hβ_card2 hγ_card,
      ← he2, ← he3, ← localPairing_conservedEvalOn L.isLocallyFinite hIQ hf
        (C.blockBall_isConnectedSubset v₂ k) (C.blockBall_isConnectedSubset v₃ k) hdist23 η]
  have hp12_3 : globalPairing C f R (α + β) γ =
      trunc base (D₁₂ ∪ D₃) f η - trunc base D₁₂ f η - trunc base D₃ f η := by
    rw [← globalPairing_eq_localPairing_of_ordered C hIQ hEE hf hord12_3 hαβ_card hγ_card,
      ← he12, ← he3, ← localPairing_conservedEvalOn L.isLocallyFinite hIQ hf
        (C.blockBall_isConnectedSubset v₁₂ (R + 2 * k + 1))
        (C.blockBall_isConnectedSubset v₃ k) hdist12_3 η]
  have hp1_23 : globalPairing C f R α (β + γ) =
      trunc base (D₁ ∪ D₂₃) f η - trunc base D₁ f η - trunc base D₂₃ f η := by
    rw [← globalPairing_eq_localPairing_of_ordered C hIQ hEE hf hord1_23 hα_card hβγ_card,
      ← he1, ← he23, ← localPairing_conservedEvalOn L.isLocallyFinite hIQ hf
        (C.blockBall_isConnectedSubset v₁ k)
        (C.blockBall_isConnectedSubset v₂₃ (R + 2 * k + 1)) hdist1_23 η]
  have ht12 : trunc base D₁₂ f η = trunc base (D₁ ∪ D₂) f η := by simp [trunc_apply, hres12]
  have ht23 : trunc base D₂₃ f η = trunc base (D₂ ∪ D₃) f η := by simp [trunc_apply, hres23]
  have htu1 : trunc base (D₁₂ ∪ D₃) f η = f η := by
    have hsup1 : η.restrict (D₁₂ ∪ D₃) = η := by
      ext x; by_cases hx : x ∈ D₁ ∪ D₂ ∪ D₃
      · have hx' : x ∈ D₁₂ ∪ D₃ := by
          rcases hx with (hx₁ | hx₂) | hx₃
          · exact Or.inl (hD₁_sub hx₁)
          · exact Or.inl (hD₂_sub12 hx₂)
          · exact Or.inr hx₃
        simp [hx']
      · have hx' : η x = base := by
          have := congrArg (fun τ : PointedConfig S base L.toSymMultigraph.V ↦ τ x) hη_sup
          simpa [hx] using this
        by_cases hx'' : x ∈ D₁₂ ∪ D₃ <;> simp [hx'', hx']
    simp [trunc_apply, hsup1]
  have htu2 : trunc base (D₁ ∪ D₂₃) f η = f η := by
    have hsup2 : η.restrict (D₁ ∪ D₂₃) = η := by
      ext x; by_cases hx : x ∈ D₁ ∪ D₂ ∪ D₃
      · have hx' : x ∈ D₁ ∪ D₂₃ := by
          rcases hx with (hx₁ | hx₂) | hx₃
          · exact Or.inl hx₁
          · exact Or.inr (hD₂_sub23 hx₂)
          · exact Or.inr (hD₃_sub hx₃)
        simp [hx']
      · have hx' : η x = base := by
          have := congrArg (fun τ : PointedConfig S base L.toSymMultigraph.V ↦ τ x) hη_sup
          simpa [hx] using this
        by_cases hx'' : x ∈ D₁ ∪ D₂₃ <;> simp [hx'', hx']
    simp [trunc_apply, hsup2]
  rw [hp12, hp12_3, hp23, hp1_23, ht12, ht23, htu1, htu2]
  ring

/-- When `1 < L.dim`, `globalPairing C f R` is symmetric. -/
theorem globalPairing_symm_of_one_lt_dim (hd : 1 < L.dim)
    (α β : conservedImageMonoid I base) :
    globalPairing C f R α β = globalPairing C f R β α := by
  classical
  let k := max
    (Nat.find ((mem_conservedImageMonoid (I := I) (base := base)).mp α.2))
    (Nat.find ((mem_conservedImageMonoid (I := I) (base := base)).mp β.2))
  let a₁ := axisShiftVert C (-((R : ℤ) + (k : ℤ) + 1))
  let a₂ := axisShiftVert C ((R : ℤ) + (k : ℤ) + 1)
  have hsep : C.blockBall a₂ k ⊆ Set.univ \ C.blockSetBall (C.blockBall a₁ k) R :=
    blockBall_subset_compl_blockSetBall_of_coord0 hEE <| by
      simp only [a₁, a₂, coord_axisShiftVert, ↓reduceIte]; rw [abs_of_neg (by omega)]; omega
  have hsep' : C.blockBall a₁ k ⊆ Set.univ \ C.blockSetBall (C.blockBall a₂ k) R :=
    fun y hy ↦ ⟨trivial, fun hm ↦ by
      obtain ⟨w, hw, hwy⟩ := C.mem_blockSetBall.mp hm
      exact (hsep hw).2 (C.mem_blockSetBall.mpr ⟨y, hy, C.blockDist_comm y w ▸ hwy⟩)⟩
  have hα_card : α.1 ∈ conservedImageCard I base (C.blockBall a₁ k).ncard :=
    mem_conservedImageCard_blockBall C
      (Nat.find_spec ((mem_conservedImageMonoid (I := I) (base := base)).mp α.2)) a₁
      (le_max_left _ _)
  have hβ_card : β.1 ∈ conservedImageCard I base (C.blockBall a₂ k).ncard :=
    mem_conservedImageCard_blockBall C
      (Nat.find_spec ((mem_conservedImageMonoid (I := I) (base := base)).mp β.2)) a₂
      (le_max_right _ _)
  have hsym := localPairing_symm L.isLocallyFinite hIQ hf
    (C.blockBall_isConnectedSubset a₁ k) (C.blockBall_isConnectedSubset a₂ k)
    (lt_blockSetEdist_of_subset_compl_blockSetBall C hsep).2 α.1 β.1
  have h1 := globalPairing_eq_localPairing_of_one_lt_dim C hIQ hEE hf hd hsep hα_card hβ_card
  have h2 := globalPairing_eq_localPairing_of_one_lt_dim C hIQ hEE hf hd hsep'
    (mem_conservedImageCard_blockBall C
      (Nat.find_spec ((mem_conservedImageMonoid (I := I) (base := base)).mp β.2)) a₂
      (le_max_right _ _))
    (mem_conservedImageCard_blockBall C
      (Nat.find_spec ((mem_conservedImageMonoid (I := I) (base := base)).mp α.2)) a₁
      (le_max_left _ _))
  exact h1.symm.trans (hsym.trans h2)

end GlobalPairingProps

end GlobalPairing

end Papers.arxiv_2208_14917
