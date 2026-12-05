module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Euiwoong Lee, and Madhur
   Tulsiani, "Separating the NP-Hardness of the Grothendieck Problem from the Little-Grothendieck
   Problem", lipics-itcs-2022-22, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.22. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_itcs_2022_22.Norms
public import Papers.lipics_itcs_2022_22.FourierHilbert
public import Papers.lipics_itcs_2022_22.LTFNoiseStability
public import Papers.lipics_itcs_2022_22.SmoothLabelCoverDefs
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Label Cover Consistency Subspace, Projector, Lemma 2.8, and Theorem 2.9 (Section 2.5)

This module formalizes Section 2.5 of Bhattiprolu–Lee–Tulsiani (ITCS 2022):
- Equation (3): the Label Cover consistency subspace `consistencySubspace g` (`L̂`) in `(H_F^1)^V`.
- The orthogonal projector `consistencyProj g` (`P`) onto `L̂` w.r.t. `innerConcatHF1`.
- **Repaired Lemma 2.8** (`consistencyProj_influential_card_le`): under smoothness
  `J ≥ 2 · T⁴ / ξ` (the literal linear hypothesis `C · T / ξ` is refuted in
  `ConsistencyCounterexample.lean`), for every consistent vector `w ∈ L̂` with `‖w‖_H ≤ 1` (in
  particular `w = P f̂`), at most `32 · ξ^(1/14) · n` vertices satisfy
  `‖w_v‖_{ℓ_∞} > ξ^(1/14)` and `‖w_v‖_{ℓ_2} ≤ ξ^(-1/28)`.
- **Repaired Theorem 2.9** (`consistencyProj_norm_le_explicit`, `consistencyProj_norm_le`): under
  `J ≥ 2 · T⁴ / ξ`, for every `[-1, 1]`-valued `f`, `‖P f̂‖_H ≤ √(2 / π) + 26 · ξ^(1/112)` and
  (for all `ξ ∈ (0, 1]`) `‖P f̂‖_H ≤ √(2 / π) + ξ^(1/10000)`.

## Main definitions

* `Papers.lipics_itcs_2022_22.consistencySubspace`: Label Cover consistency subspace `L̂` (Eq. 3).
* `Papers.lipics_itcs_2022_22.consistencyProj`: orthogonal projector `P` onto `L̂`.

## Main results

* `Papers.lipics_itcs_2022_22.consistencyProj_unique`: uniqueness characterization of `P`.
* `Papers.lipics_itcs_2022_22.consistencyProj_influential_card_le`: repaired Lemma 2.8.
* `Papers.lipics_itcs_2022_22.consistencyProj_norm_le_explicit`: repaired Theorem 2.9 (explicit).
* `Papers.lipics_itcs_2022_22.consistencyProj_norm_le`: repaired Theorem 2.9 (`√(2/π) + ξ^c`).
-/

public section

namespace Papers.lipics_itcs_2022_22

open Finset Real Cslib.BitString
open scoped BigOperators RealInnerProductSpace

/-! ### Consistency Subspace `L̂` (Eq. (3)) and Orthogonal Projector `P` -/

/-- The Label Cover consistency subspace `L̂` of `(H_F^1)^{⊕ V}` (Eq. (3)): vectors `w` such that
for every edge `e = (u, v)` and every right label `i : Fin L`, the fiber sums of `w_u` over
`π_{e, 1}⁻¹(i)` and `w_v` over `π_{e, 2}⁻¹(i)` agree. -/
@[expose] def consistencySubspace {R L : ℕ} (g : SmoothLabelCover R L) :
    Submodule ℝ (Fin g.vertices → Fin R → ℝ) where
  carrier := { w | ∀ e ∈ g.edges, ∀ (hu : e.src < g.vertices) (hv : e.dst < g.vertices),
    ∀ i : Fin L,
      ∑ j ∈ Finset.univ.filter (fun j : Fin R => e.constraint.1 j = i), w ⟨e.src, hu⟩ j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin R => e.constraint.2 j = i), w ⟨e.dst, hv⟩ j }
  add_mem' := fun {a b} ha hb e he hu hv i => by
    simp only [Pi.add_apply, Finset.sum_add_distrib, ha e he hu hv i, hb e he hu hv i]
  zero_mem' := fun _ _ _ _ _ => by simp
  smul_mem' := fun c {a} ha e he hu hv i => by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha e he hu hv i]

private noncomputable def toEuc (n R : ℕ) :
    (Fin n → Fin R → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin R) where
  toFun w := WithLp.toLp 2 (Function.uncurry w)
  invFun z := fun v j => z (v, j)
  map_add' _ _ := by ext ⟨v, j⟩; rfl
  map_smul' _ _ := by ext ⟨v, j⟩; rfl
  left_inv _ := rfl
  right_inv _ := by ext ⟨v, j⟩; rfl

private lemma inner_toEuc {n R : ℕ} (a b : Fin n → Fin R → ℝ) :
    inner ℝ (toEuc n R a) (toEuc n R b) = ∑ v : Fin n, innerHF1 (a v) (b v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [innerHF1_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change b v j * a v j = a v j * b v j
  ring

private lemma innerConcatHF1_eq_inner_toEuc {n R : ℕ} (hn : 0 < n) (a b : Fin n → Fin R → ℝ) :
    innerConcatHF1 a b = inner ℝ (toEuc n R a) (toEuc n R b) / (n : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [innerConcatHF1_eq_expect, Fintype.expect_eq_sum_div_card, Fintype.card_fin, inner_toEuc]

/-- The orthogonal projector `P` onto `consistencySubspace g` in `(H_F^1)^{⊕ V}`. -/
noncomputable def consistencyProj {R L : ℕ} (g : SmoothLabelCover R L) :
    (Fin g.vertices → Fin R → ℝ) →ₗ[ℝ] (Fin g.vertices → Fin R → ℝ) :=
  let e := toEuc g.vertices R
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin g.vertices × Fin R)) :=
    (consistencySubspace g).map e.toLinearMap
  e.symm.toLinearMap.comp (K.starProjection.toLinearMap.comp e.toLinearMap)

/-- `consistencyProj g w` always lies in `consistencySubspace g`. -/
theorem consistencyProj_mem {R L : ℕ} (g : SmoothLabelCover R L)
    (w : Fin g.vertices → Fin R → ℝ) :
    consistencyProj g w ∈ consistencySubspace g := by
  let e := toEuc g.vertices R
  let K := (consistencySubspace g).map e.toLinearMap
  have hmem : K.starProjection (e w) ∈ K := K.starProjection_apply_mem (e w)
  obtain ⟨u, hu, hu_eq⟩ := Submodule.mem_map.mp hmem
  have : consistencyProj g w = u := by
    change e.symm (K.starProjection (e w)) = u
    rw [← hu_eq]
    exact e.symm_apply_apply u
  rwa [this]

/-- `consistencyProj g` fixes every vector in `consistencySubspace g`. -/
theorem consistencyProj_eq_self {R L : ℕ} {g : SmoothLabelCover R L}
    {w : Fin g.vertices → Fin R → ℝ} (hw : w ∈ consistencySubspace g) :
    consistencyProj g w = w := by
  let e := toEuc g.vertices R
  let K := (consistencySubspace g).map e.toLinearMap
  have hmem : e w ∈ K := Submodule.mem_map_of_mem hw
  change e.symm (K.starProjection (e w)) = w
  rw [Submodule.starProjection_eq_self_iff.mpr hmem]
  exact e.symm_apply_apply w

/-- `consistencyProj g` is idempotent: `P (P w) = P w`. -/
theorem consistencyProj_idem {R L : ℕ} (g : SmoothLabelCover R L)
    (w : Fin g.vertices → Fin R → ℝ) :
    consistencyProj g (consistencyProj g w) = consistencyProj g w :=
  consistencyProj_eq_self (consistencyProj_mem g w)

/-- Residual orthogonality: `⟨w - P w, u⟩ = 0` for all `u ∈ consistencySubspace g`. -/
theorem innerConcatHF1_sub_consistencyProj_eq_zero {R L : ℕ} {g : SmoothLabelCover R L}
    {u : Fin g.vertices → Fin R → ℝ} (hu : u ∈ consistencySubspace g)
    (w : Fin g.vertices → Fin R → ℝ) :
    innerConcatHF1 (w - consistencyProj g w) u = 0 := by
  rcases Nat.eq_zero_or_pos g.vertices with h0 | hpos
  · have : IsEmpty (Fin g.vertices) := by rw [h0]; exact Fin.isEmpty
    exact innerConcatHF1_of_isEmpty _ _
  · rw [innerConcatHF1_eq_inner_toEuc hpos]
    let e := toEuc g.vertices R
    let K := (consistencySubspace g).map e.toLinearMap
    have huK : e u ∈ K := Submodule.mem_map_of_mem hu
    have heq : e (w - consistencyProj g w) = e w - K.starProjection (e w) := by
      rw [map_sub]
      congr 1
    change inner ℝ (e (w - consistencyProj g w)) (e u) / (g.vertices : ℝ) = 0
    rw [heq, Submodule.starProjection_inner_eq_zero (e w) (e u) huK, zero_div]

/-- Self-adjointness of `consistencyProj g` w.r.t. `innerConcatHF1`:
`⟨P a, b⟩ = ⟨a, P b⟩`. -/
theorem innerConcatHF1_consistencyProj_left {R L : ℕ} (g : SmoothLabelCover R L)
    (a b : Fin g.vertices → Fin R → ℝ) :
    innerConcatHF1 (consistencyProj g a) b = innerConcatHF1 a (consistencyProj g b) := by
  rcases Nat.eq_zero_or_pos g.vertices with h0 | hpos
  · have : IsEmpty (Fin g.vertices) := by rw [h0]; exact Fin.isEmpty
    rw [innerConcatHF1_of_isEmpty, innerConcatHF1_of_isEmpty]
  · rw [innerConcatHF1_eq_inner_toEuc hpos, innerConcatHF1_eq_inner_toEuc hpos]
    congr 1
    let e := toEuc g.vertices R
    let K := (consistencySubspace g).map e.toLinearMap
    have ha : e (consistencyProj g a) = K.starProjection (e a) := e.apply_symm_apply _
    have hb : e (consistencyProj g b) = K.starProjection (e b) := e.apply_symm_apply _
    change inner ℝ (e (consistencyProj g a)) (e b) = inner ℝ (e a) (e (consistencyProj g b))
    rw [ha, hb]
    exact K.starProjection_isSymmetric (e a) (e b)

/-- `⟨P a, P b⟩ = ⟨a, P b⟩`. -/
theorem innerConcatHF1_consistencyProj_self {R L : ℕ} (g : SmoothLabelCover R L)
    (a b : Fin g.vertices → Fin R → ℝ) :
    innerConcatHF1 (consistencyProj g a) (consistencyProj g b) =
      innerConcatHF1 a (consistencyProj g b) := by
  rw [innerConcatHF1_consistencyProj_left, consistencyProj_idem]

/-- Uniqueness of the orthogonal projection onto `consistencySubspace g`. -/
theorem consistencyProj_unique {R L : ℕ} {g : SmoothLabelCover R L} (hn : 0 < g.vertices)
    {w z : Fin g.vertices → Fin R → ℝ} (hz : z ∈ consistencySubspace g)
    (horth : ∀ u ∈ consistencySubspace g, innerConcatHF1 (w - z) u = 0) :
    consistencyProj g w = z := by
  have hdiff : consistencyProj g w - z ∈ consistencySubspace g :=
    Submodule.sub_mem _ (consistencyProj_mem g w) hz
  have h1 := horth (consistencyProj g w - z) hdiff
  have h2 := innerConcatHF1_sub_consistencyProj_eq_zero hdiff w
  have hsub : innerConcatHF1 (consistencyProj g w - z) (consistencyProj g w - z) = 0 := by
    have hsplit : innerConcatHF1 (w - z) (consistencyProj g w - z) -
        innerConcatHF1 (w - consistencyProj g w) (consistencyProj g w - z) =
        innerConcatHF1 (consistencyProj g w - z) (consistencyProj g w - z) := by
      rw [innerConcatHF1_sub_left, innerConcatHF1_sub_left, innerConcatHF1_sub_left]; ring
    linarith
  rw [innerConcatHF1_eq_inner_toEuc hn] at hsub
  have hn_pos : (0 : ℝ) < (g.vertices : ℝ) := by exact_mod_cast hn
  have hzero : inner ℝ (toEuc g.vertices R (consistencyProj g w - z))
      (toEuc g.vertices R (consistencyProj g w - z)) = 0 :=
    (div_eq_zero_iff.mp hsub).resolve_right hn_pos.ne'
  have hz_euc : toEuc g.vertices R (consistencyProj g w - z) = 0 :=
    inner_self_eq_zero.mp hzero
  have hsub0 : consistencyProj g w - z = 0 := (toEuc g.vertices R).injective (by simpa using hz_euc)
  exact sub_eq_zero.mp hsub0

/-- `consistencyProj g` contracts the Hilbert norm: `‖P w‖_H ≤ ‖w‖_H`. -/
theorem normConcatHF1_consistencyProj_le {R L : ℕ} (g : SmoothLabelCover R L)
    (w : Fin g.vertices → Fin R → ℝ) :
    normConcatHF1 (consistencyProj g w) ≤ normConcatHF1 w := by
  have hsq : innerConcatHF1 (consistencyProj g w) (consistencyProj g w) ≤ innerConcatHF1 w w := by
    have hdecomp : innerConcatHF1 w w =
        innerConcatHF1 (consistencyProj g w) (consistencyProj g w) +
          innerConcatHF1 (w - consistencyProj g w) (w - consistencyProj g w) := by
      have horth := innerConcatHF1_sub_consistencyProj_eq_zero (consistencyProj_mem g w) w
      rw [innerConcatHF1_sub_left, innerConcatHF1_sub_right, innerConcatHF1_sub_right]
      rw [innerConcatHF1_sub_left] at horth
      rw [innerConcatHF1_comm w (consistencyProj g w)] at horth ⊢
      linarith
    linarith [innerConcatHF1_self_nonneg (w - consistencyProj g w)]
  rw [normConcatHF1_eq_sqrt, normConcatHF1_eq_sqrt]
  exact Real.sqrt_le_sqrt hsq

/-- For any `[-1, 1]`-valued `f`, `‖P f̂‖_H ≤ 1`. -/
theorem normConcatHF1_consistencyProj_concatF1_le_one {R L : ℕ} (g : SmoothLabelCover R L)
    {f : Fin g.vertices → (Fin R → Bool) → ℝ} (hf : ∀ v x, |f v x| ≤ 1) :
    normConcatHF1 (consistencyProj g (concatF1 f)) ≤ 1 :=
  (normConcatHF1_consistencyProj_le g (concatF1 f)).trans
    ((normConcatHF1_concatF1_le f).trans (normConcatHE_le_one_of_abs_le_one hf))

/-! ### Pairwise Product-Weight Averaging Helper -/

private lemma sum_prod_weights_eq_one {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    (p : V → A → ℝ) (hsum : ∀ v, ∑ j : A, p v j = 1) :
    ∑ ℓ : V → A, ∏ v : V, p v (ℓ v) = 1 := by
  rw [← Fintype.prod_sum]
  simp [hsum]

private lemma sum_prod_weights_pair {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    [DecidableEq A] (p : V → A → ℝ) (hsum : ∀ v, ∑ j : A, p v j = 1)
    {u v : V} (huv : u ≠ v) (a b : A) :
    ∑ ℓ : V → A, (if ℓ u = a ∧ ℓ v = b then ∏ w : V, p w (ℓ w) else 0) = p u a * p v b := by
  let F : V → A → ℝ := fun w c =>
    if w = u then (if c = a then p u a else 0)
    else if w = v then (if c = b then p v b else 0)
    else p w c
  have hprod (ℓ : V → A) :
      (if ℓ u = a ∧ ℓ v = b then ∏ w : V, p w (ℓ w) else 0) = ∏ w : V, F w (ℓ w) := by
    by_cases h : ℓ u = a ∧ ℓ v = b
    · simp only [h, and_self, ↓reduceIte]
      refine Finset.prod_congr rfl fun w _ => ?_
      dsimp only [F]
      by_cases hwu : w = u
      · subst hwu; simp [h.1]
      · by_cases hwv : w = v
        · subst hwv; simp [hwu, h.2]
        · simp [hwu, hwv]
    · simp only [h, ↓reduceIte]
      symm
      rw [Finset.prod_eq_zero_iff]
      by_cases hu : ℓ u = a
      · have hv : ℓ v ≠ b := fun hv => h ⟨hu, hv⟩
        exact ⟨v, Finset.mem_univ v, by simp [F, Ne.symm huv, hv]⟩
      · exact ⟨u, Finset.mem_univ u, by simp [F, hu]⟩
  simp_rw [hprod]
  rw [← Fintype.prod_sum]
  have hFsum (w : V) : ∑ c : A, F w c =
      if w = u then p u a else if w = v then p v b else 1 := by
    dsimp only [F]
    by_cases hwu : w = u
    · subst hwu; simp
    · by_cases hwv : w = v
      · subst hwv; simp [hwu]
      · simp [hwu, hwv, hsum w]
  simp_rw [hFsum]
  rw [← Finset.mul_prod_erase (Finset.univ : Finset V) _ (Finset.mem_univ u)]
  simp only [↓reduceIte]
  have hv_mem : v ∈ (Finset.univ : Finset V).erase u :=
    Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
  rw [← Finset.mul_prod_erase ((Finset.univ : Finset V).erase u) _ hv_mem]
  simp only [Ne.symm huv, ↓reduceIte]
  have hrest : ∏ w ∈ ((Finset.univ : Finset V).erase u).erase v,
      (if w = u then p u a else if w = v then p v b else 1) = 1 := by
    refine Finset.prod_eq_one fun w hw => ?_
    simp only [Finset.mem_erase] at hw
    simp [hw.2.1, hw.1]
  rw [hrest, mul_one]

/-! ### Repaired Lemma 2.8 (Influential Vertices Bound under Smoothness `2 · T⁴ / ξ`) -/

private lemma card_filter_ge_le {R : ℕ} (a : Fin R → ℝ) {η M : ℝ} (hη : 0 < η)
    (h2 : ellPNorm 2 a ≤ M) :
    (#{j : Fin R | η ≤ |a j|} : ℝ) ≤ M ^ 2 / η ^ 2 := by
  have hsum : ∑ j : Fin R, a j ^ 2 ≤ M ^ 2 := by
    rw [ellPNorm_two] at h2
    have hnn : 0 ≤ ∑ j : Fin R, a j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hM : 0 ≤ M := (Real.sqrt_nonneg _).trans h2
    calc ∑ j : Fin R, a j ^ 2 = √(∑ j : Fin R, a j ^ 2) ^ 2 := (Real.sq_sqrt hnn).symm
      _ ≤ M ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (∑ j : Fin R, a j ^ 2)]) h2
  have hlow : (#{j : Fin R | η ≤ |a j|} : ℝ) * η ^ 2 ≤ ∑ j : Fin R, a j ^ 2 := by
    calc (#{j : Fin R | η ≤ |a j|} : ℝ) * η ^ 2
        = ∑ _j ∈ Finset.univ.filter (fun j : Fin R => η ≤ |a j|), η ^ 2 := by simp
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin R => η ≤ |a j|), a j ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have h1 : η ≤ |a j| := (Finset.mem_filter.mp hj).2
          rw [← sq_abs (a j)]
          exact sq_le_sq' (by linarith) h1
      _ ≤ ∑ j : Fin R, a j ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  rw [le_div_iff₀ (pow_pos hη 2)]
  exact hlow.trans hsum

private def isBadSrc {R L : ℕ} (g : SmoothLabelCover R L) (S : Finset (Fin g.vertices))
    (Bset : Fin g.vertices → Finset (Fin R)) (jHeavy : Fin g.vertices → Fin R)
    (e : Cslib.PCP.Encoded.Edge ((Fin R → Fin L) × (Fin R → Fin L))) : Bool :=
  if hu : e.src < g.vertices then
    let u : Fin g.vertices := ⟨e.src, hu⟩
    decide (u ∈ S ∧ ∃ j' ∈ Bset u, j' ≠ jHeavy u ∧ e.constraint.1 j' = e.constraint.1 (jHeavy u))
  else false

private def isBadDst {R L : ℕ} (g : SmoothLabelCover R L) (S : Finset (Fin g.vertices))
    (Bset : Fin g.vertices → Finset (Fin R))
    (e : Cslib.PCP.Encoded.Edge ((Fin R → Fin L) × (Fin R → Fin L))) : Bool :=
  if hv : e.dst < g.vertices then
    let v : Fin g.vertices := ⟨e.dst, hv⟩
    decide (v ∈ S ∧ ∃ j₁ ∈ Bset v, ∃ j₂ ∈ Bset v, j₁ ≠ j₂ ∧ e.constraint.2 j₁ = e.constraint.2 j₂)
  else false

private lemma countP_isBadSrc_le {R L d : ℕ} {J KB : ℝ} {g : SmoothLabelCover R L}
    (hwf : g.WellFormed) (hreg : g.IsRegular d) (hsmooth : g.IsSmooth J)
    (S : Finset (Fin g.vertices)) (Bset : Fin g.vertices → Finset (Fin R))
    (jHeavy : Fin g.vertices → Fin R) (hKB_nn : 0 ≤ KB)
    (hB_card : ∀ {u : Fin g.vertices}, u ∈ S → ((Bset u).card : ℝ) ≤ KB) :
    (g.edges.countP (isBadSrc g S Bset jHeavy) : ℝ) ≤ KB / J * (g.edges.length : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hreg.1
  have hm_eq : g.edges.length = g.vertices * d :=
    SmoothLabelCover.length_edges_of_regular hwf hreg
  let badSrc := isBadSrc g S Bset jHeavy
  have hsplit : g.edges.countP badSrc =
      ∑ u : Fin g.vertices, g.edges.countP (fun e => decide (e.src = u.val) && badSrc e) := by
    have hgen : ∀ (l : List (Cslib.PCP.Encoded.Edge ((Fin R → Fin L) × (Fin R → Fin L)))),
        (∀ e ∈ l, e.src < g.vertices) →
        l.countP badSrc = ∑ u : Fin g.vertices,
          l.countP (fun e => decide (e.src = u.val) && badSrc e) := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro hlt
        have ha := hlt a (List.mem_cons_self ..)
        have has : ∀ e ∈ as, e.src < g.vertices := fun e he => hlt e (List.mem_cons_of_mem _ he)
        simp only [List.countP_cons, Finset.sum_add_distrib, ih has]
        congr 1
        rw [Finset.sum_eq_single ⟨a.src, ha⟩]
        · simp
        · intro u _ hne
          have hne' : a.src ≠ u.val := fun h => hne (Fin.ext h.symm)
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h
    exact hgen g.edges fun e he => (hwf.2.2 e he).1
  have hperU (u : Fin g.vertices) :
      (g.edges.countP (fun e => decide (e.src = u.val) && badSrc e) : ℝ) ≤ KB * ((d : ℝ) / J) := by
    by_cases hu : u ∈ S
    · have hunion : g.edges.countP (fun e => decide (e.src = u.val) && badSrc e) ≤
          ∑ j' ∈ Bset u, if j' ≠ jHeavy u then
            g.edges.countP (fun e =>
              decide (e.src = u.val ∧ e.constraint.1 j' = e.constraint.1 (jHeavy u)))
          else 0 := by
        have hgen : ∀ (l : List (Cslib.PCP.Encoded.Edge ((Fin R → Fin L) × (Fin R → Fin L)))),
            l.countP (fun e => decide (e.src = u.val) && badSrc e) ≤
            ∑ j' ∈ Bset u, if j' ≠ jHeavy u then
              l.countP (fun e =>
                decide (e.src = u.val ∧ e.constraint.1 j' = e.constraint.1 (jHeavy u)))
            else 0 := by
          intro l; induction l with
          | nil => simp
          | cons a as ih =>
            simp only [List.countP_cons]
            have hsum_split : (∑ j' ∈ Bset u, if j' ≠ jHeavy u then
                (as.countP (fun e => decide (e.src = u.val ∧
                  e.constraint.1 j' = e.constraint.1 (jHeavy u))) +
                  if decide (a.src = u.val ∧
                    a.constraint.1 j' = a.constraint.1 (jHeavy u)) then 1 else 0)
                else 0) =
              (∑ j' ∈ Bset u, if j' ≠ jHeavy u then
                as.countP (fun e => decide (e.src = u.val ∧
                  e.constraint.1 j' = e.constraint.1 (jHeavy u))) else 0) +
              (∑ j' ∈ Bset u, if j' ≠ jHeavy u then
                (if decide (a.src = u.val ∧
                  a.constraint.1 j' = a.constraint.1 (jHeavy u)) then 1 else 0) else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j' _ => by split_ifs <;> omega
            rw [hsum_split]
            refine Nat.add_le_add ih ?_
            by_cases hcond : (decide (a.src = u.val) && badSrc a) = true
            · rw [hcond]; simp only [↓reduceIte]
              have hsrc : a.src = u.val := of_decide_eq_true (Bool.and_eq_true_iff.mp hcond).1
              have hbad : badSrc a = true := (Bool.and_eq_true_iff.mp hcond).2
              have ha_lt : a.src < g.vertices := hsrc ▸ u.2
              simp only [badSrc, isBadSrc, ha_lt, ↓reduceDIte, decide_eq_true_eq] at hbad
              have hu_eq : (⟨a.src, ha_lt⟩ : Fin g.vertices) = u := Fin.ext hsrc
              rw [hu_eq] at hbad
              obtain ⟨_, j', hj', hne, hcol⟩ := hbad
              have h1 := Finset.single_le_sum (f := fun j' => if j' ≠ jHeavy u then
                (if decide (a.src = u.val ∧
                  a.constraint.1 j' = a.constraint.1 (jHeavy u)) then 1 else 0) else 0)
                (fun _ _ => Nat.zero_le _) hj'
              simpa [hne, hsrc, hcol] using h1
            · simp [hcond]
        exact hgen g.edges
      calc (g.edges.countP (fun e => decide (e.src = u.val) && badSrc e) : ℝ)
          ≤ ∑ j' ∈ Bset u, (if j' ≠ jHeavy u then
              (g.edges.countP (fun e =>
                decide (e.src = u.val ∧ e.constraint.1 j' = e.constraint.1 (jHeavy u))) : ℝ)
              else 0) := by
            have hcast : ((∑ j' ∈ Bset u, if j' ≠ jHeavy u then
                g.edges.countP (fun e =>
                  decide (e.src = u.val ∧ e.constraint.1 j' = e.constraint.1 (jHeavy u)))
                else 0 : ℕ) : ℝ) =
              ∑ j' ∈ Bset u, if j' ≠ jHeavy u then
                (g.edges.countP (fun e =>
                  decide (e.src = u.val ∧ e.constraint.1 j' = e.constraint.1 (jHeavy u))) : ℝ)
                else 0 := by
              rw [Nat.cast_sum]
              refine Finset.sum_congr rfl fun j' _ => by split_ifs <;> simp
            rw [← hcast]
            exact_mod_cast hunion
        _ ≤ ∑ _j' ∈ Bset u, ((d : ℝ) / J) := by
            refine Finset.sum_le_sum fun j' _ => ?_
            split_ifs with hne
            · have hsm := (hsmooth.2 u j' (jHeavy u) hne).1
              rwa [(hreg.2 u).1] at hsm
            · exact div_nonneg hd_pos.le hsmooth.1.le
        _ = ((Bset u).card : ℝ) * ((d : ℝ) / J) := by simp
        _ ≤ KB * ((d : ℝ) / J) :=
            mul_le_mul_of_nonneg_right (hB_card hu) (div_nonneg hd_pos.le hsmooth.1.le)
    · have hz : g.edges.countP (fun e => decide (e.src = u.val) && badSrc e) = 0 := by
        rw [List.countP_eq_zero]
        intro e _ hcond
        have hsrc : e.src = u.val := of_decide_eq_true (Bool.and_eq_true_iff.mp hcond).1
        have hbad : badSrc e = true := (Bool.and_eq_true_iff.mp hcond).2
        have he_lt : e.src < g.vertices := hsrc ▸ u.2
        simp only [badSrc, isBadSrc, he_lt, ↓reduceDIte, decide_eq_true_eq] at hbad
        have hu_eq : (⟨e.src, he_lt⟩ : Fin g.vertices) = u := Fin.ext hsrc
        exact hu (hu_eq ▸ hbad.1)
      rw [hz, Nat.cast_zero]
      exact mul_nonneg hKB_nn (div_nonneg hd_pos.le hsmooth.1.le)
  change (g.edges.countP badSrc : ℝ) ≤ _
  rw [hsplit, Nat.cast_sum]
  calc ∑ u : Fin g.vertices, (g.edges.countP (fun e => decide (e.src = u.val) && badSrc e) : ℝ)
      ≤ ∑ _u : Fin g.vertices, KB * ((d : ℝ) / J) := Finset.sum_le_sum fun u _ => hperU u
    _ = (g.vertices : ℝ) * (KB * ((d : ℝ) / J)) := by simp
    _ = KB / J * (g.edges.length : ℝ) := by rw [hm_eq]; push_cast; ring

private lemma countP_isBadDst_le {R L d : ℕ} {J KB : ℝ} {g : SmoothLabelCover R L}
    (hwf : g.WellFormed) (hreg : g.IsRegular d) (hsmooth : g.IsSmooth J)
    (S : Finset (Fin g.vertices)) (Bset : Fin g.vertices → Finset (Fin R))
    (hKB_nn : 0 ≤ KB)
    (hB_card : ∀ {v : Fin g.vertices}, v ∈ S → ((Bset v).card : ℝ) ≤ KB) :
    (g.edges.countP (isBadDst g S Bset) : ℝ) ≤ KB ^ 2 / J * (g.edges.length : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hreg.1
  have hm_eq : g.edges.length = g.vertices * d :=
    SmoothLabelCover.length_edges_of_regular hwf hreg
  let badDst := isBadDst g S Bset
  have hsplit : g.edges.countP badDst =
      ∑ v : Fin g.vertices, g.edges.countP (fun e => decide (e.dst = v.val) && badDst e) := by
    have hgen : ∀ (l : List (Cslib.PCP.Encoded.Edge ((Fin R → Fin L) × (Fin R → Fin L)))),
        (∀ e ∈ l, e.dst < g.vertices) →
        l.countP badDst = ∑ v : Fin g.vertices,
          l.countP (fun e => decide (e.dst = v.val) && badDst e) := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro hlt
        have ha := hlt a (List.mem_cons_self ..)
        have has : ∀ e ∈ as, e.dst < g.vertices := fun e he => hlt e (List.mem_cons_of_mem _ he)
        simp only [List.countP_cons, Finset.sum_add_distrib, ih has]
        congr 1
        rw [Finset.sum_eq_single ⟨a.dst, ha⟩]
        · simp
        · intro v _ hne
          have hne' : a.dst ≠ v.val := fun h => hne (Fin.ext h.symm)
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h
    exact hgen g.edges fun e he => (hwf.2.2 e he).2
  have hperV (v : Fin g.vertices) :
      (g.edges.countP (fun e => decide (e.dst = v.val) && badDst e) : ℝ) ≤
        KB ^ 2 * ((d : ℝ) / J) := by
    by_cases hv : v ∈ S
    · have hunion : g.edges.countP (fun e => decide (e.dst = v.val) && badDst e) ≤
          ∑ p ∈ Bset v ×ˢ Bset v, if p.1 ≠ p.2 then
            g.edges.countP (fun e =>
              decide (e.dst = v.val ∧ e.constraint.2 p.1 = e.constraint.2 p.2))
          else 0 := by
        have hgen : ∀ (l : List (Cslib.PCP.Encoded.Edge ((Fin R → Fin L) × (Fin R → Fin L)))),
            l.countP (fun e => decide (e.dst = v.val) && badDst e) ≤
            ∑ p ∈ Bset v ×ˢ Bset v, if p.1 ≠ p.2 then
              l.countP (fun e =>
                decide (e.dst = v.val ∧ e.constraint.2 p.1 = e.constraint.2 p.2))
            else 0 := by
          intro l; induction l with
          | nil => simp
          | cons a as ih =>
            simp only [List.countP_cons]
            have hsum_split : (∑ p ∈ Bset v ×ˢ Bset v, if p.1 ≠ p.2 then
                (as.countP (fun e => decide (e.dst = v.val ∧
                  e.constraint.2 p.1 = e.constraint.2 p.2)) +
                  if decide (a.dst = v.val ∧
                    a.constraint.2 p.1 = a.constraint.2 p.2) then 1 else 0)
                else 0) =
              (∑ p ∈ Bset v ×ˢ Bset v, if p.1 ≠ p.2 then
                as.countP (fun e => decide (e.dst = v.val ∧
                  e.constraint.2 p.1 = e.constraint.2 p.2)) else 0) +
              (∑ p ∈ Bset v ×ˢ Bset v, if p.1 ≠ p.2 then
                (if decide (a.dst = v.val ∧
                  a.constraint.2 p.1 = a.constraint.2 p.2) then 1 else 0) else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun p _ => by split_ifs <;> omega
            rw [hsum_split]
            refine Nat.add_le_add ih ?_
            by_cases hcond : (decide (a.dst = v.val) && badDst a) = true
            · rw [hcond]; simp only [↓reduceIte]
              have hdst : a.dst = v.val := of_decide_eq_true (Bool.and_eq_true_iff.mp hcond).1
              have hbad : badDst a = true := (Bool.and_eq_true_iff.mp hcond).2
              have ha_lt : a.dst < g.vertices := hdst ▸ v.2
              simp only [badDst, isBadDst, ha_lt, ↓reduceDIte, decide_eq_true_eq] at hbad
              have hv_eq : (⟨a.dst, ha_lt⟩ : Fin g.vertices) = v := Fin.ext hdst
              rw [hv_eq] at hbad
              obtain ⟨_, j₁, hj₁, j₂, hj₂, hne, hcol⟩ := hbad
              have hmem_prod : (j₁, j₂) ∈ Bset v ×ˢ Bset v := Finset.mem_product.mpr ⟨hj₁, hj₂⟩
              have h1 := Finset.single_le_sum (f := fun p : Fin R × Fin R => if p.1 ≠ p.2 then
                (if decide (a.dst = v.val ∧
                  a.constraint.2 p.1 = a.constraint.2 p.2) then 1 else 0) else 0)
                (fun _ _ => Nat.zero_le _) hmem_prod
              simpa [hne, hdst, hcol] using h1
            · simp [hcond]
        exact hgen g.edges
      calc (g.edges.countP (fun e => decide (e.dst = v.val) && badDst e) : ℝ)
          ≤ ∑ p ∈ Bset v ×ˢ Bset v, (if p.1 ≠ p.2 then
              (g.edges.countP (fun e =>
                decide (e.dst = v.val ∧ e.constraint.2 p.1 = e.constraint.2 p.2)) : ℝ)
              else 0) := by
            have hcast : ((∑ p ∈ Bset v ×ˢ Bset v, if p.1 ≠ p.2 then
                g.edges.countP (fun e =>
                  decide (e.dst = v.val ∧ e.constraint.2 p.1 = e.constraint.2 p.2))
                else 0 : ℕ) : ℝ) =
              ∑ p ∈ Bset v ×ˢ Bset v, if p.1 ≠ p.2 then
                (g.edges.countP (fun e =>
                  decide (e.dst = v.val ∧ e.constraint.2 p.1 = e.constraint.2 p.2)) : ℝ)
                else 0 := by
              rw [Nat.cast_sum]
              refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
            rw [← hcast]
            exact_mod_cast hunion
        _ ≤ ∑ _p ∈ Bset v ×ˢ Bset v, ((d : ℝ) / J) := by
            refine Finset.sum_le_sum fun p _ => ?_
            split_ifs with hne
            · have hsm := (hsmooth.2 v p.1 p.2 hne).2
              rwa [(hreg.2 v).2] at hsm
            · exact div_nonneg hd_pos.le hsmooth.1.le
        _ = (((Bset v).card : ℝ) ^ 2) * ((d : ℝ) / J) := by simp [Finset.card_product, sq]
        _ ≤ KB ^ 2 * ((d : ℝ) / J) := by
            refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hd_pos.le hsmooth.1.le)
            exact sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (Bset v).card]) (hB_card hv)
    · have hz : g.edges.countP (fun e => decide (e.dst = v.val) && badDst e) = 0 := by
        rw [List.countP_eq_zero]
        intro e _ hcond
        have hdst : e.dst = v.val := of_decide_eq_true (Bool.and_eq_true_iff.mp hcond).1
        have hbad : badDst e = true := (Bool.and_eq_true_iff.mp hcond).2
        have he_lt : e.dst < g.vertices := hdst ▸ v.2
        simp only [badDst, isBadDst, he_lt, ↓reduceDIte, decide_eq_true_eq] at hbad
        have hv_eq : (⟨e.dst, he_lt⟩ : Fin g.vertices) = v := Fin.ext hdst
        exact hv (hv_eq ▸ hbad.1)
      rw [hz, Nat.cast_zero]
      exact mul_nonneg (sq_nonneg KB) (div_nonneg hd_pos.le hsmooth.1.le)
  change (g.edges.countP badDst : ℝ) ≤ _
  rw [hsplit, Nat.cast_sum]
  calc ∑ v : Fin g.vertices, (g.edges.countP (fun e => decide (e.dst = v.val) && badDst e) : ℝ)
      ≤ ∑ _v : Fin g.vertices, KB ^ 2 * ((d : ℝ) / J) := Finset.sum_le_sum fun v _ => hperV v
    _ = (g.vertices : ℝ) * (KB ^ 2 * ((d : ℝ) / J)) := by simp
    _ = KB ^ 2 / J * (g.edges.length : ℝ) := by rw [hm_eq]; push_cast; ring

private lemma goodEdge_exists_Hset_match {R L T : ℕ} {τ : ℝ} {g : SmoothLabelCover R L}
    (hT : 0 < T) (hτ : 0 < τ) (hwf : g.WellFormed) (hDto1 : g.IsDToOne T)
    {w : Fin g.vertices → Fin R → ℝ} (hw : w ∈ consistencySubspace g)
    (S : Finset (Fin g.vertices)) (jHeavy : Fin g.vertices → Fin R)
    (hjHeavy_spec : ∀ {v : Fin g.vertices}, v ∈ S → τ < |w v (jHeavy v)|)
    {e : Cslib.PCP.Encoded.Edge ((Fin R → Fin L) × (Fin R → Fin L))} (he : e ∈ g.edges)
    (hgood : (decide (e.src ∈ S.image Fin.val ∧ e.dst ∈ S.image Fin.val) &&
      !isBadSrc g S (fun v => Finset.univ.filter fun j => τ / (4 * (T : ℝ)) ≤ |w v j|) jHeavy e &&
      !isBadDst g S (fun v => Finset.univ.filter fun j => τ / (4 * (T : ℝ)) ≤ |w v j|) e) = true) :
    ∃ (hu : e.src < g.vertices) (hv : e.dst < g.vertices),
      ⟨e.src, hu⟩ ∈ S ∧ ⟨e.dst, hv⟩ ∈ S ∧
      ∃ j'' ∈ (Finset.univ.filter fun j : Fin R => τ / 4 ≤ |w ⟨e.dst, hv⟩ j|),
        e.constraint.1 (jHeavy ⟨e.src, hu⟩) = e.constraint.2 j'' := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  let Bset : Fin g.vertices → Finset (Fin R) :=
    fun v => Finset.univ.filter fun j => τ / (4 * (T : ℝ)) ≤ |w v j|
  have ⟨hu, hv⟩ := hwf.2.2 e he
  let u : Fin g.vertices := ⟨e.src, hu⟩
  let v : Fin g.vertices := ⟨e.dst, hv⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hgood
  obtain ⟨⟨⟨hu_img, hv_img⟩, hnotSrc⟩, hnotDst⟩ := hgood
  have huS : u ∈ S := by
    obtain ⟨u', hu', hval⟩ := Finset.mem_image.mp hu_img
    rwa [show u = u' from Fin.ext hval.symm]
  have hvS : v ∈ S := by
    obtain ⟨v', hv', hval⟩ := Finset.mem_image.mp hv_img
    rwa [show v = v' from Fin.ext hval.symm]
  refine ⟨hu, hv, huS, hvS, ?_⟩
  set i : Fin L := e.constraint.1 (jHeavy u)
  set F₁ := Finset.univ.filter fun j : Fin R => e.constraint.1 j = i
  set F₂ := Finset.univ.filter fun j : Fin R => e.constraint.2 j = i
  have hF₁_card : (F₁.card : ℝ) ≤ (T : ℝ) := by exact_mod_cast (hDto1 e he i).1
  have hF₂_card : (F₂.card : ℝ) ≤ (T : ℝ) := by exact_mod_cast (hDto1 e he i).2
  have hcons : ∑ j ∈ F₁, w u j = ∑ j ∈ F₂, w v j := hw e he hu hv i
  have hnot_in_Bu : ∀ j' ∈ F₁.erase (jHeavy u), |w u j'| < τ / (4 * (T : ℝ)) := by
    intro j' hj'
    have ⟨hne, hmem⟩ := Finset.mem_erase.mp hj'
    have hcol : e.constraint.1 j' = e.constraint.1 (jHeavy u) := (Finset.mem_filter.mp hmem).2
    by_contra hge
    push Not at hge
    have hj'B : j' ∈ Bset u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
    have hbad : isBadSrc g S Bset jHeavy e = true := by
      simp only [isBadSrc, hu, ↓reduceDIte, decide_eq_true_eq]
      exact ⟨huS, j', hj'B, hne, hcol⟩
    rw [hbad] at hnotSrc; exact Bool.false_ne_true hnotSrc.symm
  have hF₁_rest : |∑ j' ∈ F₁.erase (jHeavy u), w u j'| ≤ τ / 4 := by
    have hsub_card : ((F₁.erase (jHeavy u)).card : ℝ) ≤ (T : ℝ) :=
      le_trans (by exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)) hF₁_card
    calc |∑ j' ∈ F₁.erase (jHeavy u), w u j'|
        ≤ ∑ j' ∈ F₁.erase (jHeavy u), |w u j'| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j' ∈ F₁.erase (jHeavy u), (τ / (4 * (T : ℝ))) :=
          Finset.sum_le_sum fun j' hj' => (hnot_in_Bu j' hj').le
      _ = ((F₁.erase (jHeavy u)).card : ℝ) * (τ / (4 * (T : ℝ))) := by simp
      _ ≤ (T : ℝ) * (τ / (4 * (T : ℝ))) := mul_le_mul_of_nonneg_right hsub_card (by positivity)
      _ = τ / 4 := by field_simp [hT_pos.ne']
  have hj_mem_F₁ : jHeavy u ∈ F₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hF₂_big : 3 * τ / 4 < |∑ j ∈ F₂, w v j| := by
    rw [← hcons, ← Finset.add_sum_erase _ _ hj_mem_F₁]
    have htri := abs_sub_abs_le_abs_sub (w u (jHeavy u)) (-(∑ j' ∈ F₁.erase (jHeavy u), w u j'))
    rw [sub_neg_eq_add, abs_neg] at htri
    linarith [hjHeavy_spec huS, hF₁_rest]
  have hF₂_small : |∑ j ∈ F₂ \ Bset v, w v j| ≤ τ / 4 := by
    have hsub_card : ((F₂ \ Bset v).card : ℝ) ≤ (T : ℝ) :=
      le_trans (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset) hF₂_card
    calc |∑ j ∈ F₂ \ Bset v, w v j|
        ≤ ∑ j ∈ F₂ \ Bset v, |w v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ F₂ \ Bset v, (τ / (4 * (T : ℝ))) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hnotB : j ∉ Bset v := (Finset.mem_sdiff.mp hj).2
          simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotB
          exact hnotB.le
      _ = ((F₂ \ Bset v).card : ℝ) * (τ / (4 * (T : ℝ))) := by simp
      _ ≤ (T : ℝ) * (τ / (4 * (T : ℝ))) := mul_le_mul_of_nonneg_right hsub_card (by positivity)
      _ = τ / 4 := by field_simp [hT_pos.ne']
  have hF₂_inter : τ / 2 < |∑ j ∈ F₂ ∩ Bset v, w v j| := by
    have hpart : ∑ j ∈ F₂, w v j = (∑ j ∈ F₂ ∩ Bset v, w v j) + ∑ j ∈ F₂ \ Bset v, w v j := by
      have hdisj : Disjoint (F₂ ∩ Bset v) (F₂ \ Bset v) :=
        Finset.disjoint_left.mpr fun j h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hunion : (F₂ ∩ Bset v) ∪ (F₂ \ Bset v) = F₂ := by
        ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← Finset.sum_union hdisj, hunion]
    rw [hpart] at hF₂_big
    linarith [abs_add_le (∑ j ∈ F₂ ∩ Bset v, w v j) (∑ j ∈ F₂ \ Bset v, w v j), hF₂_small]
  have hne_inter : (F₂ ∩ Bset v).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty, abs_zero] at hF₂_inter
    linarith
  obtain ⟨j'', hj''⟩ := hne_inter
  have hsing : F₂ ∩ Bset v = {j''} := by
    ext j
    simp only [Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hne
      have hbad : isBadDst g S Bset e = true := by
        simp only [isBadDst, hv, ↓reduceDIte, decide_eq_true_eq]
        refine ⟨hvS, j, (Finset.mem_inter.mp hj).2, j'', (Finset.mem_inter.mp hj'').2, hne, ?_⟩
        exact ((Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2).trans
          ((Finset.mem_filter.mp (Finset.mem_inter.mp hj'').1).2).symm
      rw [hbad] at hnotDst; exact Bool.false_ne_true hnotDst.symm
    · rintro rfl; exact hj''
  rw [hsing, Finset.sum_singleton] at hF₂_inter
  refine ⟨j'', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩,
    ((Finset.mem_filter.mp (Finset.mem_inter.mp hj'').1).2).symm⟩

private lemma goodEdge_countP_mul_le_opt {R L : ℕ} {g : SmoothLabelCover R L} (hR : 0 < R)
    (hloop : g.IsSelfLoopTrivial) (hm : 0 < g.edges.length)
    (S : Finset (Fin g.vertices)) (Hset : Fin g.vertices → Finset (Fin R))
    (jHeavy : Fin g.vertices → Fin R) {KH : ℝ} (hKH : 0 < KH)
    (hH_card : ∀ {v : Fin g.vertices}, v ∈ S → ((Hset v).card : ℝ) ≤ KH)
    (hH_ne : ∀ {v : Fin g.vertices}, v ∈ S → (Hset v).Nonempty)
    (goodEdge : Cslib.PCP.Encoded.Edge ((Fin R → Fin L) × (Fin R → Fin L)) → Bool)
    (hgood_match : ∀ e ∈ g.edges, goodEdge e = true →
      ∃ (hu : e.src < g.vertices) (hv : e.dst < g.vertices),
        ⟨e.src, hu⟩ ∈ S ∧ ⟨e.dst, hv⟩ ∈ S ∧
        ∃ j'' ∈ Hset ⟨e.dst, hv⟩, e.constraint.1 (jHeavy ⟨e.src, hu⟩) = e.constraint.2 j'') :
    (g.edges.countP goodEdge : ℝ) * (1 / (4 * KH)) ≤ (g.edges.length : ℝ) * g.opt := by
  have hm_pos : (0 : ℝ) < (g.edges.length : ℝ) := Nat.cast_pos.mpr hm
  let h0_fin : Fin R := ⟨0, hR⟩
  let p (v : Fin g.vertices) (j : Fin R) : ℝ :=
    if v ∈ S then
      (if j = jHeavy v then (1 : ℝ) / 2 else 0) +
      (if j ∈ Hset v then (1 : ℝ) / (2 * ((Hset v).card : ℝ)) else 0)
    else if j = h0_fin then 1 else 0
  have hp_nonneg (v : Fin g.vertices) (j : Fin R) : 0 ≤ p v j := by
    dsimp only [p]; split_ifs <;> positivity
  have hp_sum (v : Fin g.vertices) : ∑ j : Fin R, p v j = 1 := by
    dsimp only [p]
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceIte, Finset.sum_add_distrib]
      have h1 : ∑ j : Fin R, (if j = jHeavy v then (1 : ℝ) / 2 else 0) = 1 / 2 := by simp
      have hpos : (0 : ℝ) < ((Hset v).card : ℝ) := by exact_mod_cast (hH_ne hv).card_pos
      have h2 : ∑ j : Fin R, (if j ∈ Hset v then (1 : ℝ) / (2 * ((Hset v).card : ℝ)) else 0) =
          1 / 2 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        field_simp [hpos.ne']
      rw [h1, h2]; norm_num
    · simp [hv]
  have hp_le_one (v : Fin g.vertices) (j : Fin R) : p v j ≤ 1 := by
    calc p v j ≤ ∑ j' : Fin R, p v j' :=
          Finset.single_le_sum (fun j' _ => hp_nonneg v j') (Finset.mem_univ j)
      _ = 1 := hp_sum v
  let W (ℓ : Fin g.vertices → Fin R) : ℝ := ∏ v : Fin g.vertices, p v (ℓ v)
  have hW_nonneg (ℓ : Fin g.vertices → Fin R) : 0 ≤ W ℓ :=
    Finset.prod_nonneg fun v _ => hp_nonneg v (ℓ v)
  have hW_sum : ∑ ℓ : Fin g.vertices → Fin R, W ℓ = 1 := sum_prod_weights_eq_one p hp_sum
  have hedge_avg (e : Cslib.PCP.Encoded.Edge ((Fin R → Fin L) × (Fin R → Fin L)))
      (he : e ∈ g.edges) :
      (if goodEdge e then 1 / (4 * KH) else 0) ≤
        ∑ ℓ : Fin g.vertices → Fin R, W ℓ *
          (if h : e.src < g.vertices ∧ e.dst < g.vertices then
            if e.constraint.1 (ℓ ⟨e.src, h.1⟩) = e.constraint.2 (ℓ ⟨e.dst, h.2⟩) then 1 else 0
          else 0) := by
    by_cases hgood : goodEdge e = true
    · simp only [hgood, ↓reduceIte]
      obtain ⟨hu, hv, huS, hvS, j'', hj''H, hcol⟩ := hgood_match e he hgood
      set u : Fin g.vertices := ⟨e.src, hu⟩
      set v : Fin g.vertices := ⟨e.dst, hv⟩
      have hpu : (1 : ℝ) / 2 ≤ p u (jHeavy u) := by
        dsimp only [p]
        simp only [huS, ↓reduceIte]
        have : 0 ≤ (if jHeavy u ∈ Hset u then (1 : ℝ) / (2 * ((Hset u).card : ℝ)) else 0) := by
          split_ifs <;> positivity
        linarith
      have hpv : 1 / (2 * KH) ≤ p v j'' := by
        dsimp only [p]
        simp only [hvS, hj''H, ↓reduceIte]
        have hpos : (0 : ℝ) < ((Hset v).card : ℝ) := by exact_mod_cast (hH_ne hvS).card_pos
        have hbound : 1 / (2 * KH) ≤ 1 / (2 * ((Hset v).card : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith [hH_card hvS])
        have h0 : 0 ≤ (if j'' = jHeavy v then (1 : ℝ) / 2 else 0) := by split_ifs <;> positivity
        linarith
      have hprod_lb : 1 / (4 * KH) ≤ p u (jHeavy u) * p v j'' := by
        calc 1 / (4 * KH) = (1 / 2) * (1 / (2 * KH)) := by ring
          _ ≤ p u (jHeavy u) * p v j'' := mul_le_mul hpu hpv (by positivity) (by positivity)
      by_cases huv : u = v
      · have hsd : e.src = e.dst := congrArg Fin.val huv
        have hc_eq : e.constraint.1 = e.constraint.2 := hloop e he hsd
        have hterm (ℓ : Fin g.vertices → Fin R) :
            W ℓ * (if h : e.src < g.vertices ∧ e.dst < g.vertices then
              if e.constraint.1 (ℓ ⟨e.src, h.1⟩) = e.constraint.2 (ℓ ⟨e.dst, h.2⟩) then 1 else 0
            else 0) = W ℓ := by
          simp only [hu, hv, and_self, ↓reduceDIte, hc_eq]
          have hfin : (⟨e.src, hu⟩ : Fin g.vertices) = ⟨e.dst, hv⟩ := Fin.ext hsd
          rw [hfin]; simp
        simp_rw [hterm]
        rw [hW_sum]
        have hmul1 : p u (jHeavy u) * p v j'' ≤ 1 := by
          calc p u (jHeavy u) * p v j'' ≤ 1 * 1 :=
                mul_le_mul (hp_le_one _ _) (hp_le_one _ _) (hp_nonneg _ _) zero_le_one
            _ = 1 := one_mul 1
        exact hprod_lb.trans hmul1
      · calc 1 / (4 * KH) ≤ p u (jHeavy u) * p v j'' := hprod_lb
          _ = ∑ ℓ : Fin g.vertices → Fin R, (if ℓ u = jHeavy u ∧ ℓ v = j'' then W ℓ else 0) :=
              (sum_prod_weights_pair p hp_sum huv (jHeavy u) j'').symm
          _ ≤ ∑ ℓ : Fin g.vertices → Fin R, W ℓ *
                (if h : e.src < g.vertices ∧ e.dst < g.vertices then
                  if e.constraint.1 (ℓ ⟨e.src, h.1⟩) = e.constraint.2 (ℓ ⟨e.dst, h.2⟩) then 1 else 0
                else 0) := by
              refine Finset.sum_le_sum fun ℓ _ => ?_
              simp only [hu, hv, and_self, ↓reduceDIte]
              by_cases hmatch : ℓ u = jHeavy u ∧ ℓ v = j''
              · simp only [hmatch, and_self, ↓reduceIte]
                have hsat : e.constraint.1 (ℓ u) = e.constraint.2 (ℓ v) := by
                  rw [hmatch.1, hmatch.2]; exact hcol
                change W ℓ ≤ W ℓ * (if e.constraint.1 (ℓ u) = e.constraint.2 (ℓ v) then 1 else 0)
                simp [hsat]
              · simp only [hmatch, ↓reduceIte]
                exact mul_nonneg (hW_nonneg ℓ) (by split_ifs <;> norm_num)
    · simp only [hgood, Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_nonneg fun ℓ _ => mul_nonneg (hW_nonneg ℓ) (by split_ifs <;> norm_num)
  have hsum_sat : ∑ ℓ : Fin g.vertices → Fin R, W ℓ * g.satFrac ℓ ≤ g.opt := by
    calc ∑ ℓ : Fin g.vertices → Fin R, W ℓ * g.satFrac ℓ
        ≤ ∑ ℓ : Fin g.vertices → Fin R, W ℓ * g.opt :=
          Finset.sum_le_sum fun ℓ _ =>
            mul_le_mul_of_nonneg_left (SmoothLabelCover.satFrac_le_opt g ℓ) (hW_nonneg ℓ)
      _ = (∑ ℓ : Fin g.vertices → Fin R, W ℓ) * g.opt := (Finset.sum_mul _ _ _).symm
      _ = g.opt := by rw [hW_sum, one_mul]
  have hsat_eq (ℓ : Fin g.vertices → Fin R) :
      (g.edges.length : ℝ) * g.satFrac ℓ =
        ∑ i : Fin g.edges.length,
          (if h : (g.edges.get i).src < g.vertices ∧ (g.edges.get i).dst < g.vertices then
            if (g.edges.get i).constraint.1 (ℓ ⟨(g.edges.get i).src, h.1⟩) =
                (g.edges.get i).constraint.2 (ℓ ⟨(g.edges.get i).dst, h.2⟩) then (1 : ℝ) else 0
          else 0) := by
    rw [SmoothLabelCover.satFrac_eq]
    rw [mul_div_cancel₀ _ hm_pos.ne', SmoothLabelCover.countP_eq_card_fin, Finset.card_filter,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp_all
  have h1 : (g.edges.countP goodEdge : ℝ) * (1 / (4 * KH)) =
      ∑ i : Fin g.edges.length, if goodEdge (g.edges.get i) then 1 / (4 * KH) else 0 := by
    rw [SmoothLabelCover.countP_eq_card_fin, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [h1]
  calc ∑ i : Fin g.edges.length, (if goodEdge (g.edges.get i) then 1 / (4 * KH) else 0)
      ≤ ∑ i : Fin g.edges.length, ∑ ℓ : Fin g.vertices → Fin R, W ℓ *
          (if h : (g.edges.get i).src < g.vertices ∧ (g.edges.get i).dst < g.vertices then
            if (g.edges.get i).constraint.1 (ℓ ⟨(g.edges.get i).src, h.1⟩) =
                (g.edges.get i).constraint.2 (ℓ ⟨(g.edges.get i).dst, h.2⟩) then 1 else 0
          else 0) := Finset.sum_le_sum fun i _ => hedge_avg (g.edges.get i) (List.get_mem _ _)
    _ = ∑ ℓ : Fin g.vertices → Fin R, W ℓ * ((g.edges.length : ℝ) * g.satFrac ℓ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [hsat_eq ℓ, Finset.mul_sum]
    _ = (g.edges.length : ℝ) * ∑ ℓ : Fin g.vertices → Fin R, W ℓ * g.satFrac ℓ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ => by ring
    _ ≤ (g.edges.length : ℝ) * g.opt := mul_le_mul_of_nonneg_left hsum_sat hm_pos.le

/-- **Repaired Lemma 2.8 (Consistent Vector Form)**.
Let `g` be a structurally valid `T`-to-1 Smooth Label Cover instance (`T ≥ 1`) with `g.opt ≤ ξ`
(`0 < ξ ≤ 1`) and smoothness `J ≥ 2 · T⁴ / ξ`. Then for every `w ∈ consistencySubspace g`, the
number of vertices `v` with `‖w_v‖_{ℓ_∞} > ξ^(1/14)` and `‖w_v‖_{ℓ_2} ≤ ξ^(-1/28)` is at most
`32 · ξ^(1/14) · g.vertices`. -/
theorem consistencySubspace_influential_card_le {R L d T : ℕ} {J ξ : ℝ}
    {g : SmoothLabelCover R L} (hR : 0 < R) (hT : 0 < T)
    (hvalid : g.IsValid d T J) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hopt : g.opt ≤ ξ) (hJ : 2 * (T : ℝ) ^ 4 / ξ ≤ J)
    {w : Fin g.vertices → Fin R → ℝ} (hw : w ∈ consistencySubspace g) :
    (#{v : Fin g.vertices |
      ξ ^ ((1 : ℝ) / 14) < ellPNorm ⊤ (w v) ∧
      ellPNorm 2 (w v) ≤ ξ ^ (-(1 : ℝ) / 28)} : ℝ) ≤
      32 * ξ ^ ((1 : ℝ) / 14) * g.vertices := by
  have : NeZero R := ⟨hR.ne'⟩
  rcases hvalid with ⟨hwf, hloop, hreg, _, hDto1, hsmooth, hexp⟩
  set τ : ℝ := ξ ^ ((1 : ℝ) / 14)
  set M : ℝ := ξ ^ (-(1 : ℝ) / 28)
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hξ0 _
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hξ0 _
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hn_pos : (0 : ℝ) < (g.vertices : ℝ) := by exact_mod_cast hwf.1
  have hm_eq : g.edges.length = g.vertices * d := SmoothLabelCover.length_edges_of_regular hwf hreg
  have hm_pos : (0 : ℝ) < (g.edges.length : ℝ) := by exact_mod_cast hwf.2.1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hreg.1
  set S : Finset (Fin g.vertices) := Finset.univ.filter fun v =>
    τ < ellPNorm ⊤ (w v) ∧ ellPNorm 2 (w v) ≤ M
  -- Prove by contradiction
  by_contra hbig
  push Not at hbig
  -- Step 1: Exponent identities
  have hM2 : M ^ 2 = ξ ^ (-(1 : ℝ) / 14) := by
    dsimp only [M]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hξ0.le]
    congr 1; norm_num
  have hτ2 : τ ^ 2 = ξ ^ ((2 : ℝ) / 14) := by
    dsimp only [τ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hξ0.le]
    congr 1; norm_num
  have hM2_div_τ2 : M ^ 2 / τ ^ 2 = ξ ^ (-(3 : ℝ) / 14) := by
    rw [hM2, hτ2, ← Real.rpow_sub hξ0]
    congr 1; norm_num
  have hM4_div_τ4 : (M ^ 2 / τ ^ 2) ^ 2 = ξ ^ (-(6 : ℝ) / 14) := by
    rw [hM2_div_τ2, ← Real.rpow_natCast, ← Real.rpow_mul hξ0.le]
    congr 1; norm_num
  -- Step 2: For each v ∈ S, pick a heavy coordinate j_v with |w v j_v| > τ
  have hex_heavy (v : Fin g.vertices) (hv : v ∈ S) : ∃ j : Fin R, τ < |w v j| := by
    have hinf : τ < ellPNorm ⊤ (w v) := (Finset.mem_filter.mp hv).2.1
    rw [ellPNorm_top] at hinf
    by_contra hall
    push Not at hall
    have hle : ‖w v‖ ≤ τ := (pi_norm_le_iff_of_nonneg hτ_pos.le).mpr fun j => by
      simpa [Real.norm_eq_abs] using hall j
    linarith
  have h0_fin : Fin R := ⟨0, hR⟩
  let jHeavy (v : Fin g.vertices) : Fin R :=
    if hv : v ∈ S then Classical.choose (hex_heavy v hv) else h0_fin
  have hjHeavy_spec {v : Fin g.vertices} (hv : v ∈ S) : τ < |w v (jHeavy v)| := by
    simp only [jHeavy, hv, ↓reduceDIte]
    exact Classical.choose_spec (hex_heavy v hv)
  -- Step 3: Candidate sets B_v (threshold τ/(4T)) and H_v (threshold τ/4)
  let Bset (v : Fin g.vertices) : Finset (Fin R) :=
    Finset.univ.filter fun j => τ / (4 * (T : ℝ)) ≤ |w v j|
  let Hset (v : Fin g.vertices) : Finset (Fin R) :=
    Finset.univ.filter fun j => τ / 4 ≤ |w v j|
  have hB_card {v : Fin g.vertices} (hv : v ∈ S) :
      ((Bset v).card : ℝ) ≤ 16 * (T : ℝ) ^ 2 * ξ ^ (-(3 : ℝ) / 14) := by
    have h2 := (Finset.mem_filter.mp hv).2.2
    have h1 := card_filter_ge_le (w v) (by positivity : 0 < τ / (4 * (T : ℝ))) h2
    calc ((Bset v).card : ℝ) ≤ M ^ 2 / (τ / (4 * (T : ℝ))) ^ 2 := h1
      _ = 16 * (T : ℝ) ^ 2 * (M ^ 2 / τ ^ 2) := by field_simp; ring
      _ = 16 * (T : ℝ) ^ 2 * ξ ^ (-(3 : ℝ) / 14) := by rw [hM2_div_τ2]
  have hH_card {v : Fin g.vertices} (hv : v ∈ S) :
      ((Hset v).card : ℝ) ≤ 16 * ξ ^ (-(3 : ℝ) / 14) := by
    have h2 := (Finset.mem_filter.mp hv).2.2
    have h1 := card_filter_ge_le (w v) (by positivity : 0 < τ / 4) h2
    calc ((Hset v).card : ℝ) ≤ M ^ 2 / (τ / 4) ^ 2 := h1
      _ = 16 * (M ^ 2 / τ ^ 2) := by field_simp; ring
      _ = 16 * ξ ^ (-(3 : ℝ) / 14) := by rw [hM2_div_τ2]
  have hH_nonempty {v : Fin g.vertices} (hv : v ∈ S) : (Hset v).Nonempty := by
    refine ⟨jHeavy v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    linarith [hjHeavy_spec hv]
  -- Step 4: Weak expansion gives |E(S, S)| > 512 · ξ^(2/14) · |E|
  have hE_SS : 512 * ξ ^ ((2 : ℝ) / 14) * (g.edges.length : ℝ) ≤
      (g.edges.countP (fun e =>
        decide (e.src ∈ S.image Fin.val ∧ e.dst ∈ S.image Fin.val)) : ℝ) := by
    have hwe := hexp S
    have hδ : 32 * τ ≤ (S.card : ℝ) / (g.vertices : ℝ) := by
      rw [le_div_iff₀ hn_pos]; exact hbig.le
    have hsq : 512 * ξ ^ ((2 : ℝ) / 14) ≤ (((S.card : ℝ) / (g.vertices : ℝ)) ^ 2) / 2 := by
      rw [← hτ2]
      have : (32 * τ) ^ 2 ≤ ((S.card : ℝ) / (g.vertices : ℝ)) ^ 2 :=
        sq_le_sq' (by linarith [div_nonneg (Nat.cast_nonneg S.card) hn_pos.le]) hδ
      linarith
    exact (mul_le_mul_of_nonneg_right hsq hm_pos.le).trans hwe
  -- Step 5: Bound bad edges via `countP_isBadSrc_le` and `countP_isBadDst_le`
  let badSrc := isBadSrc g S Bset jHeavy
  let badDst := isBadDst g S Bset
  have hbadSrc_le : (g.edges.countP badSrc : ℝ) ≤
      16 * (T : ℝ) ^ 2 * ξ ^ (-(3 : ℝ) / 14) / J * (g.edges.length : ℝ) :=
    countP_isBadSrc_le hwf hreg hsmooth S Bset jHeavy (by positivity) hB_card
  have hbadDst_le : (g.edges.countP badDst : ℝ) ≤
      256 * (T : ℝ) ^ 4 * ξ ^ (-(6 : ℝ) / 14) / J * (g.edges.length : ℝ) := by
    have h1 := countP_isBadDst_le hwf hreg hsmooth S Bset (by positivity) hB_card
    have hsq : (16 * (T : ℝ) ^ 2 * ξ ^ (-(3 : ℝ) / 14)) ^ 2 =
        256 * (T : ℝ) ^ 4 * ξ ^ (-(6 : ℝ) / 14) := by
      have hξsq : (ξ ^ (-(3 : ℝ) / 14)) ^ 2 = ξ ^ (-(6 : ℝ) / 14) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hξ0.le]
        congr 1; norm_num
      calc (16 * (T : ℝ) ^ 2 * ξ ^ (-(3 : ℝ) / 14)) ^ 2
          = 256 * (T : ℝ) ^ 4 * (ξ ^ (-(3 : ℝ) / 14)) ^ 2 := by ring
        _ = 256 * (T : ℝ) ^ 4 * ξ ^ (-(6 : ℝ) / 14) := by rw [hξsq]
    rwa [hsq] at h1
  -- Step 6: Good edges inside E(S, S)
  let goodEdge (e : Cslib.PCP.Encoded.Edge ((Fin R → Fin L) × (Fin R → Fin L))) : Bool :=
    decide (e.src ∈ S.image Fin.val ∧ e.dst ∈ S.image Fin.val) && !badSrc e && !badDst e
  have hgood_count : 256 * ξ ^ ((2 : ℝ) / 14) * (g.edges.length : ℝ) ≤
      (g.edges.countP goodEdge : ℝ) := by
    have hnat : g.edges.countP (fun e =>
        decide (e.src ∈ S.image Fin.val ∧ e.dst ∈ S.image Fin.val)) ≤
        g.edges.countP goodEdge + g.edges.countP badSrc + g.edges.countP badDst := by
      have hgen : ∀ {α : Type} (p q r : α → Bool) (l : List α),
          l.countP p ≤ l.countP (fun x => p x && !q x && !r x) + l.countP q + l.countP r := by
        intro α p q r l
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.countP_cons]
          cases p a <;> cases q a <;> cases r a <;> simp only [Bool.and_true, Bool.and_false,
            Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true] <;> omega
      exact hgen _ _ _ g.edges
    have hreal : (g.edges.countP (fun e =>
        decide (e.src ∈ S.image Fin.val ∧ e.dst ∈ S.image Fin.val)) : ℝ) ≤
        (g.edges.countP goodEdge : ℝ) + (g.edges.countP badSrc : ℝ) +
          (g.edges.countP badDst : ℝ) := by exact_mod_cast hnat
    have hξ_pow1 : ξ ^ (-(3 : ℝ) / 14) ≤ ξ ^ (-(6 : ℝ) / 14) :=
      Real.rpow_le_rpow_of_exponent_ge hξ0 hξ1 (by norm_num)
    have hT24 : (T : ℝ) ^ 2 ≤ (T : ℝ) ^ 4 := by nlinarith [sq_nonneg ((T : ℝ) - 1)]
    have hbad_sum : 16 * (T : ℝ) ^ 2 * ξ ^ (-(3 : ℝ) / 14) / J +
        256 * (T : ℝ) ^ 4 * ξ ^ (-(6 : ℝ) / 14) / J ≤ 256 * ξ ^ ((2 : ℝ) / 14) := by
      have h1 : 16 * (T : ℝ) ^ 2 * ξ ^ (-(3 : ℝ) / 14) ≤
          16 * (T : ℝ) ^ 4 * ξ ^ (-(6 : ℝ) / 14) := by
        have hnn : 0 ≤ ξ ^ (-(3 : ℝ) / 14) := Real.rpow_nonneg hξ0.le _
        have hnn4 : 0 ≤ (T : ℝ) ^ 4 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hT24 hnn, mul_le_mul_of_nonneg_left hξ_pow1 hnn4]
      have hnum : (16 * (T : ℝ) ^ 2 * ξ ^ (-(3 : ℝ) / 14) +
          256 * (T : ℝ) ^ 4 * ξ ^ (-(6 : ℝ) / 14)) / J ≤
          272 * (T : ℝ) ^ 4 * ξ ^ (-(6 : ℝ) / 14) / (2 * (T : ℝ) ^ 4 / ξ) := by
        calc (16 * (T : ℝ) ^ 2 * ξ ^ (-(3 : ℝ) / 14) +
              256 * (T : ℝ) ^ 4 * ξ ^ (-(6 : ℝ) / 14)) / J
            ≤ (272 * (T : ℝ) ^ 4 * ξ ^ (-(6 : ℝ) / 14)) / J :=
              div_le_div_of_nonneg_right (by linarith) hsmooth.1.le
          _ ≤ (272 * (T : ℝ) ^ 4 * ξ ^ (-(6 : ℝ) / 14)) / (2 * (T : ℝ) ^ 4 / ξ) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hJ
      have hsimp : 272 * (T : ℝ) ^ 4 * ξ ^ (-(6 : ℝ) / 14) / (2 * (T : ℝ) ^ 4 / ξ) =
          136 * ξ ^ ((8 : ℝ) / 14) := by
        have hT4_ne : (T : ℝ) ^ 4 ≠ 0 := by positivity
        have hξ_eq : ξ ^ (-(6 : ℝ) / 14) * ξ = ξ ^ ((8 : ℝ) / 14) := by
          calc ξ ^ (-(6 : ℝ) / 14) * ξ
              = ξ ^ (-(6 : ℝ) / 14) * ξ ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = ξ ^ (-(6 : ℝ) / 14 + 1) := (Real.rpow_add hξ0 _ _).symm
            _ = ξ ^ ((8 : ℝ) / 14) := by congr 1; norm_num
        field_simp [hT4_ne, hξ0.ne']
        linarith [hξ_eq]
      have hξ82 : ξ ^ ((8 : ℝ) / 14) ≤ ξ ^ ((2 : ℝ) / 14) :=
        Real.rpow_le_rpow_of_exponent_ge hξ0 hξ1 (by norm_num)
      rw [← add_div]
      calc (16 * (T : ℝ) ^ 2 * ξ ^ (-(3 : ℝ) / 14) +
            256 * (T : ℝ) ^ 4 * ξ ^ (-(6 : ℝ) / 14)) / J
          ≤ 136 * ξ ^ ((8 : ℝ) / 14) := by rw [← hsimp]; exact hnum
        _ ≤ 256 * ξ ^ ((2 : ℝ) / 14) := by
            nlinarith [Real.rpow_nonneg hξ0.le ((2 : ℝ) / 14)]
    have hbad_tot : (g.edges.countP badSrc : ℝ) + (g.edges.countP badDst : ℝ) ≤
        256 * ξ ^ ((2 : ℝ) / 14) * (g.edges.length : ℝ) := by
      calc (g.edges.countP badSrc : ℝ) + (g.edges.countP badDst : ℝ)
          ≤ 16 * (T : ℝ) ^ 2 * ξ ^ (-(3 : ℝ) / 14) / J * (g.edges.length : ℝ) +
            256 * (T : ℝ) ^ 4 * ξ ^ (-(6 : ℝ) / 14) / J * (g.edges.length : ℝ) :=
            add_le_add hbadSrc_le hbadDst_le
        _ = (16 * (T : ℝ) ^ 2 * ξ ^ (-(3 : ℝ) / 14) / J +
              256 * (T : ℝ) ^ 4 * ξ ^ (-(6 : ℝ) / 14) / J) * (g.edges.length : ℝ) :=
            (add_mul _ _ _).symm
        _ ≤ 256 * ξ ^ ((2 : ℝ) / 14) * (g.edges.length : ℝ) :=
            mul_le_mul_of_nonneg_right hbad_sum hm_pos.le
    have h512 : 256 * ξ ^ ((2 : ℝ) / 14) * (g.edges.length : ℝ) +
        256 * ξ ^ ((2 : ℝ) / 14) * (g.edges.length : ℝ) ≤
        (g.edges.countP goodEdge : ℝ) +
          ((g.edges.countP badSrc : ℝ) + (g.edges.countP badDst : ℝ)) := by
      calc 256 * ξ ^ ((2 : ℝ) / 14) * (g.edges.length : ℝ) +
            256 * ξ ^ ((2 : ℝ) / 14) * (g.edges.length : ℝ)
          = 512 * ξ ^ ((2 : ℝ) / 14) * (g.edges.length : ℝ) := by ring
        _ ≤ (g.edges.countP (fun e =>
              decide (e.src ∈ S.image Fin.val ∧ e.dst ∈ S.image Fin.val)) : ℝ) := hE_SS
        _ ≤ (g.edges.countP goodEdge : ℝ) +
              ((g.edges.countP badSrc : ℝ) + (g.edges.countP badDst : ℝ)) := by
            rw [← add_assoc]; exact hreal
    exact le_of_add_le_add_right (h512.trans (add_le_add le_rfl hbad_tot))
  -- Step 7: On every good edge e = (u, v), ∃ j'' ∈ Hset v matching jHeavy u!
  have hgood_match (e : Cslib.PCP.Encoded.Edge ((Fin R → Fin L) × (Fin R → Fin L)))
      (he : e ∈ g.edges) (hgood : goodEdge e = true) :
      ∃ (hu : e.src < g.vertices) (hv : e.dst < g.vertices),
        ⟨e.src, hu⟩ ∈ S ∧ ⟨e.dst, hv⟩ ∈ S ∧
        ∃ j'' ∈ Hset ⟨e.dst, hv⟩,
          e.constraint.1 (jHeavy ⟨e.src, hu⟩) = e.constraint.2 j'' :=
    goodEdge_exists_Hset_match hT hτ_pos hwf hDto1 hw S jHeavy hjHeavy_spec he hgood
  -- Step 8: Product-weight averaging over labelings yields expected satFrac ≥ 4 · ξ^(5/14) > ξ
  have hgood_sum : (g.edges.countP goodEdge : ℝ) * (ξ ^ ((3 : ℝ) / 14) / 64) ≤
      (g.edges.length : ℝ) * ξ := by
    have hopt_lb := goodEdge_countP_mul_le_opt hR hloop hwf.2.1 S Hset jHeavy
      (KH := 16 * ξ ^ (-(3 : ℝ) / 14)) (by positivity) hH_card hH_nonempty goodEdge hgood_match
    have hval : 1 / (4 * (16 * ξ ^ (-(3 : ℝ) / 14))) = ξ ^ ((3 : ℝ) / 14) / 64 := by
      have hneg : ξ ^ (-(3 : ℝ) / 14) = (ξ ^ ((3 : ℝ) / 14))⁻¹ := by
        rw [show -(3 : ℝ) / 14 = -((3 : ℝ) / 14) by ring, Real.rpow_neg hξ0.le]
      rw [hneg]
      field_simp [(Real.rpow_pos_of_pos hξ0 ((3 : ℝ) / 14)).ne']
      ring
    rw [hval] at hopt_lb
    exact hopt_lb.trans (mul_le_mul_of_nonneg_left hopt hm_pos.le)
  -- Combine: 4 · ξ^(5/14) · |E| ≤ |E| · ξ, contradicting 0 < ξ ≤ 1!
  have h4 : 4 * ξ ^ ((5 : ℝ) / 14) * (g.edges.length : ℝ) ≤ ξ * (g.edges.length : ℝ) := by
    have hpow : ξ ^ ((2 : ℝ) / 14) * ξ ^ ((3 : ℝ) / 14) = ξ ^ ((5 : ℝ) / 14) := by
      rw [← Real.rpow_add hξ0]; congr 1; norm_num
    calc 4 * ξ ^ ((5 : ℝ) / 14) * (g.edges.length : ℝ)
        = (256 * ξ ^ ((2 : ℝ) / 14) * (g.edges.length : ℝ)) * (ξ ^ ((3 : ℝ) / 14) / 64) := by
          rw [← hpow]; ring
      _ ≤ (g.edges.countP goodEdge : ℝ) * (ξ ^ ((3 : ℝ) / 14) / 64) :=
          mul_le_mul_of_nonneg_right hgood_count (by positivity)
      _ ≤ (g.edges.length : ℝ) * ξ := hgood_sum
      _ = ξ * (g.edges.length : ℝ) := mul_comm _ _
  have hcontra : 4 * ξ ^ ((5 : ℝ) / 14) ≤ ξ := le_of_mul_le_mul_right h4 hm_pos
  have hξ_le : ξ ≤ ξ ^ ((5 : ℝ) / 14) := by
    calc ξ = ξ ^ (1 : ℝ) := (Real.rpow_one ξ).symm
      _ ≤ ξ ^ ((5 : ℝ) / 14) := Real.rpow_le_rpow_of_exponent_ge hξ0 hξ1 (by norm_num)
  have hpos5 : 0 < ξ ^ ((5 : ℝ) / 14) := Real.rpow_pos_of_pos hξ0 _
  linarith only [hcontra, hξ_le, hpos5]

/-- **Repaired Lemma 2.8 (Projected Boolean Function Form)**.
Under smoothness `J ≥ 2 · T⁴ / ξ`, for every `f : Fin g.vertices → (Fin R → Bool) → ℝ`, the
orthogonal projection `w = P f̂` has at most `32 · ξ^(1/14) · g.vertices` vertices satisfying
`‖w_v‖_{ℓ_∞} > ξ^(1/14)` and `‖w_v‖_{ℓ_2} ≤ ξ^(-1/28)`. -/
theorem consistencyProj_influential_card_le {R L d T : ℕ} {J ξ : ℝ}
    {g : SmoothLabelCover R L} (hR : 0 < R) (hT : 0 < T)
    (hvalid : g.IsValid d T J) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hopt : g.opt ≤ ξ) (hJ : 2 * (T : ℝ) ^ 4 / ξ ≤ J)
    (f : Fin g.vertices → (Fin R → Bool) → ℝ) :
    (#{v : Fin g.vertices |
      ξ ^ ((1 : ℝ) / 14) < ellPNorm ⊤ (consistencyProj g (concatF1 f) v) ∧
      ellPNorm 2 (consistencyProj g (concatF1 f) v) ≤ ξ ^ (-(1 : ℝ) / 28)} : ℝ) ≤
      32 * ξ ^ ((1 : ℝ) / 14) * g.vertices :=
  consistencySubspace_influential_card_le hR hT hvalid hξ0 hξ1 hopt hJ
    (consistencyProj_mem g (concatF1 f))

/-! ### Repaired Theorem 2.9 (Projection Norm Bound `√(2/π) + ξ^c`) -/

private lemma innerHF1_linearFourier_le_ltf {R : ℕ}
    {f : (Fin R → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) (a : Fin R → ℝ) :
    innerHF1 (linearFourier f) a ≤ √(levelWeight 1 (ltf a 0)) * ellPNorm 2 a := by
  have h1 : innerHF1 (linearFourier f) a = innerHE f (linearFourierAdj a) :=
    (innerHE_linearFourierAdj f a).symm
  have h2 : innerHE f (linearFourierAdj a) ≤ innerHE (ltf a 0) (linearFourierAdj a) := by
    rw [innerHE_eq_expect, innerHE_eq_expect]
    refine Finset.expect_le_expect fun x _ => ?_
    simp only [ltf_eq, linearFourierAdj_apply, sub_zero]
    set s := ∑ i : Fin R, a i * signVal (x i)
    have hmul : sgn s * s = |s| := by
      by_cases hs : 0 ≤ s
      · rw [sgn_of_nonneg hs, one_mul, abs_of_nonneg hs]
      · rw [sgn_of_neg (not_le.mp hs), neg_one_mul, abs_of_neg (not_le.mp hs)]
    rw [hmul]
    calc f x * s ≤ |f x * s| := le_abs_self _
      _ = |f x| * |s| := abs_mul _ _
      _ ≤ 1 * |s| := mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _)
      _ = |s| := one_mul _
  have h3 : innerHE (ltf a 0) (linearFourierAdj a) = innerHF1 (linearFourier (ltf a 0)) a :=
    innerHE_linearFourierAdj (ltf a 0) a
  have h4 : innerHF1 (linearFourier (ltf a 0)) a ≤ normHF1 (linearFourier (ltf a 0)) * normHF1 a :=
    innerHF1_le_mul_norm _ _
  have hW1 : normHF1 (linearFourier (ltf a 0)) = √(levelWeight 1 (ltf a 0)) := by
    rw [levelWeight_one_eq_normHF1_sq, Real.sqrt_sq (normHF1_nonneg _)]
  have hnorm : normHF1 a = ellPNorm 2 a := normHF1_eq_ellPNorm_two a
  calc innerHF1 (linearFourier f) a
      = innerHE f (linearFourierAdj a) := h1
    _ ≤ innerHE (ltf a 0) (linearFourierAdj a) := h2
    _ = innerHF1 (linearFourier (ltf a 0)) a := h3
    _ ≤ normHF1 (linearFourier (ltf a 0)) * normHF1 a := h4
    _ = √(levelWeight 1 (ltf a 0)) * ellPNorm 2 a := by rw [hW1, hnorm]

private lemma ltf_smul_pos {R : ℕ} (a : Fin R → ℝ) {c : ℝ} (hc : 0 < c) :
    ltf (c • a) 0 = ltf a 0 := by
  funext x
  simp only [ltf_eq, Pi.smul_apply, smul_eq_mul, sub_zero]
  have hsum : ∑ i : Fin R, c * a i * signVal (x i) = c * ∑ i : Fin R, a i * signVal (x i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  by_cases h : 0 ≤ ∑ i : Fin R, a i * signVal (x i)
  · rw [sgn_of_nonneg (mul_nonneg hc.le h), sgn_of_nonneg h]
  · have hlt : ∑ i : Fin R, a i * signVal (x i) < 0 := not_le.mp h
    rw [sgn_of_neg (mul_neg_of_pos_of_neg hc hlt), sgn_of_neg hlt]

private lemma quad_le_add_sqrt {y A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hq : y ^ 2 ≤ A * y + B) : y ≤ A + √B := by
  by_contra hgt
  push Not at hgt
  have hsq : √B ^ 2 = B := Real.sq_sqrt hB
  nlinarith [Real.sqrt_nonneg B]

/-- **Repaired Theorem 2.9 (Explicit Error Bound)**.
Under smoothness `J ≥ 2 · T⁴ / ξ` (`T ≥ 1`, `0 < ξ ≤ 1`, `g.opt ≤ ξ`), for every `[-1, 1]`-valued
`f : Fin g.vertices → (Fin R → Bool) → ℝ`,
`‖P f̂‖_H ≤ √(2 / π) + 26 · ξ^(1/112)`. -/
theorem consistencyProj_norm_le_explicit {R L d T : ℕ} {J ξ : ℝ}
    {g : SmoothLabelCover R L} (hR : 0 < R) (hT : 0 < T)
    (hvalid : g.IsValid d T J) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hopt : g.opt ≤ ξ) (hJ : 2 * (T : ℝ) ^ 4 / ξ ≤ J)
    {f : Fin g.vertices → (Fin R → Bool) → ℝ} (hf : ∀ v x, |f v x| ≤ 1) :
    normConcatHF1 (consistencyProj g (concatF1 f)) ≤
      √(2 / π) + 26 * ξ ^ ((1 : ℝ) / 112) := by
  have hwf := hvalid.1
  have hn_pos : (0 : ℝ) < (g.vertices : ℝ) := by exact_mod_cast hwf.1
  have : Nonempty (Fin g.vertices) := ⟨⟨0, hwf.1⟩⟩
  set w := consistencyProj g (concatF1 f)
  have hw_le1 : normConcatHF1 w ≤ 1 := normConcatHF1_consistencyProj_concatF1_le_one g hf
  have hnorm_v (v : Fin g.vertices) : normHF1 (w v) = ellPNorm 2 (w v) :=
    normHF1_eq_ellPNorm_two (w v)
  -- Write ‖w‖_H^2 = (1 / n) * ∑ v, ⟨f̂_v, w_v⟩
  have hsq_eq : normConcatHF1 w ^ 2 =
      (∑ v : Fin g.vertices, innerHF1 (linearFourier (f v)) (w v)) / (g.vertices : ℝ) := by
    rw [normConcatHF1_sq, innerConcatHF1_consistencyProj_self, innerConcatHF1_eq_expect,
      Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by rw [concatF1_apply]
  set M : ℝ := ξ ^ (-(1 : ℝ) / 28)
  set τ : ℝ := ξ ^ ((1 : ℝ) / 14)
  set η : ℝ := ξ ^ ((1 : ℝ) / 28)
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hξ0 _
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hξ0 _
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hξ0 _
  have hM_inv : M⁻¹ = η := by
    dsimp only [M, η]
    rw [← Real.rpow_neg hξ0.le]; congr 1; ring
  -- Partition Fin g.vertices into V0 (large norm), V1 (influential), Vsmall (small norm), Vreg
  let V0 := Finset.univ.filter fun v : Fin g.vertices => M < ellPNorm 2 (w v)
  let V1 := Finset.univ.filter fun v : Fin g.vertices =>
    τ < ellPNorm ⊤ (w v) ∧ ellPNorm 2 (w v) ≤ M
  let Vsmall := Finset.univ.filter fun v : Fin g.vertices =>
    ellPNorm 2 (w v) ≤ η ∧ ellPNorm ⊤ (w v) ≤ τ ∧ ellPNorm 2 (w v) ≤ M
  let Vreg := Finset.univ.filter fun v : Fin g.vertices =>
    η < ellPNorm 2 (w v) ∧ ellPNorm ⊤ (w v) ≤ τ ∧ ellPNorm 2 (w v) ≤ M
  -- Pointwise bound on every v: innerHF1 (linearFourier (f v)) (w v) ≤ ellPNorm 2 (w v)
  have hpt_le (v : Fin g.vertices) :
      innerHF1 (linearFourier (f v)) (w v) ≤ ellPNorm 2 (w v) := by
    have h1 := innerHF1_le_mul_norm (linearFourier (f v)) (w v)
    have hW1 : normHF1 (linearFourier (f v)) ≤ 1 := by
      have hle := levelWeight_one_le_one_of_abs_le_one (hf v)
      rw [levelWeight_one_eq_normHF1_sq] at hle
      nlinarith [normHF1_nonneg (linearFourier (f v))]
    rw [← hnorm_v v]
    exact h1.trans (by nlinarith [normHF1_nonneg (w v)])
  -- Pointwise bound covering all 4 cases:
  set Creg : ℝ := √(2 / π + 400 * ξ ^ ((1 : ℝ) / 56))
  have hCreg_nn : 0 ≤ Creg := Real.sqrt_nonneg _
  have hcover (v : Fin g.vertices) :
      innerHF1 (linearFourier (f v)) (w v) ≤
        (if v ∈ V0 then η * ellPNorm 2 (w v) ^ 2 else 0) +
        (if v ∈ V1 then M else 0) +
        (if v ∈ Vsmall then η else 0) +
        (if v ∈ Vreg then Creg * ellPNorm 2 (w v) else 0) := by
    have hnn0 : 0 ≤ if v ∈ V0 then η * ellPNorm 2 (w v) ^ 2 else 0 := by split_ifs <;> positivity
    have hnn1 : 0 ≤ if v ∈ V1 then M else 0 := by split_ifs <;> positivity
    have hnn2 : 0 ≤ if v ∈ Vsmall then η else 0 := by split_ifs <;> positivity
    have hnn3 : 0 ≤ if v ∈ Vreg then Creg * ellPNorm 2 (w v) else 0 := by
      split_ifs
      · exact mul_nonneg hCreg_nn (ellPNorm_nonneg 2 _)
      · exact le_rfl
    by_cases h0 : M < ellPNorm 2 (w v)
    · have hv0 : v ∈ V0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      have hterm : ellPNorm 2 (w v) ≤ η * ellPNorm 2 (w v) ^ 2 := by
        rw [← hM_inv]
        have : M * ellPNorm 2 (w v) ≤ ellPNorm 2 (w v) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right h0.le (ellPNorm_nonneg 2 _)
        calc ellPNorm 2 (w v) = M⁻¹ * (M * ellPNorm 2 (w v)) := by field_simp [hM_pos.ne']
          _ ≤ M⁻¹ * ellPNorm 2 (w v) ^ 2 :=
            mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hM_pos.le)
      have h1 := (hpt_le v).trans hterm
      simp only [hv0, ↓reduceIte] at hnn0 ⊢
      linarith
    · push Not at h0
      by_cases h1 : τ < ellPNorm ⊤ (w v)
      · have hv1 : v ∈ V1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h0⟩
        have hle := (hpt_le v).trans h0
        simp only [hv1, ↓reduceIte] at hnn1 ⊢
        linarith
      · push Not at h1
        by_cases h2 : ellPNorm 2 (w v) ≤ η
        · have hvs : v ∈ Vsmall := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1, h0⟩
          have hle := (hpt_le v).trans h2
          simp only [hvs, ↓reduceIte] at hnn2 ⊢
          linarith
        · push Not at h2
          have hvr : v ∈ Vreg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1, h0⟩
          -- Regular case: apply Theorem 2.11 (`ltf_levelWeight_one_le`)
          have ha2_pos : 0 < ellPNorm 2 (w v) := hη_pos.trans h2
          let u := (ellPNorm 2 (w v))⁻¹ • w v
          have hu2 : ellPNorm 2 u = 1 := by
            rw [ellPNorm_two]
            have hsum : ∑ i : Fin R, (w v i) ^ 2 = ellPNorm 2 (w v) ^ 2 := by
              rw [ellPNorm_two, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            have h1' : ∑ i : Fin R, u i ^ 2 = (ellPNorm 2 (w v))⁻¹ ^ 2 * ∑ i, (w v i) ^ 2 := by
              simp only [u, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
            rw [h1', hsum, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 ha2_pos.ne'), Real.sqrt_one]
          have hu_inf : ellPNorm ⊤ u ≤ η := by
            rw [ellPNorm_top] at h1 ⊢
            rw [pi_norm_le_iff_of_nonneg hη_pos.le]
            intro i
            dsimp only [u]
            rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
              abs_of_pos ha2_pos, inv_mul_eq_div]
            have hcoord : |w v i| ≤ τ := by
              have hi : |w v i| ≤ ‖w v‖ := by
                simpa [Real.norm_eq_abs] using norm_le_pi_norm (w v) i
              exact hi.trans h1
            have hτ_div : τ / η = η := by
              dsimp only [τ, η]
              rw [← Real.rpow_sub hξ0]; congr 1; norm_num
            calc |w v i| / ellPNorm 2 (w v) ≤ τ / ellPNorm 2 (w v) :=
                  div_le_div_of_nonneg_right hcoord ha2_pos.le
              _ ≤ τ / η := div_le_div_of_nonneg_left hτ_pos.le hη_pos h2.le
              _ = η := hτ_div
          have hltf_eq : ltf (w v) 0 = ltf u 0 :=
            (ltf_smul_pos (w v) (inv_pos.mpr ha2_pos)).symm
          have hW1_le : levelWeight 1 (ltf (w v) 0) ≤ 2 / π + 400 * ξ ^ ((1 : ℝ) / 56) := by
            rw [hltf_eq]
            have hth := ltf_levelWeight_one_le u hη_pos.le hu2 hu_inf
            have hsqrt_η : √η = ξ ^ ((1 : ℝ) / 56) := by
              dsimp only [η]
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hξ0.le]
              congr 1; norm_num
            rwa [hsqrt_η] at hth
          have hreg_le : innerHF1 (linearFourier (f v)) (w v) ≤ Creg * ellPNorm 2 (w v) :=
            (innerHF1_linearFourier_le_ltf (hf v) (w v)).trans
              (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hW1_le) (ellPNorm_nonneg 2 _))
          simp only [hvr, ↓reduceIte] at hnn3 ⊢
          linarith
  -- Sum hcover over v : Fin g.vertices and divide by n
  have hsum_V0 : (∑ v : Fin g.vertices, if v ∈ V0 then η * ellPNorm 2 (w v) ^ 2 else 0) /
      (g.vertices : ℝ) ≤ η := by
    have h1 : ∑ v : Fin g.vertices, (if v ∈ V0 then η * ellPNorm 2 (w v) ^ 2 else 0) ≤
        η * ∑ v : Fin g.vertices, ellPNorm 2 (w v) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      split_ifs
      · exact le_rfl
      · positivity
    have hsq_sum : (∑ v : Fin g.vertices, ellPNorm 2 (w v) ^ 2) / (g.vertices : ℝ) =
        normConcatHF1 w ^ 2 := by
      rw [normConcatHF1_sq, innerConcatHF1_eq_expect, Fintype.expect_eq_sum_div_card,
        Fintype.card_fin]
      congr 1; refine Finset.sum_congr rfl fun v _ => ?_
      rw [← hnorm_v v, normHF1_sq]
    calc (∑ v : Fin g.vertices, if v ∈ V0 then η * ellPNorm 2 (w v) ^ 2 else 0) / (g.vertices : ℝ)
        ≤ (η * ∑ v : Fin g.vertices, ellPNorm 2 (w v) ^ 2) / (g.vertices : ℝ) :=
          div_le_div_of_nonneg_right h1 hn_pos.le
      _ = η * normConcatHF1 w ^ 2 := by rw [mul_div_assoc, hsq_sum]
      _ ≤ η * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hη_pos.le
          nlinarith [normConcatHF1_nonneg w, hw_le1]
      _ = η := mul_one _
  have hsum_V1 : (∑ v : Fin g.vertices, if v ∈ V1 then M else 0) / (g.vertices : ℝ) ≤ 32 * η := by
    have hlem := consistencyProj_influential_card_le hR hT hvalid hξ0 hξ1 hopt hJ f
    have hcard_eq : (∑ v : Fin g.vertices, if v ∈ V1 then M else 0) = (V1.card : ℝ) * M := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [hcard_eq]
    have hτM : τ * M = η := by
      dsimp only [τ, M, η]
      rw [← Real.rpow_add hξ0]; congr 1; norm_num
    calc (V1.card : ℝ) * M / (g.vertices : ℝ)
        ≤ (32 * τ * (g.vertices : ℝ)) * M / (g.vertices : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          exact mul_le_mul_of_nonneg_right hlem hM_pos.le
      _ = 32 * (τ * M) := by field_simp [hn_pos.ne']
      _ = 32 * η := by rw [hτM]
  have hsum_Vs : (∑ v : Fin g.vertices, if v ∈ Vsmall then η else 0) / (g.vertices : ℝ) ≤ η := by
    have h1 : ∑ v : Fin g.vertices, (if v ∈ Vsmall then η else 0) ≤
        ∑ _v : Fin g.vertices, η := Finset.sum_le_sum fun _ _ => by split_ifs <;> linarith
    calc (∑ v : Fin g.vertices, if v ∈ Vsmall then η else 0) / (g.vertices : ℝ)
        ≤ (∑ _v : Fin g.vertices, η) / (g.vertices : ℝ) :=
          div_le_div_of_nonneg_right h1 hn_pos.le
      _ = η := by simp [mul_div_cancel_left₀ _ hn_pos.ne']
  have hsum_Vr : (∑ v : Fin g.vertices, if v ∈ Vreg then Creg * ellPNorm 2 (w v) else 0) /
      (g.vertices : ℝ) ≤ Creg * normConcatHF1 w := by
    have h1 : ∑ v : Fin g.vertices, (if v ∈ Vreg then Creg * ellPNorm 2 (w v) else 0) ≤
        Creg * ∑ v : Fin g.vertices, ellPNorm 2 (w v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      split_ifs
      · exact le_rfl
      · exact mul_nonneg hCreg_nn (ellPNorm_nonneg 2 _)
    have hcs : (∑ v : Fin g.vertices, ellPNorm 2 (w v)) / (g.vertices : ℝ) ≤ normConcatHF1 w := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin g.vertices))
        (fun _ => (1 : ℝ)) (fun v => ellPNorm 2 (w v))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hsq
      have hsum2 : ∑ v : Fin g.vertices, ellPNorm 2 (w v) ^ 2 =
          (g.vertices : ℝ) * normConcatHF1 w ^ 2 := by
        rw [normConcatHF1_sq, innerConcatHF1_eq_expect, Fintype.expect_eq_sum_div_card,
          Fintype.card_fin, mul_div_cancel₀ _ hn_pos.ne']
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← hnorm_v v, normHF1_sq]
      rw [hsum2] at hsq
      have hle : (∑ v : Fin g.vertices, ellPNorm 2 (w v)) ^ 2 ≤
          ((g.vertices : ℝ) * normConcatHF1 w) ^ 2 := by linarith
      have hroot : ∑ v : Fin g.vertices, ellPNorm 2 (w v) ≤
          (g.vertices : ℝ) * normConcatHF1 w := by
        nlinarith [Finset.sum_nonneg (s := Finset.univ)
          (f := fun v : Fin g.vertices => ellPNorm 2 (w v)) (fun v _ => ellPNorm_nonneg 2 _),
          mul_nonneg hn_pos.le (normConcatHF1_nonneg w)]
      rwa [div_le_iff₀ hn_pos, mul_comm]
    calc (∑ v : Fin g.vertices, if v ∈ Vreg then Creg * ellPNorm 2 (w v) else 0) / (g.vertices : ℝ)
        ≤ (Creg * ∑ v : Fin g.vertices, ellPNorm 2 (w v)) / (g.vertices : ℝ) :=
          div_le_div_of_nonneg_right h1 hn_pos.le
      _ = Creg * ((∑ v : Fin g.vertices, ellPNorm 2 (w v)) / (g.vertices : ℝ)) :=
          mul_div_assoc _ _ _
      _ ≤ Creg * normConcatHF1 w := mul_le_mul_of_nonneg_left hcs hCreg_nn
  -- Combine into quadratic inequality: ‖w‖_H^2 ≤ Creg · ‖w‖_H + 34 · η
  have hquad : normConcatHF1 w ^ 2 ≤ Creg * normConcatHF1 w + 34 * η := by
    rw [hsq_eq]
    have hsum_all : ∑ v : Fin g.vertices, innerHF1 (linearFourier (f v)) (w v) ≤
        (∑ v : Fin g.vertices, if v ∈ V0 then η * ellPNorm 2 (w v) ^ 2 else 0) +
        (∑ v : Fin g.vertices, if v ∈ V1 then M else 0) +
        (∑ v : Fin g.vertices, if v ∈ Vsmall then η else 0) +
        (∑ v : Fin g.vertices, if v ∈ Vreg then Creg * ellPNorm 2 (w v) else 0) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => hcover v
    have hdiv := div_le_div_of_nonneg_right hsum_all hn_pos.le
    simp only [add_div] at hdiv
    linarith
  have hsol : normConcatHF1 w ≤ Creg + √(34 * η) :=
    quad_le_add_sqrt hCreg_nn (by positivity) hquad
  -- Simplify Creg + √(34 · η) ≤ √(2 / π) + 26 · ξ^(1/112)
  have hCreg_le : Creg ≤ √(2 / π) + 20 * ξ ^ ((1 : ℝ) / 112) := by
    dsimp only [Creg]
    have h1 : √(2 / π + 400 * ξ ^ ((1 : ℝ) / 56)) ≤
        √(2 / π) + √(400 * ξ ^ ((1 : ℝ) / 56)) := by
      have ha : 0 ≤ 2 / π := by positivity
      have hb : 0 ≤ 400 * ξ ^ ((1 : ℝ) / 56) := by positivity
      rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg (2 / π),
        Real.sqrt_nonneg (400 * ξ ^ ((1 : ℝ) / 56))]
    have h2 : √(400 * ξ ^ ((1 : ℝ) / 56)) = 20 * ξ ^ ((1 : ℝ) / 112) := by
      have hsq400 : √(400 : ℝ) = 20 := by
        rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 400), hsq400,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hξ0.le]
      congr 2; norm_num
    linarith
  have h34_le : √(34 * η) ≤ 6 * ξ ^ ((1 : ℝ) / 112) := by
    have h1 : √(34 * η) ≤ √(36 * η) := Real.sqrt_le_sqrt (by linarith)
    have h2 : √(36 * η) = 6 * ξ ^ ((1 : ℝ) / 56) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 36),
        show √(36 : ℝ) = 6 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_eq_rpow]
      dsimp only [η]
      rw [← Real.rpow_mul hξ0.le]
      congr 2; norm_num
    have h3 : ξ ^ ((1 : ℝ) / 56) ≤ ξ ^ ((1 : ℝ) / 112) :=
      Real.rpow_le_rpow_of_exponent_ge hξ0 hξ1 (by norm_num)
    linarith
  linarith

/-- **Repaired Theorem 2.9 (`√(2/π) + ξ^c` Form)**.
Under smoothness `J ≥ 2 · T⁴ / ξ` (`T ≥ 1`, `0 < ξ ≤ 1`, `g.opt ≤ ξ`), for every `[-1, 1]`-valued
`f : Fin g.vertices → (Fin R → Bool) → ℝ`,
`‖P f̂‖_H ≤ √(2 / π) + ξ^(1 / 10000)`. -/
theorem consistencyProj_norm_le {R L d T : ℕ} {J ξ : ℝ}
    {g : SmoothLabelCover R L} (hR : 0 < R) (hT : 0 < T)
    (hvalid : g.IsValid d T J) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hopt : g.opt ≤ ξ) (hJ : 2 * (T : ℝ) ^ 4 / ξ ≤ J)
    {f : Fin g.vertices → (Fin R → Bool) → ℝ} (hf : ∀ v x, |f v x| ≤ 1) :
    normConcatHF1 (consistencyProj g (concatF1 f)) ≤
      √(2 / π) + ξ ^ ((1 : ℝ) / 10000) := by
  by_cases hsmall : ξ ≤ ((26 : ℝ) ^ (224 : ℕ))⁻¹
  · have hexp := consistencyProj_norm_le_explicit hR hT hvalid hξ0 hξ1 hopt hJ hf
    have h26 : 26 * ξ ^ ((1 : ℝ) / 224) ≤ 1 := by
      have hpow : ξ ^ ((1 : ℝ) / 224) ≤ (((26 : ℝ) ^ (224 : ℕ))⁻¹) ^ ((1 : ℝ) / 224) :=
        Real.rpow_le_rpow hξ0.le hsmall (by positivity)
      have hcalc : (((26 : ℝ) ^ (224 : ℕ))⁻¹) ^ ((1 : ℝ) / 224) = (26 : ℝ)⁻¹ := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hcalc] at hpow
      have := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 26)
      linarith [mul_inv_cancel₀ (by norm_num : (26 : ℝ) ≠ 0)]
    have hsplit : ξ ^ ((1 : ℝ) / 112) = ξ ^ ((1 : ℝ) / 224) * ξ ^ ((1 : ℝ) / 224) := by
      rw [← Real.rpow_add hξ0]; congr 1; norm_num
    have hmono : ξ ^ ((1 : ℝ) / 224) ≤ ξ ^ ((1 : ℝ) / 10000) :=
      Real.rpow_le_rpow_of_exponent_ge hξ0 hξ1 (by norm_num)
    have h26_le : 26 * ξ ^ ((1 : ℝ) / 112) ≤ ξ ^ ((1 : ℝ) / 10000) := by
      calc 26 * ξ ^ ((1 : ℝ) / 112)
          = (26 * ξ ^ ((1 : ℝ) / 224)) * ξ ^ ((1 : ℝ) / 224) := by rw [hsplit]; ring
        _ ≤ 1 * ξ ^ ((1 : ℝ) / 224) :=
            mul_le_mul_of_nonneg_right h26 (Real.rpow_nonneg hξ0.le _)
        _ = ξ ^ ((1 : ℝ) / 224) := one_mul _
        _ ≤ ξ ^ ((1 : ℝ) / 10000) := hmono
    linarith
  · push Not at hsmall
    -- For ξ > 26^(-224), ξ^(1/10000) > 1/2 and √(2/π) > 1/2, so √(2/π) + ξ^(1/10000) > 1 ≥ ‖P f̂‖_H
    have hle1 := normConcatHF1_consistencyProj_concatF1_le_one g hf
    have hsqrt_gt : (1 : ℝ) / 2 ≤ √(2 / π) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have hpi : π < 4 := Real.pi_lt_four
      rw [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num, div_le_div_iff₀ (by norm_num) Real.pi_pos]
      linarith
    have hhalf_le : (1 : ℝ) / 2 ≤ ξ ^ ((1 : ℝ) / 10000) := by
      have hpow : (((26 : ℝ) ^ (224 : ℕ))⁻¹) ^ ((1 : ℝ) / 10000) ≤ ξ ^ ((1 : ℝ) / 10000) :=
        Real.rpow_le_rpow (by positivity) hsmall.le (by positivity)
      refine le_trans ?_ hpow
      have h26_lt : (26 : ℝ) ^ (224 : ℕ) ≤ (2 : ℝ) ^ (10000 : ℕ) := by
        have h1 : (26 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
        have h2 : (26 : ℝ) ^ (224 : ℕ) ≤ ((2 : ℝ) ^ (5 : ℕ)) ^ (224 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) h1 224
        rw [← pow_mul] at h2
        have h3 : (2 : ℝ) ^ (5 * 224) ≤ (2 : ℝ) ^ (10000 : ℕ) :=
          pow_le_pow_right₀ (by norm_num) (by norm_num)
        exact h2.trans h3
      have hinv : ((2 : ℝ) ^ (10000 : ℕ))⁻¹ ≤ ((26 : ℝ) ^ (224 : ℕ))⁻¹ :=
        inv_anti₀ (by positivity) h26_lt
      have hrp := Real.rpow_le_rpow (by positivity) hinv (by positivity : (0 : ℝ) ≤ 1 / 10000)
      have hcalc : (((2 : ℝ) ^ (10000 : ℕ))⁻¹) ^ ((1 : ℝ) / 10000) = 1 / 2 := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rwa [hcalc] at hrp
    linarith

end Papers.lipics_itcs_2022_22
