module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Alexandrov, "How to decide whether
   two convex octahedra are affinely equivalent using their natural developments only",
   arXiv:2203.05305, https://arxiv.org/abs/2203.05305. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.RegularSemimetric
public import Papers.arxiv_2203_05305.CayleyMenger

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Menger's Isometric Embedding Theorem

This module formalizes Menger's 1928 isometric embedding theorem (Theorem 1,
`alex_hs80.tex:129-159`) from Section 2 of Victor Alexandrov's paper *How to decide whether two
convex octahedra are affinely equivalent using their natural developments only*
(`arXiv:2203.05305v1`).

## Main declarations

* `EmbedsIsometricallyIn`, `embedsIsometricallyIn_def`, `embedsIsometricallyIn_iff`: predicate
  asserting that a semimetric space `(M, ρ)` admits a distance-preserving map into `ℝⁿ`.
* `menger_embedding_theorem`: Menger's characterization of semimetric spaces `(M, ρ)` (with
  `Metric.IsSemimetric ρ`) embedding isometrically into `ℝⁿ` (`1 ≤ n`) and not into `ℝ^(n - 1)`
  via alternating-sign Cayley--Menger determinants `(-1)^(k + 1) cm(x₀, ..., xₖ) > 0`
  (`1 ≤ k ≤ n`) and vanishing `(n + 2)`- and `(n + 3)`-point extensions.
* `menger_embedding_theorem_zero_counterexample`: counterexample on `(Unit, 0)` at `n = 0`
  showing why `hn : 1 ≤ n` is required under Lean's `ℕ`-subtraction `0 - 1 = 0`.

## Source correspondence

* `alex_hs80.tex:129-131`: `EmbedsIsometricallyIn`.
* `alex_hs80.tex:136-156`: `menger_embedding_theorem`.

## Formalization Notes

* `menger_embedding_theorem` includes the explicit hypothesis `hn : 1 ≤ n` matching the implicit
  domain of Theorem 1 (`alex_hs80.tex:136-156`) via `ℝ^(n-1)` and `k = 1, ..., n` (and guarding
  Lean's `ℕ`-subtraction totalization `0 - 1 = 0`, under which the unguarded biconditional fails
  at `n = 0` on a one-point space, as verified by `menger_embedding_theorem_zero_counterexample`).
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2203_05305

/-- A semimetric space `(M, ρ)` embeds isometrically into Euclidean `n`-space if there exists a map
`f : M → EuclideanSpace ℝ (Fin n)` preserving all pairwise distances. -/
def EmbedsIsometricallyIn {M : Type*} (ρ : M → M → ℝ) (n : ℕ) : Prop :=
  ∃ f : M → EuclideanSpace ℝ (Fin n), ∀ x y : M, dist (f x) (f y) = ρ x y

/-- Equational unfolding of `EmbedsIsometricallyIn`. -/
theorem embedsIsometricallyIn_def {M : Type*} (ρ : M → M → ℝ) (n : ℕ) :
    EmbedsIsometricallyIn ρ n =
      (∃ f : M → EuclideanSpace ℝ (Fin n), ∀ x y : M, dist (f x) (f y) = ρ x y) := by rfl

/-- Logical characterization of `EmbedsIsometricallyIn`. -/
@[simp]
theorem embedsIsometricallyIn_iff {M : Type*} {ρ : M → M → ℝ} {n : ℕ} :
    EmbedsIsometricallyIn ρ n ↔
      ∃ f : M → EuclideanSpace ℝ (Fin n), ∀ x y : M, dist (f x) (f y) = ρ x y := by rfl

private lemma affineIndependent_iff_linearIndependent_succ {V P : Type*} [AddCommGroup V]
    [Module ℝ V] [AddTorsor V P] {n : ℕ} (pts : Fin (n + 1) → P) :
    AffineIndependent ℝ pts ↔ LinearIndependent ℝ (fun i : Fin n ↦ pts i.succ -ᵥ pts 0) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ pts 0]
  let e : Fin n ≃ {i : Fin (n + 1) // i ≠ 0} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun i ↦ i.1.pred i.2
      left_inv := fun i ↦ Fin.pred_succ i
      right_inv := fun i ↦ Subtype.ext (Fin.succ_pred i.1 i.2) }
  refine ⟨fun h ↦ h.comp e e.injective, fun h ↦ ?_⟩
  have hcomp := h.comp e.symm e.symm.injective
  have hfun : ((fun i : Fin n ↦ pts i.succ -ᵥ pts 0) ∘ e.symm) =
      fun x : {i : Fin (n + 1) // i ≠ 0} ↦ pts x.1 -ᵥ pts 0 := by
    ext x; simp [e]
  rwa [hfun] at hcomp

private lemma menger_forward {M : Type*} {ρ : M → M → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (h_emb : EmbedsIsometricallyIn ρ n) (h_no : ¬ EmbedsIsometricallyIn ρ (n - 1)) :
    ∃ x : Fin (n + 1) → M,
      (∀ k : Fin n,
        0 < (-1 : ℝ) ^ (k.val + 2) *
          cayleyMengerDet ρ (fun i : Fin (k.val + 2) ↦ x ⟨i.val, by omega⟩)) ∧
      (∀ u v : M,
        cayleyMengerDet ρ (Fin.snoc x u) = 0 ∧
        cayleyMengerDet ρ (Fin.snoc x v) = 0 ∧
        cayleyMengerDet ρ (Fin.snoc (Fin.snoc x u) v) = 0) := by
  rw [embedsIsometricallyIn_iff] at h_emb h_no
  obtain ⟨f, hf⟩ := h_emb
  have hM_nonempty : Nonempty M := by
    by_contra hM
    rw [not_nonempty_iff] at hM
    exact h_no ⟨isEmptyElim, fun x ↦ isEmptyElim x⟩
  obtain ⟨m₀⟩ := hM_nonempty
  let S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) := affineSpan ℝ (Set.range f)
  have hS_nonempty : (S : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
    ⟨f m₀, mem_affineSpan ℝ (Set.mem_range_self m₀)⟩
  have hfinrank_eq : Module.finrank ℝ S.direction = n := by
    have hle : Module.finrank ℝ S.direction ≤ n := by simpa using Submodule.finrank_le S.direction
    by_contra hne
    have hlt : Module.finrank ℝ S.direction ≤ n - 1 := by omega
    let b := stdOrthonormalBasis ℝ S.direction
    let g : M → EuclideanSpace ℝ (Fin (n - 1)) := fun m ↦
      WithLp.toLp 2 fun r : Fin (n - 1) ↦
        if hr : r.val < Module.finrank ℝ S.direction then
          b.repr ⟨f m -ᵥ f m₀,
            AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ (Set.mem_range_self m))
              (mem_affineSpan ℝ (Set.mem_range_self m₀))⟩ ⟨r.val, hr⟩
        else 0
    refine h_no ⟨g, fun m₁ m₂ ↦ ?_⟩
    rw [← hf m₁ m₂, dist_eq_norm, dist_eq_norm]
    let w₁ : S.direction := ⟨f m₁ -ᵥ f m₀,
      AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ (Set.mem_range_self m₁))
        (mem_affineSpan ℝ (Set.mem_range_self m₀))⟩
    let w₂ : S.direction := ⟨f m₂ -ᵥ f m₀,
      AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ (Set.mem_range_self m₂))
        (mem_affineSpan ℝ (Set.mem_range_self m₀))⟩
    have hnorm_w : ‖w₁ - w₂‖ = ‖f m₁ - f m₂‖ := by simp [w₁, w₂, vsub_eq_sub]
    rw [← hnorm_w, ← b.repr.norm_map (w₁ - w₂), map_sub]
    have hsq : ‖g m₁ - g m₂‖ ^ 2 = ‖b.repr w₁ - b.repr w₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      let emb : Fin (Module.finrank ℝ S.direction) ↪ Fin (n - 1) := Fin.castLEEmb (by omega)
      have hsub : ∀ r : Fin (Module.finrank ℝ S.direction),
          ((g m₁) (emb r) - (g m₂) (emb r)) ^ 2 =
            ((b.repr w₁) r - (b.repr w₂) r) ^ 2 := fun r ↦ by
        dsimp only [g, emb, w₁, w₂, Fin.castLEEmb_apply, Fin.castLE_mk]
        simp [r.2]
      symm
      calc
        ∑ r : Fin (Module.finrank ℝ S.direction), ((b.repr w₁) r - (b.repr w₂) r) ^ 2
          = ∑ r : Fin (Module.finrank ℝ S.direction),
              ((g m₁) (emb r) - (g m₂) (emb r)) ^ 2 :=
            Finset.sum_congr rfl fun r _ ↦ (hsub r).symm
        _ = ∑ r ∈ Finset.univ.map emb, ((g m₁) r - (g m₂) r) ^ 2 :=
            (Finset.sum_map Finset.univ emb (fun r ↦ ((g m₁) r - (g m₂) r) ^ 2)).symm
        _ = ∑ r : Fin (n - 1), ((g m₁) r - (g m₂) r) ^ 2 := by
            refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
            have hnot : ¬(r.val < Module.finrank ℝ S.direction) := by
              intro hlt'
              apply hr
              rw [Finset.mem_map]
              exact ⟨⟨r.val, hlt'⟩, Finset.mem_univ _, rfl⟩
            simp [g, hnot]
    nlinarith [norm_nonneg (g m₁ - g m₂), norm_nonneg (b.repr w₁ - b.repr w₂)]
  obtain ⟨t, ht_sub, _, ht_ind, ht_ncard⟩ :=
    exists_affineIndependent_of_finiteDimensional ℝ (EuclideanSpace ℝ (Fin n)) (Set.range f)
  have hS_ne_bot : S ≠ ⊥ := fun hbot ↦ by
    obtain ⟨y, hy⟩ := hS_nonempty
    rw [hbot] at hy
    exact hy
  have ht_card : t.ncard = n + 1 := by
    rw [ht_ncard]
    change (S.finDim).succ = n + 1
    rw [AffineSubspace.finDim_eq_finrank hS_ne_bot, hfinrank_eq, ← WithBot.coe_natCast,
      WithBot.succ_coe, Order.succ_eq_add_one]
    norm_cast
  have ht_fin : t.Finite := Set.finite_of_ncard_pos (by omega)
  have ht_fcard : ht_fin.toFinset.card = n + 1 := by
    rw [← Set.ncard_eq_toFinset_card t ht_fin]
    exact ht_card
  let e : Fin (n + 1) ≃ ht_fin.toFinset :=
    (Fintype.equivFinOfCardEq (by simpa using ht_fcard)).symm
  have hex : ∀ i : Fin (n + 1), ∃ m : M, f m = (e i).1 := fun i ↦
    ht_sub (ht_fin.mem_toFinset.mp (e i).2)
  choose x hx using hex
  have hfx_ind : AffineIndependent ℝ (f ∘ x) := by
    let embT : Fin (n + 1) ↪ t :=
      ⟨fun i ↦ ⟨(e i).1, ht_fin.mem_toFinset.mp (e i).2⟩, fun i j h ↦
        e.injective (Subtype.ext (congrArg (Subtype.val : t → EuclideanSpace ℝ (Fin n)) h))⟩
    have hcomp := ht_ind.comp_embedding embT
    have hfun : ((↑) : t → EuclideanSpace ℝ (Fin n)) ∘ embT = f ∘ x :=
      funext fun i ↦ (hx i).symm
    rwa [hfun] at hcomp
  refine ⟨x, fun k ↦ ?_, fun u v ↦ ⟨?_, ?_, ?_⟩⟩
  · let sub : Fin (k.val + 2) → Fin (n + 1) := fun i ↦ ⟨i.val, by omega⟩
    let subEmb : Fin (k.val + 2) ↪ Fin (n + 1) :=
      ⟨sub, fun i j h ↦ Fin.ext (by simpa [sub] using congrArg Fin.val h)⟩
    have hsub_ind : AffineIndependent ℝ ((f ∘ x) ∘ sub) := hfx_ind.comp_embedding subEmb
    have hli : LinearIndependent ℝ
        (fun i : Fin (k.val + 1) ↦ ((f ∘ x) ∘ sub) i.succ -ᵥ ((f ∘ x) ∘ sub) 0) :=
      (affineIndependent_iff_linearIndependent_succ ((f ∘ x) ∘ sub)).mp hsub_ind
    have hpos : 0 < (gramMatrix ((f ∘ x) ∘ sub)).det := by
      rw [gramMatrix_def]
      exact (Matrix.posDef_gram_of_linearIndependent (by simpa [vsub_eq_sub] using hli)).det_pos
    rw [cayleyMengerDet_comp_of_isometry hf, cayleyMengerDet_eq_gramDet]
    have hsign : (-1 : ℝ) ^ (k.val + 2) * (-1 : ℝ) ^ (k.val + 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (k.val + 1) := pow_pos zero_lt_two _
    calc
      0 < (2 : ℝ) ^ (k.val + 1) * (gramMatrix ((f ∘ x) ∘ sub)).det := mul_pos h2 hpos
      _ = (-1 : ℝ) ^ (k.val + 2) *
            ((-1 : ℝ) ^ (k.val + 2) * (2 : ℝ) ^ (k.val + 1) *
              (gramMatrix ((f ∘ x) ∘ sub)).det) := by
          rw [← mul_assoc, ← mul_assoc, hsign, one_mul]
  · rw [cayleyMengerDet_comp_of_isometry hf, cayleyMengerDet_eq_gramDet]
    have hnot_li : ¬ LinearIndependent ℝ
        (fun i : Fin (n + 1) ↦ (f ∘ Fin.snoc x u) i.succ - (f ∘ Fin.snoc x u) 0) := by
      intro hli; have hcard := hli.fintype_card_le_finrank; simp at hcard
    have hdet0 : (gramMatrix (f ∘ Fin.snoc x u)).det = 0 := by
      by_contra hne
      rw [gramMatrix_def] at hne
      exact hnot_li (Matrix.linearIndependent_of_det_gram_ne_zero hne)
    simp [hdet0]
  · rw [cayleyMengerDet_comp_of_isometry hf, cayleyMengerDet_eq_gramDet]
    have hnot_li : ¬ LinearIndependent ℝ
        (fun i : Fin (n + 1) ↦ (f ∘ Fin.snoc x v) i.succ - (f ∘ Fin.snoc x v) 0) := by
      intro hli; have hcard := hli.fintype_card_le_finrank; simp at hcard
    have hdet0 : (gramMatrix (f ∘ Fin.snoc x v)).det = 0 := by
      by_contra hne
      rw [gramMatrix_def] at hne
      exact hnot_li (Matrix.linearIndependent_of_det_gram_ne_zero hne)
    simp [hdet0]
  · rw [cayleyMengerDet_comp_of_isometry hf, cayleyMengerDet_eq_gramDet]
    have hnot_li : ¬ LinearIndependent ℝ
        (fun i : Fin (n + 2) ↦
          (f ∘ Fin.snoc (Fin.snoc x u) v) i.succ - (f ∘ Fin.snoc (Fin.snoc x u) v) 0) := by
      intro hli; have hcard := hli.fintype_card_le_finrank; simp at hcard
    have hdet0 : (gramMatrix (f ∘ Fin.snoc (Fin.snoc x u) v)).det = 0 := by
      by_contra hne
      rw [gramMatrix_def] at hne
      exact hnot_li (Matrix.linearIndependent_of_det_gram_ne_zero hne)
    simp [hdet0]

private noncomputable def triangularCoord {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) (m : ℕ) : ℝ :=
  if hm : m < n then
    (b ⟨m, hm⟩ - ∑ l ∈ (Finset.range m).attach,
      triangularCoord p b l.1 * (if hl : l.1 < n then p ⟨m, hm⟩ ⟨l.1, hl⟩ else 0)) /
      p ⟨m, hm⟩ ⟨m, hm⟩
  else 0
termination_by m
decreasing_by
  exact Finset.mem_range.mp l.2

private noncomputable def solveTriangular {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun r : Fin n ↦ triangularCoord p b r.val)

private lemma inner_solveTriangular {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin n))
    (hp_tri : ∀ j r : Fin n, j < r → p j r = 0) (hp_diag : ∀ j : Fin n, p j j ≠ 0)
    (b : Fin n → ℝ) (j : Fin n) :
    ⟪solveTriangular p b, p j⟫ = b j := by
  rw [PiLp.inner_apply]
  have hterm : ∀ r : Fin n, ⟪solveTriangular p b r, p j r⟫ =
      triangularCoord p b r.val * p j r := fun r ↦ by
    simp only [solveTriangular, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial, mul_comm]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hdiag : triangularCoord p b j.val * p j j =
      b j - ∑ l ∈ (Finset.range j.val).attach,
        triangularCoord p b l.1 * p j ⟨l.1, lt_trans (Finset.mem_range.mp l.2) j.2⟩ := by
    rw [triangularCoord]
    simp only [j.2, ↓reduceDIte, div_mul_cancel₀ _ (hp_diag j)]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl : l.1 < n := lt_trans (Finset.mem_range.mp l.2) j.2
    simp only [hl, ↓reduceDIte]
  have herase : ∑ r ∈ Finset.univ.erase j, triangularCoord p b r.val * p j r =
      ∑ l ∈ (Finset.range j.val).attach,
        triangularCoord p b l.1 * p j ⟨l.1, lt_trans (Finset.mem_range.mp l.2) j.2⟩ := by
    let f : {l : ℕ // l ∈ Finset.range j.val} → Fin n :=
      fun l ↦ ⟨l.1, lt_trans (Finset.mem_range.mp l.2) j.2⟩
    have hf_inj : Function.Injective f := fun a b h ↦ Subtype.ext (congrArg Fin.val h)
    have hmap : ∑ r ∈ (Finset.range j.val).attach.map ⟨f, hf_inj⟩,
        triangularCoord p b r.val * p j r =
        ∑ l ∈ (Finset.range j.val).attach,
          triangularCoord p b l.1 * p j ⟨l.1, lt_trans (Finset.mem_range.mp l.2) j.2⟩ := by
      rw [Finset.sum_map]; rfl
    rw [← hmap]
    symm
    refine Finset.sum_subset ?_ fun r hr hnot ↦ ?_
    · intro r hr
      rw [Finset.mem_map] at hr
      obtain ⟨l, _, rfl⟩ := hr
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hlt := Finset.mem_range.mp l.2
      have hval : l.1 = j.val := by simpa [f] using congrArg Fin.val heq
      omega
    · have hne : r ≠ j := Finset.ne_of_mem_erase hr
      have hgt : j < r := by
        by_contra hle; rw [not_lt] at hle
        have hlt : r.val < j.val := lt_of_le_of_ne hle (fun h ↦ hne (Fin.ext h))
        apply hnot; rw [Finset.mem_map]
        exact ⟨⟨r.val, Finset.mem_range.mpr hlt⟩, Finset.mem_attach _ _, Fin.ext rfl⟩
      simp [hp_tri j r hgt]
  rw [hdiag, herase, sub_add_cancel]

private lemma solveTriangular_eq_zero_of_row_zero {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin n))
    (b : Fin n → ℝ) (r : Fin n) (hbr : b r = 0)
    (hpr : ∀ l : Fin n, l < r → p r l = 0) :
    solveTriangular p b r = 0 := by
  simp only [solveTriangular, WithLp.ofLp_toLp]
  rw [triangularCoord]
  simp only [r.2, ↓reduceDIte, hbr, zero_sub]
  have hsum : ∑ l ∈ (Finset.range r.val).attach,
      triangularCoord p b l.1 * (if hl : l.1 < n then p r ⟨l.1, hl⟩ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro l _
    have hlr : l.1 < r.val := Finset.mem_range.mp l.2
    have hln : l.1 < n := lt_trans hlr r.2
    simp only [hln, ↓reduceDIte, hpr ⟨l.1, hln⟩ hlr, mul_zero]
  rw [hsum, neg_zero, zero_div]

private lemma linearIndependent_of_triangular {n m : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin n))
    (htri : ∀ j : Fin m, ∀ r : Fin n, j.val + 1 ≤ r.val → p j r = 0)
    (hdiag : ∀ j : Fin m, ∃ hj : j.val < n, p j ⟨j.val, hj⟩ ≠ 0) :
    LinearIndependent ℝ p := by
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  induction hk : m - l.val using Nat.strong_induction_on generalizing l with
  | ind k ih =>
    obtain ⟨hl_lt, hdiag_l⟩ := hdiag l
    have hev := congrFun (congrArg WithLp.ofLp hc) ⟨l.val, hl_lt⟩
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply] at hev
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)] at hev
    have hrest : ∑ i ∈ Finset.univ.erase l, c i * p i ⟨l.val, hl_lt⟩ = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      by_cases hil : i.val < l.val
      · rw [htri i ⟨l.val, hl_lt⟩ (Nat.succ_le_of_lt hil), mul_zero]
      · have hne : i ≠ l := Finset.ne_of_mem_erase hi
        have hlt : l.val < i.val := lt_of_le_of_ne (not_lt.mp hil) (fun h ↦ hne (Fin.ext h.symm))
        rw [ih (m - i.val) (by omega) i rfl, zero_mul]
    rw [hrest, add_zero] at hev
    exact (mul_eq_zero.mp hev).resolve_right hdiag_l

private lemma det_fromBlocks_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m r : ℕ} (pVecs : Fin m → E) [Invertible (Matrix.gram ℝ pVecs)]
    (y : Fin r → E) (hy : ∀ a : Fin r, y a ∈ Submodule.span ℝ (Set.range pVecs))
    (D₁ : Matrix (Fin r) (Fin r) ℝ) :
    let B : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun i a ↦ ⟪pVecs i, y a⟫
    (Matrix.fromBlocks (Matrix.gram ℝ pVecs) B Bᵀ D₁).det =
      (Matrix.gram ℝ pVecs).det * (D₁ - Matrix.gram ℝ y).det := by
  intro B
  rw [Matrix.det_fromBlocks₁₁, transpose_mul_invOf_gram_mul pVecs y hy]

private lemma reducedMatrix_append_det {M : Type*} {ρ : M → M → ℝ}
    (hρ : Metric.IsSemimetric ρ) {n m r : ℕ}
    (x : Fin (m + 1) → M) (p : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (hp0 : p 0 = 0) (hdist : ∀ i j : Fin (m + 1), dist (p i) (p j) = ρ (x i) (x j))
    (u : Fin r → M) (y : Fin r → EuclideanSpace ℝ (Fin n))
    (hy_inner : ∀ (a : Fin r) (j : Fin m),
      ⟪y a, p j.succ⟫ = (ρ (u a) (x 0) ^ 2 + ρ (x j.succ) (x 0) ^ 2 - ρ (u a) (x j.succ) ^ 2) / 2)
    (hy_span : ∀ a : Fin r, y a ∈ Submodule.span ℝ (Set.range fun j : Fin m ↦ p j.succ))
    (hG : IsUnit (Matrix.gram ℝ (fun j : Fin m ↦ p j.succ)).det) :
    let pVecs : Fin m → EuclideanSpace ℝ (Fin n) := fun j ↦ p j.succ
    let G := Matrix.gram ℝ pVecs
    let z : Fin (m + r + 1) → M :=
      Fin.cases (x 0) (fun idx ↦ Sum.elim (fun i ↦ x i.succ) u (finSumFinEquiv.symm idx))
    let Dz : Matrix (Fin (m + r + 1)) (Fin (m + r + 1)) ℝ :=
      Matrix.of fun i j ↦ ρ (z i) (z j) ^ 2
    let D₁ : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.of fun a b ↦ (ρ (u a) (x 0) ^ 2 + ρ (u b) (x 0) ^ 2 - ρ (u a) (u b) ^ 2) / 2
    (reducedMatrix Dz).det = G.det * (D₁ - Matrix.gram ℝ y).det := by
  intro pVecs G z Dz D₁
  let B : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun i a ↦ ⟪pVecs i, y a⟫
  have hL : ∀ i : Fin m, finSumFinEquiv.symm (Fin.castAdd r i) = Sum.inl i := fun i ↦ by
    rw [← finSumFinEquiv_apply_left (m := m) (n := r), Equiv.symm_apply_apply]
  have hR : ∀ a : Fin r, finSumFinEquiv.symm (Fin.natAdd m a) = Sum.inr a := fun a ↦ by
    rw [← finSumFinEquiv_apply_right (m := m) (n := r), Equiv.symm_apply_apply]
  have hred : (reducedMatrix Dz).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks G B Bᵀ D₁ := by
    ext (i | a) (j | b)
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, Matrix.fromBlocks_apply₁₁,
        reducedMatrix_apply, Dz, Matrix.of_apply, z, Fin.cases_succ, Fin.cases_zero, hL,
        Sum.elim_inl, G, Matrix.gram_apply, pVecs]
      have h1 := hdist i.succ 0
      have h2 := hdist 0 j.succ
      have h3 := hdist i.succ j.succ
      simp only [hp0, dist_zero_right, dist_zero_left] at h1 h2
      rw [← h1, ← h2, ← h3, dist_eq_norm, norm_sub_sq_real (p i.succ) (p j.succ)]
      ring
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Matrix.fromBlocks_apply₁₂, reducedMatrix_apply, Dz, Matrix.of_apply, z, Fin.cases_succ,
        Fin.cases_zero, hL, hR, Sum.elim_inl, Sum.elim_inr, B, pVecs]
      rw [real_inner_comm, hy_inner b i, hρ.comm (x 0) (u b), hρ.comm (x i.succ) (u b)]
      ring
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
        Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, reducedMatrix_apply, Dz, Matrix.of_apply,
        z, Fin.cases_succ, Fin.cases_zero, hL, hR, Sum.elim_inl, Sum.elim_inr, B, pVecs]
      rw [real_inner_comm, hy_inner a j, hρ.comm (x 0) (x j.succ)]
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₂,
        reducedMatrix_apply, Dz, Matrix.of_apply, z, Fin.cases_succ, Fin.cases_zero, hR,
        Sum.elim_inr, D₁]
      rw [hρ.comm (x 0) (u b)]
  have hinst : Invertible G := Matrix.invertibleOfIsUnitDet G hG
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv (reducedMatrix Dz), hred]
  exact @det_fromBlocks_gram _ _ _ m r pVecs hinst y hy_span D₁

private lemma mem_span_pVecs_of_zero_above {n m : ℕ} (hm : m ≤ n)
    (pVecs : Fin m → EuclideanSpace ℝ (Fin n))
    (htri : ∀ j : Fin m, ∀ r : Fin n, j.val + 1 ≤ r.val → pVecs j r = 0)
    (hli : LinearIndependent ℝ pVecs) (q : EuclideanSpace ℝ (Fin n))
    (hq : ∀ r : Fin n, m ≤ r.val → q r = 0) :
    q ∈ Submodule.span ℝ (Set.range pVecs) := by
  let Vsub : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    { carrier := {v | ∀ r : Fin n, m ≤ r.val → v r = 0}
      add_mem' := fun ha hb r hr ↦ by simp [ha r hr, hb r hr]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c _ ha r hr ↦ by simp [ha r hr] }
  have hp_mem : ∀ j : Fin m, pVecs j ∈ Vsub := fun j r hr ↦ htri j r (by omega)
  let pSub : Fin m → Vsub := fun j ↦ ⟨pVecs j, hp_mem j⟩
  have hpSub_li : LinearIndependent ℝ pSub := LinearIndependent.of_comp Vsub.subtype hli
  have hfin_le : Module.finrank ℝ Vsub ≤ m := by
    let proj : Vsub →ₗ[ℝ] (Fin m → ℝ) :=
      { toFun := fun v j ↦ v.1 ⟨j.val, by omega⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective proj := by
      intro u v huv
      ext r
      by_cases hrm : r.val < m
      · exact congrFun huv ⟨r.val, hrm⟩
      · rw [u.2 r (by omega), v.2 r (by omega)]
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  have hspan_top : Submodule.span ℝ (Set.range pSub) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hge : m ≤ Module.finrank ℝ Vsub := by
      rw [← Fintype.card_fin m, ← finrank_span_eq_card hpSub_li]
      exact Submodule.finrank_le _
    rw [finrank_span_eq_card hpSub_li, Fintype.card_fin]
    omega
  have hq_sub : (⟨q, hq⟩ : Vsub) ∈ Submodule.span ℝ (Set.range pSub) :=
    hspan_top ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hq_sub
  rw [Submodule.mem_span_range_iff_exists_fun ℝ]
  exact ⟨c, by simpa [pSub] using congrArg Subtype.val hc⟩

private lemma exists_triangular_realization {M : Type*} {ρ : M → M → ℝ}
    (hρ : Metric.IsSemimetric ρ) {n : ℕ} (x : Fin (n + 1) → M)
    (hpos : ∀ k : Fin n,
      0 < (-1 : ℝ) ^ (k.val + 2) *
        cayleyMengerDet ρ (fun i : Fin (k.val + 2) ↦ x ⟨i.val, by omega⟩)) :
    ∀ (m : ℕ) (hm : m ≤ n),
      ∃ p : Fin (m + 1) → EuclideanSpace ℝ (Fin n),
        (∀ i j : Fin (m + 1), dist (p i) (p j) = ρ (x ⟨i.val, by omega⟩) (x ⟨j.val, by omega⟩)) ∧
        (∀ i : Fin (m + 1), ∀ r : Fin n, i.val ≤ r.val → p i r = 0) ∧
        (∀ k : Fin m, 0 < p k.succ ⟨k.val, by omega⟩)
  | 0, _ => by
    refine ⟨fun _ ↦ 0, fun i j ↦ ?_, fun _ _ _ ↦ rfl, fun k ↦ Fin.elim0 k⟩
    fin_cases i; fin_cases j
    simp [hρ.self]
  | m + 1, hm => by
    obtain ⟨p_prev, hdist_prev, htri_prev, hdiag_prev⟩ :=
      exists_triangular_realization hρ x hpos m (by omega)
    have hp0 : p_prev 0 = 0 := by ext r; exact htri_prev 0 r (Nat.zero_le _)
    let pExt : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦
      if hj : j.val < m then p_prev ⟨j.val + 1, by omega⟩ else EuclideanSpace.single j 1
    have hpExt_tri : ∀ j r : Fin n, j < r → pExt j r = 0 := by
      intro j r hjr
      simp only [pExt]
      split_ifs with hj
      · exact htri_prev ⟨j.val + 1, by omega⟩ r (by change j.val + 1 ≤ r.val; exact hjr)
      · simp [ne_of_gt hjr]
    have hpExt_diag : ∀ j : Fin n, pExt j j ≠ 0 := by
      intro j
      simp only [pExt]
      split_ifs with hj
      · exact (hdiag_prev ⟨j.val, hj⟩).ne'
      · simp
    let xNext : M := x ⟨m + 1, by omega⟩
    let b : Fin n → ℝ := fun j ↦
      if hj : j.val < m then
        (ρ xNext (x 0) ^ 2 + ρ (x ⟨j.val + 1, by omega⟩) (x 0) ^ 2 -
          ρ xNext (x ⟨j.val + 1, by omega⟩) ^ 2) / 2
      else 0
    let q_base : EuclideanSpace ℝ (Fin n) := solveTriangular pExt b
    have hq_base_zero : ∀ r : Fin n, m ≤ r.val → q_base r = 0 := by
      intro r hr
      refine solveTriangular_eq_zero_of_row_zero pExt b r ?_ ?_
      · simp [b, show ¬(r.val < m) by omega]
      · intro l hlr; simp [pExt, show ¬(r.val < m) by omega, ne_of_gt hlr]
    have hq_base_inner : ∀ j : Fin m,
        ⟪q_base, p_prev j.succ⟫ =
          (ρ xNext (x 0) ^ 2 + ρ (x ⟨j.val + 1, by omega⟩) (x 0) ^ 2 -
            ρ xNext (x ⟨j.val + 1, by omega⟩) ^ 2) / 2 := by
      intro j
      have h1 := inner_solveTriangular pExt hpExt_tri hpExt_diag b ⟨j.val, by omega⟩
      simp only [pExt, b, j.2, ↓reduceDIte] at h1
      exact h1
    let pVecs : Fin m → EuclideanSpace ℝ (Fin n) := fun j ↦ p_prev j.succ
    have hpVecs_li : LinearIndependent ℝ pVecs :=
      linearIndependent_of_triangular pVecs (fun j r hr ↦ htri_prev j.succ r hr)
        (fun j ↦ ⟨by omega, (hdiag_prev j).ne'⟩)
    have hG_pos : (Matrix.gram ℝ pVecs).PosDef := Matrix.posDef_gram_of_linearIndependent hpVecs_li
    have hG_unit : IsUnit (Matrix.gram ℝ pVecs).det := hG_pos.det_pos.ne'.isUnit
    have hq_span : q_base ∈ Submodule.span ℝ (Set.range pVecs) :=
      mem_span_pVecs_of_zero_above (by omega) pVecs (fun j r hr ↦ htri_prev j.succ r hr) hpVecs_li
        q_base hq_base_zero
    let δ : ℝ := ρ xNext (x 0) ^ 2 - ‖q_base‖ ^ 2
    have hδ_pos : 0 < δ := by
      let xSub : Fin (m + 1) → M := fun i ↦ x ⟨i.val, by omega⟩
      let xExt : Fin (m + 2) → M := fun i ↦ x ⟨i.val, by omega⟩
      have hL (k : Fin m) :
          (finSumFinEquiv (m := m) (n := 1)).symm k.castSucc = Sum.inl k := by
        change (finSumFinEquiv (m := m) (n := 1)).symm (Fin.castAdd 1 k) = Sum.inl k
        rw [← finSumFinEquiv_apply_left (m := m) (n := 1), Equiv.symm_apply_apply]
      have hR : (finSumFinEquiv (m := m) (n := 1)).symm (Fin.last m) = Sum.inr 0 := by
        have h : (Fin.last m : Fin (m + 1)) = finSumFinEquiv (Sum.inr (0 : Fin 1)) := by
          ext; simp [finSumFinEquiv_apply_right]
        rw [h, Equiv.symm_apply_apply]
      have hz_eq : Fin.cases (motive := fun _ ↦ M) (xSub 0) (fun idx ↦
          Sum.elim (fun i ↦ xSub i.succ) ![xNext] (finSumFinEquiv.symm idx)) = xExt := by
        ext i
        refine Fin.cases rfl (fun j ↦ ?_) i
        refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · rw [Fin.succ_last, ← Fin.succ_last m, Fin.cases_succ, hR, Sum.elim_inr,
            Matrix.cons_val_zero]
          rfl
        · simp [hL, xSub, xExt]
      have hdet := reducedMatrix_append_det hρ xSub p_prev hp0 hdist_prev ![xNext] ![q_base]
        (fun a j ↦ by fin_cases a; simpa [xSub, xNext] using hq_base_inner j)
        (fun a ↦ by fin_cases a; exact hq_span) hG_unit
      rw [hz_eq] at hdet
      have hdet1 : ((Matrix.of fun a b : Fin 1 ↦
          (ρ (![xNext] a) (xSub 0) ^ 2 + ρ (![xNext] b) (xSub 0) ^ 2 -
            ρ (![xNext] a) (![xNext] b) ^ 2) / 2) - Matrix.gram ℝ ![q_base]).det = δ := by
        rw [Matrix.det_unique]
        simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.gram_apply, Matrix.cons_val_fin_one,
          real_inner_self_eq_norm_sq, hρ.self, δ]
        change (ρ xNext (x ⟨0, by omega⟩) ^ 2 + ρ xNext (x ⟨0, by omega⟩) ^ 2 - 0 ^ 2) / 2 -
          ‖q_base‖ ^ 2 = ρ xNext (x 0) ^ 2 - ‖q_base‖ ^ 2
        have hx0 : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
        rw [hx0]
        ring
      have hcm_eq : (-1 : ℝ) ^ (m + 2) * cayleyMengerDet ρ xExt =
          (2 : ℝ) ^ (m + 1) * (Matrix.gram ℝ pVecs).det * δ := by
        rw [cayleyMengerDet_def, cayleyMengerMatrix_eq_borderedMatrix,
          borderedMatrix_det_eq_reducedMatrix_det _ (by simp [hρ.self]), hdet, hdet1]
        have hsign : (-1 : ℝ) ^ (m + 2) * (-1 : ℝ) ^ (m + 2) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc
          (-1 : ℝ) ^ (m + 2) *
              ((-1 : ℝ) ^ (m + 2) * (2 : ℝ) ^ (m + 1) *
                ((Matrix.gram ℝ pVecs).det * δ))
            = ((-1 : ℝ) ^ (m + 2) * (-1 : ℝ) ^ (m + 2)) *
                ((2 : ℝ) ^ (m + 1) * (Matrix.gram ℝ pVecs).det * δ) := by ring
          _ = (2 : ℝ) ^ (m + 1) * (Matrix.gram ℝ pVecs).det * δ := by rw [hsign, one_mul]
      have hprod_pos : 0 < (2 : ℝ) ^ (m + 1) * (Matrix.gram ℝ pVecs).det * δ := by
        rw [← hcm_eq]; exact hpos ⟨m, by omega⟩
      exact (mul_pos_iff_of_pos_left (mul_pos (pow_pos zero_lt_two _) hG_pos.det_pos)).mp hprod_pos
    let t : ℝ := Real.sqrt δ
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hδ_pos
    let em : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨m, by omega⟩ 1
    let q : EuclideanSpace ℝ (Fin n) := q_base + t • em
    have hortho_em : ∀ i : Fin (m + 1), ⟪em, p_prev i⟫ = 0 := fun i ↦ by
      rw [real_inner_comm]
      have hle_m : i.val ≤ (⟨m, by omega⟩ : Fin n).val := by change i.val ≤ m; omega
      simp [em, EuclideanSpace.inner_single_right, htri_prev i ⟨m, by omega⟩ hle_m]
    have hortho_qbase_em : ⟪q_base, em⟫ = 0 := by
      simp [em, EuclideanSpace.inner_single_right, hq_base_zero ⟨m, by omega⟩ le_rfl]
    have hnorm_q : ‖q‖ ^ 2 = ρ xNext (x 0) ^ 2 := by
      dsimp only [q]
      rw [norm_add_sq_real q_base (t • em), inner_smul_right, hortho_qbase_em, mul_zero,
        norm_smul, Real.norm_of_nonneg ht_pos.le, PiLp.norm_single, norm_one,
        mul_one, Real.sq_sqrt hδ_pos.le]
      dsimp only [δ]; ring
    have hdist_q : ∀ j' : Fin (m + 1),
        dist q (p_prev j') = ρ xNext (x ⟨j'.val, by omega⟩) := fun j' ↦ by
      refine (sq_eq_sq₀ dist_nonneg (hρ.nonneg _ _)).mp ?_
      rw [dist_eq_norm, norm_sub_sq_real q (p_prev j')]
      have hinner_q : ⟪q, p_prev j'⟫ = ⟪q_base, p_prev j'⟫ := by
        simp [q, inner_add_left, inner_smul_left, hortho_em j']
      rw [hnorm_q, hinner_q]
      refine Fin.cases ?_ (fun k ↦ ?_) j'
      · simp [hp0]
      · have hpj : ‖p_prev k.succ‖ ^ 2 = ρ (x ⟨k.val + 1, by omega⟩) (x 0) ^ 2 := by
          have hd := hdist_prev k.succ 0
          simp only [hp0, dist_zero_right] at hd
          rw [hd]; rfl
        have hidx : (⟨k.succ.val, by omega⟩ : Fin (n + 1)) = ⟨k.val + 1, by omega⟩ := by ext; simp
        rw [hpj, hq_base_inner k, hidx]; ring
    refine ⟨Fin.snoc p_prev q, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [hρ.self]
      · simpa only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc] using
          hdist_q j'
      · simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
        rw [dist_comm, hρ.comm]; exact hdist_q i'
      · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hdist_prev i' j'
    · intro i r
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · intro hr
        simp only [Fin.val_last] at hr
        simp only [Fin.snoc_last, q, em, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
          smul_eq_mul]
        rw [hq_base_zero r (by omega), zero_add]
        have hne : (⟨m, by omega⟩ : Fin n) ≠ r :=
          Fin.ne_of_val_ne (by change m ≠ r.val; omega)
        simp [hne.symm]
      · intro hr; simpa only [Fin.val_castSucc, Fin.snoc_castSucc] using htri_prev i' r hr
    · intro k
      refine Fin.lastCases ?_ (fun k' ↦ ?_) k
      · simp only [Fin.succ_last, Fin.snoc_last, Fin.val_last, q, em, PiLp.add_apply,
          PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, ↓reduceIte, mul_one]
        rw [hq_base_zero ⟨m, by omega⟩ le_rfl, zero_add]; exact ht_pos
      · have hk : k'.castSucc.succ = k'.succ.castSucc := rfl
        rw [hk, Fin.snoc_castSucc]
        exact hdiag_prev k'

private lemma menger_backward {M : Type*} {ρ : M → M → ℝ} (hρ : Metric.IsSemimetric ρ)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + 1) → M)
    (hpos : ∀ k : Fin n,
      0 < (-1 : ℝ) ^ (k.val + 2) *
        cayleyMengerDet ρ (fun i : Fin (k.val + 2) ↦ x ⟨i.val, by omega⟩))
    (hzero : ∀ u v : M,
      cayleyMengerDet ρ (Fin.snoc x u) = 0 ∧
      cayleyMengerDet ρ (Fin.snoc x v) = 0 ∧
      cayleyMengerDet ρ (Fin.snoc (Fin.snoc x u) v) = 0) :
    EmbedsIsometricallyIn ρ n ∧ ¬ EmbedsIsometricallyIn ρ (n - 1) := by
  rw [embedsIsometricallyIn_iff, embedsIsometricallyIn_iff]
  obtain ⟨p, hdist_p', htri_p, hdiag_p⟩ := exists_triangular_realization hρ x hpos n le_rfl
  have hdist_p : ∀ i j : Fin (n + 1), dist (p i) (p j) = ρ (x i) (x j) := fun i j ↦ by
    simpa only [Fin.eta] using hdist_p' i j
  have hp0 : p 0 = 0 := by ext r; exact htri_p 0 r (Nat.zero_le _)
  let basisVecs : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ p j.succ
  have hbasis_tri : ∀ j r : Fin n, j < r → basisVecs j r = 0 := fun j r hjr ↦
    htri_p j.succ r (by change j.val + 1 ≤ r.val; exact hjr)
  have hbasis_diag : ∀ j : Fin n, basisVecs j j ≠ 0 := fun j ↦ (hdiag_p j).ne'
  have hbasis_li : LinearIndependent ℝ basisVecs :=
    linearIndependent_of_triangular basisVecs (fun j r hr ↦ htri_p j.succ r hr)
      (fun j ↦ ⟨j.2, hbasis_diag j⟩)
  have hG_pos : (Matrix.gram ℝ basisVecs).PosDef :=
    Matrix.posDef_gram_of_linearIndependent hbasis_li
  have hG_unit : IsUnit (Matrix.gram ℝ basisVecs).det := hG_pos.det_pos.ne'.isUnit
  have hspan_top : Submodule.span ℝ (Set.range basisVecs) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hbasis_li, Fintype.card_fin, finrank_euclideanSpace_fin]
  let f : M → EuclideanSpace ℝ (Fin n) := fun u ↦
    solveTriangular basisVecs fun j ↦
      (ρ u (x 0) ^ 2 + ρ (x j.succ) (x 0) ^ 2 - ρ u (x j.succ) ^ 2) / 2
  have hf_inner : ∀ u : M, ∀ j : Fin n,
      ⟪f u, p j.succ⟫ = (ρ u (x 0) ^ 2 + ρ (x j.succ) (x 0) ^ 2 - ρ u (x j.succ) ^ 2) / 2 :=
    fun u j ↦ inner_solveTriangular basisVecs hbasis_tri hbasis_diag _ j
  have hf_norm_sq : ∀ u : M, ‖f u‖ ^ 2 = ρ u (x 0) ^ 2 := fun u ↦ by
    have hL (k : Fin n) :
        (finSumFinEquiv (m := n) (n := 1)).symm k.castSucc = Sum.inl k := by
      change (finSumFinEquiv (m := n) (n := 1)).symm (Fin.castAdd 1 k) = Sum.inl k
      rw [← finSumFinEquiv_apply_left (m := n) (n := 1), Equiv.symm_apply_apply]
    have hR : (finSumFinEquiv (m := n) (n := 1)).symm (Fin.last n) = Sum.inr 0 := by
      have h : (Fin.last n : Fin (n + 1)) = finSumFinEquiv (Sum.inr (0 : Fin 1)) := by
        ext; simp [finSumFinEquiv_apply_right]
      rw [h, Equiv.symm_apply_apply]
    have hz_eq : Fin.cases (motive := fun _ ↦ M) (x 0) (fun idx ↦
        Sum.elim (fun i ↦ x i.succ) ![u] (finSumFinEquiv.symm idx)) = Fin.snoc x u := by
      ext i
      refine Fin.cases rfl (fun j ↦ ?_) i
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · rw [Fin.cases_succ, hR, Sum.elim_inr, Matrix.cons_val_zero, Fin.succ_last, Fin.snoc_last]
      · conv_lhs => rw [Fin.cases_succ, hL, Sum.elim_inl]
        rw [Fin.succ_castSucc, Fin.snoc_castSucc]
    have hdet := reducedMatrix_append_det hρ x p hp0 hdist_p ![u] ![f u]
      (fun a j ↦ by fin_cases a; exact hf_inner u j)
      (fun a ↦ by fin_cases a; exact hspan_top ▸ Submodule.mem_top) hG_unit
    rw [hz_eq] at hdet
    have hcm0 : cayleyMengerDet ρ (Fin.snoc x u) = 0 := (hzero u u).1
    rw [cayleyMengerDet_def, cayleyMengerMatrix_eq_borderedMatrix,
      borderedMatrix_det_eq_reducedMatrix_det _ (by simp [hρ.self]), hdet] at hcm0
    have hne : (-1 : ℝ) ^ (n + 2) * (2 : ℝ) ^ (n + 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ two_ne_zero)
    have hprod0 := (mul_eq_zero.mp hcm0).resolve_left hne
    have hschur0 := (mul_eq_zero.mp hprod0).resolve_left hG_pos.det_pos.ne'
    rw [Matrix.det_unique] at hschur0
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.gram_apply, Matrix.cons_val_fin_one,
      real_inner_self_eq_norm_sq, hρ.self] at hschur0
    linarith
  refine ⟨⟨f, fun u v ↦ (sq_eq_sq₀ dist_nonneg (hρ.nonneg u v)).mp ?_⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  · have hz_eq : Fin.cases (motive := fun _ ↦ M) (x 0) (fun idx ↦
        Sum.elim (fun i ↦ x i.succ) ![u, v] (finSumFinEquiv.symm idx)) =
        Fin.snoc (Fin.snoc x u) v := by
      ext i
      refine Fin.cases rfl (fun j ↦ ?_) i
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · have hidx : (Fin.last (n + 1) : Fin (n + 2)) =
            finSumFinEquiv (Sum.inr (1 : Fin 2)) := by
          ext; simp [finSumFinEquiv_apply_right]
        conv_lhs =>
          rw [Fin.cases_succ, hidx, Equiv.symm_apply_apply, Sum.elim_inr, Matrix.cons_val_one,
            Matrix.cons_val_zero]
        rw [Fin.succ_last, Fin.snoc_last]
      · refine Fin.lastCases ?_ (fun k ↦ ?_) j'
        · have hidx : (Fin.last n : Fin (n + 1)).castSucc =
              finSumFinEquiv (Sum.inr (0 : Fin 2)) := by
            ext; simp [finSumFinEquiv_apply_right]
          conv_lhs =>
            rw [Fin.cases_succ, hidx, Equiv.symm_apply_apply, Sum.elim_inr, Matrix.cons_val_zero]
          rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
        · have hidx : k.castSucc.castSucc =
              finSumFinEquiv (Sum.inl k : Fin n ⊕ Fin 2) := by
            ext; simp [finSumFinEquiv_apply_left]
          conv_lhs =>
            rw [Fin.cases_succ, hidx, Equiv.symm_apply_apply, Sum.elim_inl]
          rw [Fin.succ_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    have hdet := reducedMatrix_append_det hρ x p hp0 hdist_p ![u, v] ![f u, f v]
      (fun a j ↦ by fin_cases a <;> exact hf_inner _ j)
      (fun _ ↦ hspan_top ▸ Submodule.mem_top) hG_unit
    rw [hz_eq] at hdet
    have hcm0 : cayleyMengerDet ρ (Fin.snoc (Fin.snoc x u) v) = 0 := (hzero u v).2.2
    rw [cayleyMengerDet_def, cayleyMengerMatrix_eq_borderedMatrix,
      borderedMatrix_det_eq_reducedMatrix_det _ (by simp [hρ.self]), hdet] at hcm0
    have hne : (-1 : ℝ) ^ (n + 3) * (2 : ℝ) ^ (n + 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ two_ne_zero)
    have hprod0 := (mul_eq_zero.mp hcm0).resolve_left hne
    have hschur0 := (mul_eq_zero.mp hprod0).resolve_left hG_pos.det_pos.ne'
    rw [Matrix.det_fin_two] at hschur0
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.gram_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, real_inner_self_eq_norm_sq, hf_norm_sq,
      hρ.self, hρ.comm v u] at hschur0
    rw [real_inner_comm (f v) (f u)] at hschur0
    have hdiag0 : (ρ u (x 0) ^ 2 + ρ u (x 0) ^ 2 - 0 ^ 2) / 2 - ρ u (x 0) ^ 2 = 0 := by ring
    have hdiag1 : (ρ v (x 0) ^ 2 + ρ v (x 0) ^ 2 - 0 ^ 2) / 2 - ρ v (x 0) ^ 2 = 0 := by ring
    have hoff : (ρ v (x 0) ^ 2 + ρ u (x 0) ^ 2 - ρ u v ^ 2) / 2 - ⟪f v, f u⟫ =
        (ρ u (x 0) ^ 2 + ρ v (x 0) ^ 2 - ρ u v ^ 2) / 2 - ⟪f v, f u⟫ := by ring
    rw [hdiag0, hdiag1, hoff, zero_mul, zero_sub, neg_eq_zero, ← sq] at hschur0
    have hc_eq : (ρ u (x 0) ^ 2 + ρ v (x 0) ^ 2 - ρ u v ^ 2) / 2 = ⟪f u, f v⟫ := by
      have := sq_eq_zero_iff.mp hschur0
      rw [real_inner_comm] at this
      linarith
    rw [dist_eq_norm, norm_sub_sq_real (f u) (f v), hf_norm_sq u, hf_norm_sq v]
    linarith
  · have hgram_eq : gramMatrix (g ∘ x) = Matrix.gram ℝ basisVecs := by
      ext i j
      simp only [gramMatrix_apply, Function.comp_apply, Matrix.gram_apply, basisVecs]
      have h1 : (dist (g (x i.succ)) (g (x 0))) ^ 2 = (dist (p i.succ) (p 0)) ^ 2 := by
        rw [hg, hdist_p]
      have h2 : (dist (g (x 0)) (g (x j.succ))) ^ 2 = (dist (p 0) (p j.succ)) ^ 2 := by
        rw [hg, hdist_p]
      have h3 : (dist (g (x i.succ)) (g (x j.succ))) ^ 2 = (dist (p i.succ) (p j.succ)) ^ 2 := by
        rw [hg, hdist_p]
      simp only [dist_eq_norm] at h1 h2 h3
      set u1 := g (x i.succ) - g (x 0); set v1 := g (x j.succ) - g (x 0)
      set u2 := p i.succ - p 0; set v2 := p j.succ - p 0
      have h0j1 : g (x 0) - g (x j.succ) = -v1 := by simp [v1]
      have hij1 : g (x i.succ) - g (x j.succ) = u1 - v1 := by simp [u1, v1]
      have h0j2 : p 0 - p j.succ = -v2 := by simp [v2]
      have hij2 : p i.succ - p j.succ = u2 - v2 := by simp [u2, v2]
      rw [h0j1, norm_neg] at h2
      rw [hij1, norm_sub_sq_real u1 v1] at h3
      rw [h0j2, norm_neg] at h2
      rw [hij2, norm_sub_sq_real u2 v2] at h3
      dsimp only [u2, v2] at h1 h2 h3 ⊢
      simp only [hp0, sub_zero] at h1 h2 h3 ⊢
      linarith
    have hdet_ne : (gramMatrix (g ∘ x)).det ≠ 0 := hgram_eq ▸ hG_pos.det_pos.ne'
    rw [gramMatrix_def] at hdet_ne
    have hcard := (Matrix.linearIndependent_of_det_gram_ne_zero hdet_ne).fintype_card_le_finrank
    simp at hcard
    omega

/-- Menger's isometric embedding characterization: a semimetric space `(M, ρ)` embeds
isometrically into `ℝ^n` (`1 ≤ n`) and not into `ℝ^(n - 1)` if and only if there exist `n + 1`
points `x_0, ..., x_n` whose leading Cayley--Menger determinants have alternating signs
`(-1)^(k + 1) cm(x_0, ..., x_k) > 0` for `1 ≤ k ≤ n` and whose extensions by any one or two
points `u, v ∈ M` have vanishing Cayley--Menger determinant. -/
theorem menger_embedding_theorem {M : Type*} {ρ : M → M → ℝ} (hρ : Metric.IsSemimetric ρ)
    {n : ℕ} (hn : 1 ≤ n) :
    (EmbedsIsometricallyIn ρ n ∧ ¬ EmbedsIsometricallyIn ρ (n - 1)) ↔
      ∃ x : Fin (n + 1) → M,
        (∀ k : Fin n,
          0 < (-1 : ℝ) ^ (k.val + 2) *
            cayleyMengerDet ρ (fun i : Fin (k.val + 2) ↦ x ⟨i.val, by omega⟩)) ∧
        (∀ u v : M,
          cayleyMengerDet ρ (Fin.snoc x u) = 0 ∧
          cayleyMengerDet ρ (Fin.snoc x v) = 0 ∧
          cayleyMengerDet ρ (Fin.snoc (Fin.snoc x u) v) = 0) :=
  ⟨fun ⟨h1, h2⟩ ↦ menger_forward hn h1 h2,
   fun ⟨x, hpos, hzero⟩ ↦ menger_backward hρ hn x hpos hzero⟩

/-- At `n = 0`, the unguarded Menger biconditional fails on the one-point semimetric space
`(Unit, fun _ _ ↦ 0)`: Lean's `ℕ`-subtraction evaluates `0 - 1` to `0`, making the left-hand side
false while the right-hand side holds vacuously. -/
theorem menger_embedding_theorem_zero_counterexample :
    let ρ : Unit → Unit → ℝ := fun _ _ ↦ 0
    Metric.IsSemimetric ρ ∧
      ¬((EmbedsIsometricallyIn ρ 0 ∧ ¬EmbedsIsometricallyIn ρ (0 - 1)) ↔
        ∃ x : Fin (0 + 1) → Unit,
          (∀ k : Fin 0,
            0 < (-1 : ℝ) ^ (k.val + 2) *
              cayleyMengerDet ρ (fun i : Fin (k.val + 2) ↦ x ⟨i.val, by omega⟩)) ∧
          (∀ u v : Unit,
            cayleyMengerDet ρ (Fin.snoc x u) = 0 ∧
            cayleyMengerDet ρ (Fin.snoc x v) = 0 ∧
            cayleyMengerDet ρ (Fin.snoc (Fin.snoc x u) v) = 0)) := by
  intro ρ
  refine ⟨Metric.isSemimetric_iff.mpr
    ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ by simp [ρ], fun _ _ ↦ rfl⟩, ?_⟩
  have hlhs : ¬(EmbedsIsometricallyIn ρ 0 ∧ ¬EmbedsIsometricallyIn ρ (0 - 1)) := by
    rintro ⟨h1, h2⟩
    exact h2 h1
  have hrhs : ∃ x : Fin (0 + 1) → Unit,
      (∀ k : Fin 0,
        0 < (-1 : ℝ) ^ (k.val + 2) *
          cayleyMengerDet ρ (fun i : Fin (k.val + 2) ↦ x ⟨i.val, by omega⟩)) ∧
      (∀ u v : Unit,
        cayleyMengerDet ρ (Fin.snoc x u) = 0 ∧
        cayleyMengerDet ρ (Fin.snoc x v) = 0 ∧
        cayleyMengerDet ρ (Fin.snoc (Fin.snoc x u) v) = 0) := by
    refine ⟨fun _ ↦ (), fun k ↦ Fin.elim0 k, fun u v ↦ ?_⟩
    have hzero : ∀ {m : ℕ} (y : Fin (m + 2) → Unit), cayleyMengerDet ρ y = 0 := by
      intro m y
      rw [cayleyMengerDet_def]
      apply Matrix.det_zero_of_row_eq
        (show (0 : Fin (m + 2)).succ ≠ (1 : Fin (m + 2)).succ from
          (Fin.succ_injective (n := m + 2)).ne Fin.zero_ne_one)
      ext j
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · rw [cayleyMengerMatrix_succ_zero, cayleyMengerMatrix_succ_zero]
      · rw [cayleyMengerMatrix_succ_succ, cayleyMengerMatrix_succ_succ]
    exact ⟨hzero _, hzero _, hzero _⟩
  intro hiff
  exact hlhs (hiff.mpr hrhs)

end Papers.arxiv_2203_05305
