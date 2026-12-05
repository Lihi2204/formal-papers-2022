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

public import Papers.arxiv_2203_05305.CauchyRigidity
public import Papers.arxiv_2203_05305.Menger
public import Papers.arxiv_2203_05305.NecessaryConditions

import PaperLib.Analysis.PolyhedralBanach.Polytope
import Mathlib.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Main Result: Necessary and Sufficient Conditions for Affine Equivalence of Convex Octahedra

This module completes the formalization of Victor Alexandrov's main theorem (Theorem 2,
`alex_hs80.tex:475-621`) and Problem 1 (`alex_hs80.tex:36-39`) from *How to decide whether two
convex octahedra are affinely equivalent using their natural developments only*
(`arXiv:2203.05305v1`), verified entirely under standard Lean axioms.

## Main declarations

* `exists_embedding_of_groupOne`, `isConvexOctahedron_of_groupTwo`: Menger isometric
  realization from Group 1 conditions and convexity recovery from Group 2 conditions.
* `alexandrov_theorem_2_devs`, `alexandrov_theorem_2`: Theorem 2 characterizing labeled affine
  equivalence of convex octahedra in `ℝ³` via `NecessaryConditions` on their natural
  developments.
* `IsOctAutomorphism`, `NaturalDevelopment.reindex`,
  `affinelyEquivalentOctahedraSurface_iff_exists_automorphism`, `problem_1_surface_iff`:
  unlabeled surface affine equivalence and complete resolution of Problem 1 using natural
  developments alone.
* `stretchedRegularOctahedron`, `regular_and_stretched_affinelyEquivalent_not_congruent`,
  `asymmetricConvexOctahedron`, `regular_and_asymmetric_not_affinelyEquivalent`: concrete
  positive (anisotropic non-congruent) and negative (asymmetric non-affinely-equivalent)
  convex-octahedron witnesses.

## Source correspondence

* `alex_hs80.tex:496-557`: `exists_embedding_of_groupOne`, `isConvexOctahedron_of_groupTwo`.
* `alex_hs80.tex:475-621`: `alexandrov_theorem_2_devs`, `alexandrov_theorem_2`.
* `alex_hs80.tex:36-39`:
  `affinelyEquivalentOctahedraSurface_iff_exists_automorphism`, `problem_1_surface_iff`.

## Formalization Notes

Theorem 2 uses the repaired Group 2 and Group 4 conditions from `NecessaryConditions.lean`
(substituting `t = 0` at the `(3, 4)` entry as specified at `alex_hs80.tex:311` rather than the
misprinted `(2, 3)` entry in displayed matrix (11) and inequality (12)).
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2203_05305

/-! ### 1. Menger realization and convexity recovery -/

private lemma cayleyMengerDet_eq_zero_of_eq {M : Type*} {k : ℕ} (ρ : M → M → ℝ)
    (y : Fin (k + 1) → M) {a b : Fin (k + 1)} (hab : a ≠ b) (hy : y a = y b) :
    cayleyMengerDet ρ y = 0 := by
  rw [cayleyMengerDet_def]
  apply Matrix.det_zero_of_row_eq ((Fin.succ_injective _).ne hab)
  ext j
  refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp
  · simp [hy]

private lemma cayleyMengerDet_pair_eq (R : NaturalDevelopment) (δ₀₅ δ₁₄ δ₂₃ : ℝ) :
    cayleyMengerDet (devDist R δ₀₅ δ₁₄ δ₂₃) ![0, 1] = 2 * R.edgeLength 0 1 ^ 2 := by
  rw [cayleyMengerDet_def, Matrix.det_fin_three]
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  simp only [h1, h2, cayleyMengerMatrix_zero_zero, cayleyMengerMatrix_zero_succ,
    cayleyMengerMatrix_succ_zero, cayleyMengerMatrix_succ_succ,
    Matrix.cons_val_zero, Matrix.cons_val_one, devDist_self,
    devDist_edge _ _ _ _ (by decide : isOctEdge 0 1),
    devDist_edge _ _ _ _ (by decide : isOctEdge 1 0), R.edgeLength_symm]
  ring

/-- Any natural development `R` with positive candidate diagonal lengths `(δ₀₅, δ₁₄, δ₂₃)`
satisfying `GroupOneConditions` admits an isometric embedding of `(Fin 6, devDist R δ₀₅ δ₁₄ δ₂₃)`
into `ℝ³`. -/
theorem exists_embedding_of_groupOne {R : NaturalDevelopment} {δ₀₅ δ₁₄ δ₂₃ : ℝ}
    (h05 : 0 < δ₀₅) (h14 : 0 < δ₁₄) (h23 : 0 < δ₂₃)
    (hg1 : GroupOneConditions R δ₀₅ δ₁₄ δ₂₃) :
    ∃ f : Fin 6 → Vec3, ∀ i j : Fin 6, dist (f i) (f j) = devDist R δ₀₅ δ₁₄ δ₂₃ i j := by
  let ρ := devDist R δ₀₅ δ₁₄ δ₂₃
  have hρ : Metric.IsSemimetric ρ := isSemimetric_devDist R h05 h14 h23
  obtain ⟨hpos3, h04, h05_cm, h045⟩ := groupOneConditions_iff.mp hg1
  obtain ⟨he01, hneg2⟩ := groupOne_eq6_of_naturalDevelopment R δ₀₅ δ₁₄ δ₂₃
  let x : Fin 4 → Fin 6 := ![0, 1, 2, 3]
  have hsnoc1 : ∀ u : Fin 6, cayleyMengerDet ρ (Fin.snoc x u) = 0 := by
    intro u
    fin_cases u
    · exact cayleyMengerDet_eq_zero_of_eq ρ _ (by decide : (0 : Fin 5) ≠ 4) rfl
    · exact cayleyMengerDet_eq_zero_of_eq ρ _ (by decide : (1 : Fin 5) ≠ 4) rfl
    · exact cayleyMengerDet_eq_zero_of_eq ρ _ (by decide : (2 : Fin 5) ≠ 4) rfl
    · exact cayleyMengerDet_eq_zero_of_eq ρ _ (by decide : (3 : Fin 5) ≠ 4) rfl
    · change cayleyMengerDet ρ (Fin.snoc x (4 : Fin 6)) = 0
      have hfun : Fin.snoc x (4 : Fin 6) = ![0, 1, 2, 3, 4] := by ext i; fin_cases i <;> rfl
      rw [hfun]; exact h04
    · change cayleyMengerDet ρ (Fin.snoc x (5 : Fin 6)) = 0
      have hfun : Fin.snoc x (5 : Fin 6) = ![0, 1, 2, 3, 5] := by ext i; fin_cases i <;> rfl
      rw [hfun]; exact h05_cm
  have hsnoc2 : ∀ u v : Fin 6, cayleyMengerDet ρ (Fin.snoc (Fin.snoc x u) v) = 0 := by
    intro u v
    fin_cases u
    · exact cayleyMengerDet_eq_zero_of_eq ρ _ (by decide : (0 : Fin 6) ≠ 4) rfl
    · exact cayleyMengerDet_eq_zero_of_eq ρ _ (by decide : (1 : Fin 6) ≠ 4) rfl
    · exact cayleyMengerDet_eq_zero_of_eq ρ _ (by decide : (2 : Fin 6) ≠ 4) rfl
    · exact cayleyMengerDet_eq_zero_of_eq ρ _ (by decide : (3 : Fin 6) ≠ 4) rfl
    · fin_cases v
      · exact cayleyMengerDet_eq_zero_of_eq ρ _ (by decide : (0 : Fin 6) ≠ 5) rfl
      · exact cayleyMengerDet_eq_zero_of_eq ρ _ (by decide : (1 : Fin 6) ≠ 5) rfl
      · exact cayleyMengerDet_eq_zero_of_eq ρ _ (by decide : (2 : Fin 6) ≠ 5) rfl
      · exact cayleyMengerDet_eq_zero_of_eq ρ _ (by decide : (3 : Fin 6) ≠ 5) rfl
      · exact cayleyMengerDet_eq_zero_of_eq ρ _ (by decide : (4 : Fin 6) ≠ 5) rfl
      · change cayleyMengerDet ρ (Fin.snoc (Fin.snoc x (4 : Fin 6)) 5) = 0
        have hfun : Fin.snoc (Fin.snoc x (4 : Fin 6)) 5 = ![0, 1, 2, 3, 4, 5] := by
          ext i; fin_cases i <;> rfl
        rw [hfun]; exact h045
    · fin_cases v
      · exact cayleyMengerDet_eq_zero_of_eq ρ _ (by decide : (0 : Fin 6) ≠ 5) rfl
      · exact cayleyMengerDet_eq_zero_of_eq ρ _ (by decide : (1 : Fin 6) ≠ 5) rfl
      · exact cayleyMengerDet_eq_zero_of_eq ρ _ (by decide : (2 : Fin 6) ≠ 5) rfl
      · exact cayleyMengerDet_eq_zero_of_eq ρ _ (by decide : (3 : Fin 6) ≠ 5) rfl
      · change cayleyMengerDet ρ (Fin.snoc (Fin.snoc x (5 : Fin 6)) 4) = 0
        have hfun : Fin.snoc (Fin.snoc x (5 : Fin 6)) 4 =
            ![0, 1, 2, 3, 4, 5] ∘ ⇑(Equiv.swap (4 : Fin 6) 5) := by
          ext i; fin_cases i <;> rfl
        rw [hfun, cayleyMengerDet_reindex]; exact h045
      · exact cayleyMengerDet_eq_zero_of_eq ρ _ (by decide : (4 : Fin 6) ≠ 5) rfl
  have hmenger : EmbedsIsometricallyIn ρ 3 ∧ ¬EmbedsIsometricallyIn ρ 2 := by
    refine (menger_embedding_theorem hρ (n := 3) (by decide)).mpr ⟨x, ?_, ?_⟩
    · intro k
      fin_cases k
      · have hfun : (fun i : Fin 2 ↦ x ⟨i.val, by omega⟩) = ![0, 1] := by
          ext i; fin_cases i <;> rfl
        simp only [zero_add]
        rw [hfun, cayleyMengerDet_pair_eq]
        nlinarith
      · have hfun : (fun i : Fin 3 ↦ x ⟨i.val, by omega⟩) = ![0, 1, 2] := by
          ext i; fin_cases i <;> rfl
        rw [hfun]
        norm_num
        exact hneg2
      · have hfun : (fun i : Fin 4 ↦ x ⟨i.val, by omega⟩) = ![0, 1, 2, 3] := by
          ext i; fin_cases i <;> rfl
        rw [hfun]
        norm_num
        exact hpos3
    · intro u v
      exact ⟨hsnoc1 u, hsnoc1 v, hsnoc2 u v⟩
  exact embedsIsometricallyIn_iff.mp hmenger.1

private lemma det3_cycle_base (a b c w : Vec3) :
    det3 (c - b) (a - b) (w - b) = det3 (b - a) (c - a) (w - a) := by
  simp only [det3_def, PiLp.sub_apply]
  ring

private lemma det3_prod_pos_of_groupTwo {R : NaturalDevelopment} {δ₀₅ δ₁₄ δ₂₃ : ℝ}
    {f : Fin 6 → Vec3}
    (hf : ∀ i j : Fin 6, dist (f i) (f j) = devDist R δ₀₅ δ₁₄ δ₂₃ i j)
    (hg2 : GroupTwoConditions R δ₀₅ δ₁₄ δ₂₃)
    {i₀ i₁ i₂ : Fin 6} (hface : isOctFace i₀ i₁ i₂) :
    0 < det3 (f i₁ - f i₀) (f i₂ - f i₀) (f (opp i₂) - f i₀) *
        det3 (f i₁ - f i₀) (f i₂ - f i₀) (f (opp i₁) - f i₀) := by
  have hgt := (groupTwoConditions_iff_forall_ordered R δ₀₅ δ₁₄ δ₂₃).mp hg2 i₀ i₁ i₂ hface
  rw [gt_iff_lt, cayleyMengerDetZeroPair_comp_of_isometry hf ![i₀, i₁, i₂, opp i₂, opp i₁],
    cayleyMengerDet_comp_of_isometry hf ![i₀, i₁, i₂], ← hf (opp i₂) (opp i₁)] at hgt
  have hcomp3 : f ∘ (![i₀, i₁, i₂] : Fin 3 → Fin 6) = ![f i₀, f i₁, f i₂] := by
    ext m; fin_cases m <;> rfl
  have hcomp5 : f ∘ (![i₀, i₁, i₂, opp i₂, opp i₁] : Fin 5 → Fin 6) =
      ![f i₀, f i₁, f i₂, f (opp i₂), f (opp i₁)] := by
    ext m; fin_cases m <;> rfl
  rw [hcomp3, hcomp5] at hgt
  have hadd := cayleyMengerDetZeroPair_add_eq (f i₀) (f i₁) (f i₂) (f (opp i₂)) (f (opp i₁))
  have hmul_pos : 0 < (16 * dist (f (opp i₂)) (f (opp i₁)) ^ 2) *
      (det3 (f i₁ - f i₀) (f i₂ - f i₀) (f (opp i₂) - f i₀) *
        det3 (f i₁ - f i₀) (f i₂ - f i₀) (f (opp i₁) - f i₀)) := by
    linarith
  exact pos_of_mul_pos_right hmul_pos (by positivity)

/-- Any isometric realization `f : Fin 6 → Vec3` of `(Fin 6, devDist R δ₀₅ δ₁₄ δ₂₃)` satisfying
`GroupTwoConditions` is a convex octahedron in `ℝ³`. -/
theorem isConvexOctahedron_of_groupTwo {R : NaturalDevelopment} {δ₀₅ δ₁₄ δ₂₃ : ℝ}
    {f : Fin 6 → Vec3}
    (hf : ∀ i j : Fin 6, dist (f i) (f j) = devDist R δ₀₅ δ₁₄ δ₂₃ i j)
    (hg2 : GroupTwoConditions R δ₀₅ δ₁₄ δ₂₃) :
    IsConvexOctahedron f := by
  rw [isConvexOctahedron_iff]
  intro i₀ i₁ i₂ hface
  dsimp only
  have h21 := det3_prod_pos_of_groupTwo hf hg2 hface
  have h02 := det3_prod_pos_of_groupTwo hf hg2 hface.perm123
  rw [det3_cycle_base (f i₀) (f i₁) (f i₂) (f (opp i₀)),
    det3_cycle_base (f i₀) (f i₁) (f i₂) (f (opp i₂))] at h02
  set d₀ := det3 (f i₁ - f i₀) (f i₂ - f i₀) (f (opp i₀) - f i₀)
  set d₁ := det3 (f i₁ - f i₀) (f i₂ - f i₀) (f (opp i₁) - f i₀)
  set d₂ := det3 (f i₁ - f i₀) (f i₂ - f i₀) (f (opp i₂) - f i₀)
  rcases lt_trichotomy d₂ 0 with hd2_neg | hd2_zero | hd2_pos
  · exact Or.inr ⟨by nlinarith, by nlinarith, hd2_neg⟩
  · rw [hd2_zero, zero_mul] at h21
    exact absurd h21 (lt_irrefl 0)
  · exact Or.inl ⟨by nlinarith, by nlinarith, hd2_pos⟩

/-! ### 2. Necessary and sufficient characterization of labeled affine equivalence -/

private lemma cayleyMengerDet_four_eq_eight_mul_det3_sq (p₀ p₁ p₂ p₃ : Vec3) :
    cayleyMengerDet dist ![p₀, p₁, p₂, p₃] =
      8 * det3 (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) ^ 2 := by
  rw [cayleyMengerDet_eq_gramDet]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    (![p₁ - p₀, p₂ - p₀, p₃ - p₀] i) j
  have hM_det : M.det = det3 (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) := by
    rw [Matrix.det_fin_three, det3_def]
    have h0 : ![p₁ - p₀, p₂ - p₀, p₃ - p₀] 0 = p₁ - p₀ := rfl
    have h1 : ![p₁ - p₀, p₂ - p₀, p₃ - p₀] 1 = p₂ - p₀ := rfl
    have h2 : ![p₁ - p₀, p₂ - p₀, p₃ - p₀] 2 = p₃ - p₀ := rfl
    simp only [M, Matrix.of_apply, h0, h1, h2]
    ring
  have hMMt : M * Mᵀ = gramMatrix ![p₀, p₁, p₂, p₃] := by
    have hv (k : Fin 3) :
        ![p₁ - p₀, p₂ - p₀, p₃ - p₀] k = ![p₀, p₁, p₂, p₃] k.succ - ![p₀, p₁, p₂, p₃] 0 := by
      fin_cases k <;> rfl
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply, gramMatrix_apply,
      PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, hv]
    ring
  rw [← hMMt, Matrix.det_mul, Matrix.det_transpose, hM_det]
  ring

private lemma affineEquiv_det3_sub (A : Vec3 ≃ᵃ[ℝ] Vec3) (a b c d : Vec3) :
    det3 (A b - A a) (A c - A a) (A d - A a) =
      LinearMap.det A.linear.toLinearMap * det3 (b - a) (c - a) (d - a) := by
  have hsub (p q : Vec3) : A p - A q = A.linear (p - q) := by
    have hp : A p = A ((p - q) +ᵥ q) := by simp
    rw [hp, AffineEquiv.map_vadd, vadd_eq_add, add_sub_cancel_right]
  rw [hsub b a, hsub c a, hsub d a]
  exact det3_affineEquiv_linear A (b - a) (c - a) (d - a)

private lemma det3_add_right (u v x y : Vec3) :
    det3 u v (x + y) = det3 u v x + det3 u v y := by
  simp only [det3_def, PiLp.add_apply]
  ring

private lemma det3_sub_right (u v x y : Vec3) :
    det3 u v (x - y) = det3 u v x - det3 u v y := by
  simp only [det3_def, PiLp.sub_apply]
  ring

private lemma det3_smul_right (u v : Vec3) (c : ℝ) (x : Vec3) :
    det3 u v (c • x) = c * det3 u v x := by
  simp only [det3_def, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma det3_cramer_four_vec (u₁ u₂ u₃ u₄ : Vec3) :
    det3 u₂ u₃ u₄ • u₁ - det3 u₁ u₃ u₄ • u₂ +
      det3 u₁ u₂ u₄ • u₃ - det3 u₁ u₂ u₃ • u₄ = 0 := by
  ext i
  match i with
  | 0 =>
      simp only [det3_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul]
      ring
  | 1 =>
      simp only [det3_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul]
      ring
  | 2 =>
      simp only [det3_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul]
      ring

private lemma eq_of_sq_eq_of_mul_pos {a b c : ℝ} (hsq : a ^ 2 = b ^ 2)
    (ha : 0 < a * c) (hb : 0 < b * c) : a = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · rw [h] at ha
    linarith

private lemma eq_of_sq_eq_of_mul_neg {a b c : ℝ} (hsq : a ^ 2 = b ^ 2)
    (ha : a * c < 0) (hb : b * c < 0) : a = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · rw [h] at ha
    linarith

private lemma det3_opp_mul_neg_of_isConvexOctahedron {p : Fin 6 → Vec3}
    (hp : IsConvexOctahedron p) {v a b : Fin 6} (hf : isOctFace v a b) :
    det3 (p b - p v) (p (opp b) - p v) (p (opp a) - p v) *
      det3 (p b - p v) (p (opp b) - p v) (p a - p v) < 0 := by
  obtain ⟨α₁, α₂, α₃, α₄, hα₁, _, hα₃, _, hrel⟩ := vertex_four_ray_relation hp hf
  set u := p b - p v
  set u' := p (opp b) - p v
  have hdet := congr_arg (det3 u u') hrel
  rw [det3_add_right, det3_add_right, det3_smul_right, det3_smul_right, det3_smul_right,
    det3_smul_right, det3_self_mid, det3_self_right, mul_zero, mul_zero, add_zero] at hdet
  have hne : det3 u u' (p a - p v) ≠ 0 := by
    have hcyc : det3 u u' (p a - p v) = det3 (p a - p v) u u' := (det3_cycle _ _ _).symm
    rw [hcyc]
    exact hp.toIsOctahedron.adj_det3_ne_zero hf
  have hsq : 0 < det3 u u' (p a - p v) ^ 2 := sq_pos_of_ne_zero hne
  have hmul : α₃ * (det3 u u' (p (opp a) - p v) * det3 u u' (p a - p v)) =
      -(α₁ * det3 u u' (p a - p v) ^ 2) := by
    linear_combination det3 u u' (p a - p v) * hdet
  nlinarith [mul_pos hα₁ hsq]

private lemma det3_same_sign_of_convex {p : Fin 6 → Vec3} (hp : IsConvexOctahedron p)
    {i j k : Fin 6} (hf : isOctFace i j k) :
    0 < det3 (p j - p i) (p k - p i) (p (opp j) - p i) *
        det3 (p j - p i) (p k - p i) (p (opp k) - p i) := by
  rcases isConvexOctahedron_iff.mp hp i j k hf with ⟨_, hj, hk⟩ | ⟨_, hj, hk⟩
  · exact mul_pos hj hk
  · exact mul_pos_of_neg_of_neg hj hk

private lemma eq_opp_of_convex_det3_sq_eq {g f' : Fin 6 → Vec3}
    (hg : IsConvexOctahedron g) (hf' : IsConvexOctahedron f')
    (hsq : ∀ i₀ i₁ i₂ : Fin 6, isOctFace i₀ i₁ i₂ →
      det3 (g i₁ - g i₀) (g i₂ - g i₀) (g (opp i₂) - g i₀) ^ 2 =
        det3 (f' i₁ - f' i₀) (f' i₂ - f' i₀) (f' (opp i₂) - f' i₀) ^ 2)
    {v a b : Fin 6} (hf : isOctFace v a b)
    (hv : g v = f' v) (ha : g a = f' a) (hb : g b = f' b)
    (hob : g (opp b) = f' (opp b)) :
    g (opp a) = f' (opp a) := by
  set u₁ := f' a - f' v
  set u₂ := f' b - f' v
  set u₃ := f' (opp b) - f' v
  have h12 : det3 u₁ u₂ (g (opp a) - f' v) = det3 u₁ u₂ (f' (opp a) - f' v) := by
    have hsq1 := hsq v b a hf.perm23
    rw [hv, ha, hb, det3_swap₁₂ (f' a - f' v) (f' b - f' v),
      det3_swap₁₂ (f' a - f' v) (f' b - f' v), neg_sq, neg_sq] at hsq1
    have hsg := det3_same_sign_of_convex hg hf
    rw [hv, ha, hb, hob] at hsg
    exact eq_of_sq_eq_of_mul_pos hsq1 hsg (det3_same_sign_of_convex hf' hf)
  have h13 : det3 u₁ u₃ (g (opp a) - f' v) = det3 u₁ u₃ (f' (opp a) - f' v) := by
    have hsq2 := hsq v (opp b) a hf.opp_third.perm23
    rw [hv, ha, hob, det3_swap₁₂ (f' a - f' v) (f' (opp b) - f' v),
      det3_swap₁₂ (f' a - f' v) (f' (opp b) - f' v), neg_sq, neg_sq] at hsq2
    have hsg := det3_same_sign_of_convex hg hf.opp_third
    rw [opp_opp, hv, ha, hb, hob] at hsg
    have hsf' := det3_same_sign_of_convex hf' hf.opp_third
    rw [opp_opp] at hsf'
    exact eq_of_sq_eq_of_mul_pos hsq2 hsg hsf'
  have h23 : det3 u₂ u₃ (g (opp a) - f' v) = det3 u₂ u₃ (f' (opp a) - f' v) := by
    have hsq3 := hsq v (opp a) b hf.perm23.opp_third.perm23
    rw [hv, hb, hob, det3_cycle (g (opp a) - f' v) (f' b - f' v),
      det3_cycle (f' (opp a) - f' v) (f' b - f' v)] at hsq3
    have hsg := det3_opp_mul_neg_of_isConvexOctahedron hg hf
    rw [hv, ha, hb, hob] at hsg
    exact eq_of_sq_eq_of_mul_neg hsq3 hsg (det3_opp_mul_neg_of_isConvexOctahedron hf' hf)
  set w := g (opp a) - f' (opp a)
  have hw_eq : w = (g (opp a) - f' v) - (f' (opp a) - f' v) := by simp [w]
  have hw12 : det3 u₁ u₂ w = 0 := by rw [hw_eq, det3_sub_right, h12, sub_self]
  have hw13 : det3 u₁ u₃ w = 0 := by rw [hw_eq, det3_sub_right, h13, sub_self]
  have hw23 : det3 u₂ u₃ w = 0 := by rw [hw_eq, det3_sub_right, h23, sub_self]
  have hcram := det3_cramer_four_vec u₁ u₂ u₃ w
  rw [hw23, hw13, hw12, zero_smul, zero_smul, zero_smul, sub_zero, add_zero, zero_sub,
    neg_eq_zero] at hcram
  have hdet_ne : det3 u₁ u₂ u₃ ≠ 0 := hf'.toIsOctahedron.adj_det3_ne_zero hf
  exact sub_eq_zero.mp ((smul_eq_zero.mp hcram).resolve_left hdet_ne)

/-- Two convex octahedra `x` and `x'` in `ℝ³` with natural developments `R` and `R'` are labeled
affinely equivalent if and only if `NecessaryConditions R R'` holds. -/
theorem alexandrov_theorem_2_devs {x x' : Fin 6 → Vec3} {R R' : NaturalDevelopment}
    (hx : IsConvexOctahedron x) (hx' : IsConvexOctahedron x')
    (hR : IsNaturalDevelopmentOf R x) (hR' : IsNaturalDevelopmentOf R' x') :
    AffinelyEquivalentOctahedra x x' ↔ NecessaryConditions R R' := by
  refine ⟨necessaryConditions_of_affinelyEquivalent_devs hx hx' hR hR', fun hnec ↦ ?_⟩
  obtain ⟨δ₀₅, δ₁₄, δ₂₃, δ'₀₅, δ'₁₄, δ'₂₃, α, h05, h14, h23, h05', h14', h23', _,
    hg1, hg2, hg3, hg4, hg5⟩ := necessaryConditions_iff.mp hnec
  obtain ⟨f, hf⟩ := exists_embedding_of_groupOne h05 h14 h23 hg1
  obtain ⟨f', hf'⟩ :=
    exists_embedding_of_groupOne h05' h14' h23' (groupThreeConditions_iff.mp hg3)
  have hf_conv : IsConvexOctahedron f := isConvexOctahedron_of_groupTwo hf hg2
  have hf'_conv : IsConvexOctahedron f' :=
    isConvexOctahedron_of_groupTwo hf' (groupFourConditions_iff.mp hg4)
  have hf_aff : AffineIndependent ℝ ![f 0, f 1, f 2, f 3] :=
    (det3_ne_zero_iff_affineIndependent _ _ _ _).mp
      (hf_conv.toIsOctahedron.adj_det3_ne_zero (by decide : isOctFace 0 1 2))
  have hf'_aff : AffineIndependent ℝ ![f' 0, f' 1, f' 2, f' 3] :=
    (det3_ne_zero_iff_affineIndependent _ _ _ _).mp
      (hf'_conv.toIsOctahedron.adj_det3_ne_zero (by decide : isOctFace 0 1 2))
  obtain ⟨A, hA4⟩ := exists_affineEquiv_of_affineIndependent hf_aff hf'_aff
  let g : Fin 6 → Vec3 := fun i ↦ A (f i)
  have hg_aff : AffinelyEquivalentOctahedra f g :=
    affinelyEquivalentOctahedra_iff.mpr ⟨A, fun _ ↦ rfl⟩
  have hg_conv : IsConvexOctahedron g := hg_aff.isConvexOctahedron_iff.mp hf_conv
  have hg0 : g 0 = f' 0 := hA4 0
  have hg1_eq : g 1 = f' 1 := hA4 1
  have hg2_eq : g 2 = f' 2 := hA4 2
  have hg3_eq : g 3 = f' 3 := hA4 3
  have hg5_det3 : ∀ i₀ i₁ i₂ : Fin 6, isOctFace i₀ i₁ i₂ →
      det3 (f' i₁ - f' i₀) (f' i₂ - f' i₀) (f' (opp i₂) - f' i₀) ^ 2 =
        α * det3 (f i₁ - f i₀) (f i₂ - f i₀) (f (opp i₂) - f i₀) ^ 2 := by
    intro i₀ i₁ i₂ hface
    have hcm := (groupFiveConditions_iff_forall_face R R' δ₀₅ δ₁₄ δ₂₃ δ'₀₅ δ'₁₄ δ'₂₃ α).mp
      hg5 i₀ i₁ i₂ hface
    rw [cayleyMengerDet_comp_of_isometry hf' ![i₀, i₁, i₂, opp i₂],
      cayleyMengerDet_comp_of_isometry hf ![i₀, i₁, i₂, opp i₂]] at hcm
    have hcomp : f ∘ (![i₀, i₁, i₂, opp i₂] : Fin 4 → Fin 6) =
        ![f i₀, f i₁, f i₂, f (opp i₂)] := by ext m; fin_cases m <;> rfl
    have hcomp' : f' ∘ (![i₀, i₁, i₂, opp i₂] : Fin 4 → Fin 6) =
        ![f' i₀, f' i₁, f' i₂, f' (opp i₂)] := by ext m; fin_cases m <;> rfl
    rw [hcomp, hcomp', cayleyMengerDet_four_eq_eight_mul_det3_sq,
      cayleyMengerDet_four_eq_eight_mul_det3_sq] at hcm
    linarith
  have hdetA_sq : LinearMap.det A.linear.toLinearMap ^ 2 = α := by
    have h012 := hg5_det3 0 1 2 (by decide : isOctFace 0 1 2)
    have hopp2 : opp (2 : Fin 6) = 3 := by decide
    rw [hopp2, ← hg0, ← hg1_eq, ← hg2_eq, ← hg3_eq] at h012
    change det3 (A (f 1) - A (f 0)) (A (f 2) - A (f 0)) (A (f 3) - A (f 0)) ^ 2 =
      α * det3 (f 1 - f 0) (f 2 - f 0) (f 3 - f 0) ^ 2 at h012
    rw [affineEquiv_det3_sub, mul_pow] at h012
    have hne : det3 (f 1 - f 0) (f 2 - f 0) (f 3 - f 0) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (hf_conv.toIsOctahedron.adj_det3_ne_zero (by decide : isOctFace 0 1 2))
    exact mul_right_cancel₀ hne h012
  have hg_sq : ∀ i₀ i₁ i₂ : Fin 6, isOctFace i₀ i₁ i₂ →
      det3 (g i₁ - g i₀) (g i₂ - g i₀) (g (opp i₂) - g i₀) ^ 2 =
        det3 (f' i₁ - f' i₀) (f' i₂ - f' i₀) (f' (opp i₂) - f' i₀) ^ 2 := by
    intro i₀ i₁ i₂ hface
    change det3 (A (f i₁) - A (f i₀)) (A (f i₂) - A (f i₀)) (A (f (opp i₂)) - A (f i₀)) ^ 2 = _
    rw [affineEquiv_det3_sub, mul_pow, hdetA_sq, hg5_det3 i₀ i₁ i₂ hface]
  have hg4_eq : g 4 = f' 4 :=
    eq_opp_of_convex_det3_sq_eq hg_conv hf'_conv hg_sq
      (by decide : isOctFace 0 1 2) hg0 hg1_eq hg2_eq hg3_eq
  have hg5_eq : g 5 = f' 5 :=
    eq_opp_of_convex_det3_sq_eq hg_conv hf'_conv hg_sq
      (by decide : isOctFace 1 0 2) hg1_eq hg0 hg2_eq hg3_eq
  have hff' : AffinelyEquivalentOctahedra f f' := by
    rw [affinelyEquivalentOctahedra_iff]
    refine ⟨A, fun i ↦ ?_⟩
    fin_cases i
    · exact hg0
    · exact hg1_eq
    · exact hg2_eq
    · exact hg3_eq
    · exact hg4_eq
    · exact hg5_eq
  have hxf : AffinelyEquivalentOctahedra x f := by
    refine cauchy_rigidity_affinelyEquivalent hx hf_conv fun i j hij ↦ ?_
    rw [hf i j, devDist_edge _ _ _ _ hij, hR.edgeLength_eq hij]
  have hf'x' : AffinelyEquivalentOctahedra f' x' := by
    refine cauchy_rigidity_affinelyEquivalent hf'_conv hx' fun i j hij ↦ ?_
    rw [hf' i j, devDist_edge _ _ _ _ hij, hR'.edgeLength_eq hij]
  exact (hxf.trans hff').trans hf'x'

/-- Two convex octahedra `x` and `x'` in `ℝ³` are labeled affinely equivalent if and only if
their canonical natural developments satisfy `NecessaryConditions`. -/
theorem alexandrov_theorem_2 {x x' : Fin 6 → Vec3}
    (hx : IsConvexOctahedron x) (hx' : IsConvexOctahedron x') :
    AffinelyEquivalentOctahedra x x' ↔
      NecessaryConditions (naturalDevelopmentOf x hx.toIsOctahedron)
        (naturalDevelopmentOf x' hx'.toIsOctahedron) :=
  alexandrov_theorem_2_devs hx hx'
    (naturalDevelopmentOf_isNaturalDevelopmentOf x hx.toIsOctahedron)
    (naturalDevelopmentOf_isNaturalDevelopmentOf x' hx'.toIsOctahedron)

/-! ### 3. Combinatorial automorphisms and unlabeled surface affine equivalence -/

/-- A permutation `σ` of `Fin 6` is a combinatorial automorphism of the octahedron if it
preserves the edge relation `isOctEdge`. -/
def IsOctAutomorphism (σ : Equiv.Perm (Fin 6)) : Prop :=
  ∀ i j : Fin 6, isOctEdge (σ i) (σ j) ↔ isOctEdge i j

/-- Equational unfolding of `IsOctAutomorphism`. -/
theorem isOctAutomorphism_def (σ : Equiv.Perm (Fin 6)) :
    IsOctAutomorphism σ = (∀ i j : Fin 6, isOctEdge (σ i) (σ j) ↔ isOctEdge i j) := by rfl

/-- Logical characterization of `IsOctAutomorphism`. -/
theorem isOctAutomorphism_iff {σ : Equiv.Perm (Fin 6)} :
    IsOctAutomorphism σ ↔ ∀ i j : Fin 6, isOctEdge (σ i) (σ j) ↔ isOctEdge i j := by rfl

/-- Decidability of `IsOctAutomorphism` on `Equiv.Perm (Fin 6)`. -/
instance instDecidableIsOctAutomorphism (σ : Equiv.Perm (Fin 6)) :
    Decidable (IsOctAutomorphism σ) :=
  inferInstanceAs (Decidable (∀ i j : Fin 6, isOctEdge (σ i) (σ j) ↔ isOctEdge i j))

/-- A permutation of `Fin 6` is a combinatorial automorphism of the octahedron if and only if
it commutes with the opposite-vertex involution `opp`. -/
theorem isOctAutomorphism_iff_opp {σ : Equiv.Perm (Fin 6)} :
    IsOctAutomorphism σ ↔ ∀ i : Fin 6, σ (opp i) = opp (σ i) := by
  rw [isOctAutomorphism_iff]
  constructor
  · intro h i
    have hnot : ¬isOctEdge (σ i) (σ (opp i)) := fun he ↦ isOctEdge_opp i ((h i (opp i)).mp he)
    have hne : σ i ≠ σ (opp i) := fun heq ↦ self_ne_opp i (σ.injective heq)
    exact (isOctDiagonal_iff (σ i) (σ (opp i))).mp
      ((isOctDiagonal_iff_ne_and_not_edge _ _).mpr ⟨hne, hnot⟩)
  · intro h i j
    rw [isOctEdge_iff, isOctEdge_iff, ← h i, σ.injective.ne_iff, σ.injective.ne_iff]

/-- Every combinatorial automorphism commutes with `opp`. -/
theorem IsOctAutomorphism.opp_comm {σ : Equiv.Perm (Fin 6)} (hσ : IsOctAutomorphism σ)
    (i : Fin 6) : σ (opp i) = opp (σ i) :=
  isOctAutomorphism_iff_opp.mp hσ i

/-- Every combinatorial automorphism preserves the face relation `isOctFace`. -/
theorem IsOctAutomorphism.face_iff {σ : Equiv.Perm (Fin 6)} (hσ : IsOctAutomorphism σ)
    (i j k : Fin 6) : isOctFace (σ i) (σ j) (σ k) ↔ isOctFace i j k := by
  rw [isOctFace_iff, isOctFace_iff, isOctAutomorphism_iff.mp hσ,
    isOctAutomorphism_iff.mp hσ, isOctAutomorphism_iff.mp hσ]

/-- The inverse of a combinatorial automorphism is a combinatorial automorphism. -/
theorem IsOctAutomorphism.symm {σ : Equiv.Perm (Fin 6)} (hσ : IsOctAutomorphism σ) :
    IsOctAutomorphism σ.symm := by
  rw [isOctAutomorphism_iff_opp]
  intro i
  apply σ.injective
  rw [σ.apply_symm_apply, hσ.opp_comm, σ.apply_symm_apply]

/-- Relabeling a convex octahedron by a combinatorial automorphism preserves convexity. -/
theorem IsOctAutomorphism.isConvexOctahedron {σ : Equiv.Perm (Fin 6)}
    (hσ : IsOctAutomorphism σ) {x : Fin 6 → Vec3} (hx : IsConvexOctahedron x) :
    IsConvexOctahedron (x ∘ σ) := by
  rw [isConvexOctahedron_iff] at hx ⊢
  intro i j k hf
  dsimp only [Function.comp_apply]
  rw [hσ.opp_comm i, hσ.opp_comm j, hσ.opp_comm k]
  exact hx (σ i) (σ j) (σ k) ((hσ.face_iff i j k).mpr hf)

/-- Relabeling a natural development `R` along a combinatorial automorphism `σ` of the
octahedron. -/
def NaturalDevelopment.reindex (R : NaturalDevelopment) (σ : Equiv.Perm (Fin 6))
    (hσ : IsOctAutomorphism σ) : NaturalDevelopment where
  faceTriangle i j k h := R.faceTriangle (σ i) (σ j) (σ k) ((hσ.face_iff i j k).mpr h)
  nondegenerate i j k h := R.nondegenerate (σ i) (σ j) (σ k) ((hσ.face_iff i j k).mpr h)
  perm12_congruent i j k h := R.perm12_congruent (σ i) (σ j) (σ k) ((hσ.face_iff i j k).mpr h)
  perm23_congruent i j k h := R.perm23_congruent (σ i) (σ j) (σ k) ((hσ.face_iff i j k).mpr h)
  gluing_edge i j k h := by
    have htr : ∀ (m : Fin 6) (hm : isOctFace (σ i) (σ j) m), m = opp (σ k) →
        R.faceTriangle (σ i) (σ j) m hm =
          R.faceTriangle (σ i) (σ j) (opp (σ k)) ((hσ.face_iff i j k).mpr h).opp_third := by
      rintro _ _ rfl
      rfl
    rw [htr _ _ (hσ.opp_comm k)]
    exact R.gluing_edge (σ i) (σ j) (σ k) ((hσ.face_iff i j k).mpr h)

/-- Equational application of `NaturalDevelopment.reindex` on face triangles. -/
theorem NaturalDevelopment.reindex_faceTriangle (R : NaturalDevelopment)
    (σ : Equiv.Perm (Fin 6)) (hσ : IsOctAutomorphism σ) (i j k : Fin 6)
    (h : isOctFace i j k) :
    (R.reindex σ hσ).faceTriangle i j k h =
      R.faceTriangle (σ i) (σ j) (σ k) ((hσ.face_iff i j k).mpr h) := by rfl

/-- If `R` is a natural development of `x`, then `R.reindex σ hσ` is a natural development of
`x ∘ σ`. -/
theorem IsNaturalDevelopmentOf.reindex {R : NaturalDevelopment} {x : Fin 6 → Vec3}
    (hR : IsNaturalDevelopmentOf R x) {σ : Equiv.Perm (Fin 6)} (hσ : IsOctAutomorphism σ) :
    IsNaturalDevelopmentOf (R.reindex σ hσ) (x ∘ σ) := by
  rw [isNaturalDevelopmentOf_iff] at hR ⊢
  intro i j k hf
  rw [NaturalDevelopment.reindex_faceTriangle]
  exact hR (σ i) (σ j) (σ k) ((hσ.face_iff i j k).mpr hf)

private lemma exists_octFaces_set {a b c : Fin 6} (hf : isOctFace a b c) :
    ∃ f ∈ octFaces, ({a, b, c} : Set (Fin 6)) = {f.1, f.2.1, f.2.2} := by
  have hmk : ∀ u v w : Fin 6, u < v → v < w → isOctFace u v w →
      (u, v, w) ∈ octFaces := fun u v w huv hvw hface ↦ by
    rw [octFaces_def, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, huv, hvw, hface⟩
  have hab : a ≠ b := ((isOctEdge_iff a b).mp ((isOctFace_iff _ _ _).mp hf).1).1
  have hbc : b ≠ c := ((isOctEdge_iff b c).mp ((isOctFace_iff _ _ _).mp hf).2.1).1
  have hac : a ≠ c := ((isOctEdge_iff a c).mp ((isOctFace_iff _ _ _).mp hf).2.2).1
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases lt_or_gt_of_ne hac with h3 | h3
  · exact ⟨(a, b, c), hmk a b c h1 h2 hf, rfl⟩
  · exact absurd (lt_trans h1 h2) (lt_asymm h3)
  · exact ⟨(a, c, b), hmk a c b h3 h2 hf.perm23, by ext m; simp [or_comm]⟩
  · exact ⟨(c, a, b), hmk c a b h3 h1 hf.perm123.perm123, by ext m; simp [or_left_comm, or_comm]⟩
  · exact ⟨(b, a, c), hmk b a c h1 h3 hf.perm12, by ext m; simp [or_left_comm]⟩
  · exact ⟨(b, c, a), hmk b c a h2 h3 hf.perm123, by ext m; simp [or_left_comm, or_comm]⟩
  · exact absurd (lt_trans h3 h2) (lt_asymm h1)
  · exact ⟨(c, b, a), hmk c b a h2 h1 hf.perm23.perm12.perm23,
      by ext m; simp [or_left_comm, or_comm]⟩

private lemma octahedronSurface_comp_automorphism (x : Fin 6 → Vec3)
    {σ : Equiv.Perm (Fin 6)} (hσ : IsOctAutomorphism σ) :
    octahedronSurface (x ∘ σ) = octahedronSurface x := by
  have hsub : ∀ (y : Fin 6 → Vec3) (τ : Equiv.Perm (Fin 6)), IsOctAutomorphism τ →
      octahedronSurface (y ∘ τ) ⊆ octahedronSurface y := by
    intro y τ hτ z hz
    rw [octahedronSurface_def, Set.mem_iUnion₂] at hz ⊢
    obtain ⟨⟨i, j, k⟩, hf_mem, hz_hull⟩ := hz
    rw [octFaces_def, Finset.mem_filter] at hf_mem
    obtain ⟨f', hf'_mem, hset⟩ :=
      exists_octFaces_set ((hτ.face_iff i j k).mpr hf_mem.2.2.2)
    refine ⟨f', hf'_mem, ?_⟩
    have himg : ({y (τ i), y (τ j), y (τ k)} : Set Vec3) = {y f'.1, y f'.2.1, y f'.2.2} := by
      have := congr_arg (Set.image y) hset
      simpa only [Set.image_insert_eq, Set.image_singleton] using this
    simpa only [Function.comp_apply, himg] using hz_hull
  refine Set.Subset.antisymm (hsub x σ hσ) ?_
  have hinv : (x ∘ σ) ∘ σ.symm = x := by ext i; simp
  have hsub2 := hsub (x ∘ σ) σ.symm hσ.symm
  rwa [hinv] at hsub2

private lemma convexHull_octahedronSurface (x : Fin 6 → Vec3) :
    convexHull ℝ (octahedronSurface x) = convexHull ℝ (Set.range x) := by
  have hrange : Set.range x ⊆ octahedronSurface x := by
    rintro _ ⟨i, rfl⟩
    have hex : ∃ f ∈ octFaces, i = f.1 ∨ i = f.2.1 ∨ i = f.2.2 := by
      fin_cases i
      · exact ⟨(0, 1, 2), by decide, Or.inl rfl⟩
      · exact ⟨(0, 1, 2), by decide, Or.inr (Or.inl rfl)⟩
      · exact ⟨(0, 1, 2), by decide, Or.inr (Or.inr rfl)⟩
      · exact ⟨(0, 1, 3), by decide, Or.inr (Or.inr rfl)⟩
      · exact ⟨(0, 2, 4), by decide, Or.inr (Or.inr rfl)⟩
      · exact ⟨(1, 2, 5), by decide, Or.inr (Or.inr rfl)⟩
    obtain ⟨f, hf_mem, hi⟩ := hex
    rw [octahedronSurface_def, Set.mem_iUnion₂]
    refine ⟨f, hf_mem, subset_convexHull ℝ _ ?_⟩
    rcases hi with rfl | rfl | rfl <;> simp
  have hsurf : octahedronSurface x ⊆ convexHull ℝ (Set.range x) := by
    intro z hz
    rw [octahedronSurface_def, Set.mem_iUnion₂] at hz
    obtain ⟨f, _, hz_hull⟩ := hz
    refine convexHull_mono (by rintro _ (rfl | rfl | rfl) <;> exact Set.mem_range_self _) hz_hull
  exact Set.Subset.antisymm (convexHull_min hsurf (convex_convexHull ℝ _))
    (convexHull_mono hrange)

private lemma injective_of_isConvexOctahedron {p : Fin 6 → Vec3} (hp : IsConvexOctahedron p) :
    Function.Injective p := by
  intro i j hij
  by_contra hne
  by_cases hedge : isOctEdge i j
  · obtain ⟨k, hf⟩ := hedge.exists_face
    have h01 := (hp.toIsOctahedron.face_affineIndependent hf).injective.ne
      (by decide : (0 : Fin 3) ≠ 1)
    exact h01 hij
  · have hopp : j = opp i :=
      (isOctDiagonal_iff i j).mp ((isOctDiagonal_iff_ne_and_not_edge i j).mpr ⟨hne, hedge⟩)
    have hex_edge : ∃ a : Fin 6, isOctEdge i a := by fin_cases i <;> decide
    obtain ⟨a, hia⟩ := hex_edge
    obtain ⟨b, hfab⟩ := hia.exists_face
    have hdet := hp.toIsOctahedron.adj_det3_ne_zero hfab.perm123
    rw [← hopp, hij, det3_self_right] at hdet
    exact hdet rfl

private def det3_linearMap (u v : Vec3) : Vec3 →ₗ[ℝ] ℝ :=
  { toFun := fun w ↦ det3 u v w
    map_add' := det3_add_right u v
    map_smul' := fun c w ↦ by simpa [RingHom.id_apply] using det3_smul_right u v c w }

private lemma face_strict_functional {p : Fin 6 → Vec3} (hp : IsConvexOctahedron p)
    {i j k : Fin 6} (hf : isOctFace i j k) :
    ∃ L : Vec3 →ₗ[ℝ] ℝ,
      L (p j) = L (p i) ∧ L (p k) = L (p i) ∧
      L (p (opp i)) < L (p i) ∧ L (p (opp j)) < L (p i) ∧ L (p (opp k)) < L (p i) := by
  let φ : Vec3 →ₗ[ℝ] ℝ := det3_linearMap (p j - p i) (p k - p i)
  have hφ_apply (w : Vec3) : φ w = det3 (p j - p i) (p k - p i) w := rfl
  have hφj : φ (p j) = φ (p i) := by
    rw [← sub_eq_zero, ← map_sub, hφ_apply]
    exact det3_self_mid _ _
  have hφk : φ (p k) = φ (p i) := by
    rw [← sub_eq_zero, ← map_sub, hφ_apply]
    exact det3_self_right _ _
  rcases isConvexOctahedron_iff.mp hp i j k hf with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
  · refine ⟨-φ, by simp [hφj], by simp [hφk], ?_, ?_, ?_⟩
    · have h : 0 < φ (p (opp i)) - φ (p i) := by rw [← map_sub, hφ_apply]; exact hi
      simp only [LinearMap.neg_apply]; linarith
    · have h : 0 < φ (p (opp j)) - φ (p i) := by rw [← map_sub, hφ_apply]; exact hj
      simp only [LinearMap.neg_apply]; linarith
    · have h : 0 < φ (p (opp k)) - φ (p i) := by rw [← map_sub, hφ_apply]; exact hk
      simp only [LinearMap.neg_apply]; linarith
  · refine ⟨φ, hφj, hφk, ?_, ?_, ?_⟩
    · have h : φ (p (opp i)) - φ (p i) < 0 := by rw [← map_sub, hφ_apply]; exact hi
      linarith
    · have h : φ (p (opp j)) - φ (p i) < 0 := by rw [← map_sub, hφ_apply]; exact hj
      linarith
    · have h : φ (p (opp k)) - φ (p i) < 0 := by rw [← map_sub, hφ_apply]; exact hk
      linarith

private lemma extremePoints_convexHull_eq_range {p : Fin 6 → Vec3}
    (hp : IsConvexOctahedron p) :
    (convexHull ℝ (Set.range p)).extremePoints ℝ = Set.range p := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨i, rfl⟩
  have hex_edge : ∃ j : Fin 6, isOctEdge i j := by fin_cases i <;> decide
  obtain ⟨j, hij⟩ := hex_edge
  obtain ⟨k, hf1⟩ := hij.exists_face
  have hf2 : isOctFace i (opp j) (opp k) := hf1.perm23.opp_third.perm23.opp_third
  obtain ⟨L₁, hL₁j, hL₁k, hL₁oi, hL₁oj, hL₁ok⟩ := face_strict_functional hp hf1
  obtain ⟨L₂, hL₂oj, hL₂ok, hL₂oi, hL₂j, hL₂k⟩ := face_strict_functional hp hf2
  rw [opp_opp] at hL₂j hL₂k
  let L : Vec3 →ₗ[ℝ] ℝ := L₁ + L₂
  have hL_strict : ∀ m : Fin 6, m ≠ i → L (p m) < L (p i) := by
    intro m hm
    have hm_mem : m ∈ ({i, j, k} : Finset (Fin 6)) ∪ {opp i, opp j, opp k} := by
      rw [← (hf1.univ_eq_union_opp).1]; exact Finset.mem_univ m
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm_mem
    simp only [L, LinearMap.add_apply]
    rcases hm_mem with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    · exact absurd rfl hm
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  have hL_le : ∀ w ∈ convexHull ℝ (Set.range p), L w ≤ L (p i) := by
    intro w hw
    have hsub : Set.range p ⊆ {z | L z ≤ L (p i)} := by
      rintro _ ⟨m, rfl⟩
      change L (p m) ≤ L (p i)
      by_cases hm : m = i
      · subst hm; exact le_rfl
      · exact (hL_strict m hm).le
    exact convexHull_min hsub ((convex_Iic (L (p i))).linear_preimage L) hw
  have hL_eq : ∀ w ∈ convexHull ℝ (Set.range p), L w = L (p i) → w = p i := by
    intro w hw hLw
    rw [convexHull_range_eq_exists_affineCombination] at hw
    obtain ⟨s, c, hc_nonneg, hc_sum, hc_comb⟩ := hw
    rw [Finset.affineCombination_eq_linear_combination s p c hc_sum] at hc_comb
    have hsum_zero : ∑ m ∈ s, c m * (L (p i) - L (p m)) = 0 := by
      have h1 : ∑ m ∈ s, c m * L (p m) = L w := by
        rw [← hc_comb, map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [map_smul, smul_eq_mul]
      calc ∑ m ∈ s, c m * (L (p i) - L (p m))
          = (∑ m ∈ s, c m) * L (p i) - ∑ m ∈ s, c m * L (p m) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ = L (p i) - L w := by rw [hc_sum, one_mul, h1]
        _ = 0 := by linarith
    have hterm_nonneg : ∀ m ∈ s, 0 ≤ c m * (L (p i) - L (p m)) := by
      intro m hm
      by_cases hmi : m = i
      · subst hmi; simp
      · exact mul_nonneg (hc_nonneg m hm) (sub_nonneg.mpr (hL_strict m hmi).le)
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
    have hc_other : ∀ m ∈ s, m ≠ i → c m = 0 := by
      intro m hm hmi
      have hpos : 0 < L (p i) - L (p m) := sub_pos.mpr (hL_strict m hmi)
      exact (mul_eq_zero.mp (hterm_zero m hm)).resolve_right hpos.ne'
    have hi_mem : i ∈ s := by
      by_contra hni
      have h0 : ∑ m ∈ s, c m = 0 :=
        Finset.sum_eq_zero fun m hm ↦ hc_other m hm (fun h ↦ hni (h ▸ hm))
      linarith
    have hci : c i = 1 := by
      rw [← hc_sum, Finset.sum_eq_single i (fun m hm hmi ↦ hc_other m hm hmi)
        (fun h ↦ absurd hi_mem h)]
    rw [← hc_comb, Finset.sum_eq_single i
      (fun m hm hmi ↦ by rw [hc_other m hm hmi, zero_smul])
      (fun h ↦ absurd hi_mem h), hci, one_smul]
  rw [mem_extremePoints]
  refine ⟨subset_convexHull ℝ _ (Set.mem_range_self i), fun u hu v hv hseg ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, huv⟩ := hseg
  have hLu : L u ≤ L (p i) := hL_le u hu
  have hLv : L v ≤ L (p i) := hL_le v hv
  have hLcomb : a * L u + b * L v = L (p i) := by
    have := congr_arg L huv
    simpa [map_add, map_smul, smul_eq_mul] using this
  have h3 : (a + b) * L (p i) = L (p i) := by rw [hab, one_mul]
  have hLu_eq : L u = L (p i) := by
    by_contra hne
    have h1 : a * L u < a * L (p i) := mul_lt_mul_of_pos_left (lt_of_le_of_ne hLu hne) ha
    have h2 : b * L v ≤ b * L (p i) := mul_le_mul_of_nonneg_left hLv hb.le
    linarith
  have hLv_eq : L v = L (p i) := by
    by_contra hne
    have h1 : a * L u ≤ a * L (p i) := mul_le_mul_of_nonneg_left hLu ha.le
    have h2 : b * L v < b * L (p i) := mul_lt_mul_of_pos_left (lt_of_le_of_ne hLv hne) hb
    linarith
  exact ⟨hL_eq u hu hLu_eq, hL_eq v hv hLv_eq⟩

private lemma affineEquiv_image_extremePoints (A : Vec3 ≃ᵃ[ℝ] Vec3) (s : Set Vec3) :
    A '' s.extremePoints ℝ = (A '' s).extremePoints ℝ := by
  ext b
  obtain ⟨a, rfl⟩ := A.surjective b
  have hseg (u v : Vec3) : A '' openSegment ℝ u v = openSegment ℝ (A u) (A v) :=
    image_openSegment ℝ (A : Vec3 →ᵃ[ℝ] Vec3) u v
  rw [A.injective.mem_set_image, mem_extremePoints, mem_extremePoints]
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨⟨a, ha, rfl⟩, fun u' hu' v' hv' hmem ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := hu'
    obtain ⟨v, hv, rfl⟩ := hv'
    rw [← hseg, A.injective.mem_set_image] at hmem
    obtain ⟨rfl, rfl⟩ := h u hu v hv hmem
    exact ⟨rfl, rfl⟩
  · rintro ⟨ha', h⟩
    have ha : a ∈ s := A.injective.mem_set_image.mp ha'
    refine ⟨ha, fun u hu v hv hmem ↦ ?_⟩
    have hmem' : A a ∈ openSegment ℝ (A u) (A v) := by
      rw [← hseg, A.injective.mem_set_image]; exact hmem
    obtain ⟨h1, h2⟩ := h (A u) ⟨u, hu, rfl⟩ (A v) ⟨v, hv, rfl⟩ hmem'
    exact ⟨A.injective h1, A.injective h2⟩

private lemma affineEquiv_map_midpoint (A : Vec3 ≃ᵃ[ℝ] Vec3) (u v : Vec3) :
    A ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) = (1 / 2 : ℝ) • A u + (1 / 2 : ℝ) • A v := by
  have hsub (p q : Vec3) : A p - A q = A.linear (p - q) := by
    have hp : A p = A ((p - q) +ᵥ q) := by simp
    rw [hp, AffineEquiv.map_vadd, vadd_eq_add, add_sub_cancel_right]
  have h1 : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = ((1 / 2 : ℝ) • (u - v)) +ᵥ v := by
    rw [vadd_eq_add, smul_sub]
    module
  rw [h1, AffineEquiv.map_vadd, vadd_eq_add, map_smul, ← hsub u v, smul_sub]
  module

private lemma edge_midpoint_mem_octahedronSurface (p : Fin 6 → Vec3) {a b : Fin 6}
    (hab : isOctEdge a b) :
    (1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p b ∈ octahedronSurface p := by
  obtain ⟨c, hf⟩ := hab.exists_face
  obtain ⟨f, hf_mem, hset⟩ := exists_octFaces_set hf
  rw [octahedronSurface_def, Set.mem_iUnion₂]
  refine ⟨f, hf_mem, ?_⟩
  have hmem : ∀ m ∈ ({a, b, c} : Set (Fin 6)), p m ∈ ({p f.1, p f.2.1, p f.2.2} : Set Vec3) := by
    intro m hm
    rw [hset] at hm
    rcases hm with rfl | rfl | rfl <;> simp
  have hpa : p a ∈ convexHull ℝ ({p f.1, p f.2.1, p f.2.2} : Set Vec3) :=
    subset_convexHull ℝ _ (hmem a (by simp))
  have hpb : p b ∈ convexHull ℝ ({p f.1, p f.2.1, p f.2.2} : Set Vec3) :=
    subset_convexHull ℝ _ (hmem b (by simp))
  exact (convex_convexHull ℝ _) hpa hpb (by norm_num) (by norm_num) (by norm_num)

private lemma diag_midpoint_not_mem_octahedronSurface {p : Fin 6 → Vec3}
    (hp : IsConvexOctahedron p) (a : Fin 6) :
    (1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p (opp a) ∉ octahedronSurface p := by
  intro hz
  rw [octahedronSurface_def, Set.mem_iUnion₂] at hz
  obtain ⟨⟨i, j, k⟩, hf_mem, hz_hull⟩ := hz
  rw [octFaces_def, Finset.mem_filter] at hf_mem
  have hf : isOctFace i j k := hf_mem.2.2.2
  let L : Vec3 →ₗ[ℝ] ℝ := det3_linearMap (p j - p i) (p k - p i)
  have hL_face : ({p i, p j, p k} : Set Vec3) ⊆ {w | L w = L (p i)} := by
    rintro w (rfl | rfl | rfl)
    · rfl
    · rw [Set.mem_ofPred_eq, ← sub_eq_zero, ← map_sub]; exact det3_self_mid _ _
    · rw [Set.mem_ofPred_eq, ← sub_eq_zero, ← map_sub]; exact det3_self_right _ _
  have hLz : L ((1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p (opp a)) = L (p i) :=
    convexHull_min hL_face ((convex_singleton (L (p i))).linear_preimage L) hz_hull
  have hsum : (L (p a) - L (p i)) + (L (p (opp a)) - L (p i)) = 0 := by
    simp only [map_add, map_smul, smul_eq_mul] at hLz
    linarith
  have hsub_eq (m : Fin 6) : L (p m) - L (p i) = det3 (p j - p i) (p k - p i) (p m - p i) := by
    rw [← map_sub]; rfl
  have hzero_on : ∀ m ∈ ({i, j, k} : Finset (Fin 6)), L (p m) - L (p i) = 0 := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · simp
    · exact sub_eq_zero.mpr (hL_face (by simp))
    · exact sub_eq_zero.mpr (hL_face (by simp))
  have hne_on : ∀ m ∈ ({opp i, opp j, opp k} : Finset (Fin 6)), L (p m) - L (p i) ≠ 0 := by
    intro m hm
    rw [hsub_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases isConvexOctahedron_iff.mp hp i j k hf with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ <;>
      rcases hm with rfl | rfl | rfl
    · exact hi.ne'
    · exact hj.ne'
    · exact hk.ne'
    · exact hi.ne
    · exact hj.ne
    · exact hk.ne
  have ha_mem : a ∈ ({i, j, k} : Finset (Fin 6)) ∪ {opp i, opp j, opp k} := by
    rw [← (hf.univ_eq_union_opp).1]; exact Finset.mem_univ a
  rcases Finset.mem_union.mp ha_mem with ha_face | ha_opp
  · have hoa_opp : opp a ∈ ({opp i, opp j, opp k} : Finset (Fin 6)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_face ⊢
      rcases ha_face with rfl | rfl | rfl <;> simp
    rw [hzero_on a ha_face, zero_add] at hsum
    exact hne_on (opp a) hoa_opp hsum
  · have hoa_face : opp a ∈ ({i, j, k} : Finset (Fin 6)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_opp ⊢
      rcases ha_opp with rfl | rfl | rfl <;> simp
    rw [hzero_on (opp a) hoa_face, add_zero] at hsum
    exact hne_on a ha_opp hsum

/-- Two convex octahedra in `ℝ³` have affinely equivalent polyhedral surfaces if and only if
they are labeled affinely equivalent up to a combinatorial octahedron automorphism. -/
theorem affinelyEquivalentOctahedraSurface_iff_exists_automorphism {x x' : Fin 6 → Vec3}
    (hx : IsConvexOctahedron x) (hx' : IsConvexOctahedron x') :
    AffinelyEquivalentOctahedraSurface x x' ↔
      ∃ σ : Equiv.Perm (Fin 6), IsOctAutomorphism σ ∧ AffinelyEquivalentOctahedra (x ∘ σ) x' := by
  constructor
  · intro hsurf
    rw [affinelyEquivalentOctahedraSurface_def] at hsurf
    obtain ⟨A, hAsurf⟩ := hsurf
    have hAhull : A '' convexHull ℝ (Set.range x) = convexHull ℝ (Set.range x') := by
      rw [← convexHull_octahedronSurface x, ← convexHull_octahedronSurface x', ← hAsurf]
      exact AffineMap.image_convexHull (A : Vec3 →ᵃ[ℝ] Vec3) (octahedronSurface x)
    have hArange : A '' Set.range x = Set.range x' := by
      rw [← extremePoints_convexHull_eq_range hx, ← extremePoints_convexHull_eq_range hx',
        ← hAhull, affineEquiv_image_extremePoints]
    have hx'_inj : Function.Injective x' := injective_of_isConvexOctahedron hx'
    have hex_pre : ∀ i : Fin 6, ∃ j : Fin 6, A (x j) = x' i := by
      intro i
      have hi : x' i ∈ A '' Set.range x := hArange ▸ Set.mem_range_self i
      rcases hi with ⟨_, ⟨j, rfl⟩, hj⟩
      exact ⟨j, hj⟩
    choose toFun htoFun using hex_pre
    have htoFun_inj : Function.Injective toFun := fun i₁ i₂ h ↦
      hx'_inj ((htoFun i₁).symm.trans (by rw [h]; exact htoFun i₂))
    let σ : Equiv.Perm (Fin 6) :=
      Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp htoFun_inj)
    have hAσ : ∀ i : Fin 6, A (x (σ i)) = x' i := htoFun
    have hσ_aut : IsOctAutomorphism σ := by
      rw [isOctAutomorphism_iff_opp]
      intro m
      let k : Fin 6 := σ.symm (opp (σ m))
      have hzk : A ((1 / 2 : ℝ) • x (σ m) + (1 / 2 : ℝ) • x (opp (σ m))) =
          (1 / 2 : ℝ) • x' m + (1 / 2 : ℝ) • x' k := by
        rw [affineEquiv_map_midpoint, hAσ m, ← hAσ k, σ.apply_symm_apply]
      have hnot_surf : (1 / 2 : ℝ) • x' m + (1 / 2 : ℝ) • x' k ∉ octahedronSurface x' := by
        rw [← hzk, ← hAsurf, A.injective.mem_set_image]
        exact diag_midpoint_not_mem_octahedronSurface hx (σ m)
      have hnot_edge : ¬isOctEdge m k := fun he ↦
        hnot_surf (edge_midpoint_mem_octahedronSurface x' he)
      have hne_mk : m ≠ k := fun hmk ↦ by
        have h1 : σ m = σ k := congr_arg σ hmk
        rw [σ.apply_symm_apply] at h1
        exact self_ne_opp (σ m) h1
      have hk_eq : k = opp m :=
        (isOctDiagonal_iff m k).mp
          ((isOctDiagonal_iff_ne_and_not_edge m k).mpr ⟨hne_mk, hnot_edge⟩)
      have h2 : σ k = σ (opp m) := congr_arg σ hk_eq
      rw [σ.apply_symm_apply] at h2
      exact h2.symm
    exact ⟨σ, hσ_aut, affinelyEquivalentOctahedra_iff.mpr ⟨A, hAσ⟩⟩
  · rintro ⟨σ, hσ, heq⟩
    have hsurf := heq.toSurface
    rw [affinelyEquivalentOctahedraSurface_def] at hsurf ⊢
    obtain ⟨A, hA⟩ := hsurf
    rw [octahedronSurface_comp_automorphism x hσ] at hA
    exact ⟨A, hA⟩

/-- Two convex octahedra `x` and `x'` in `ℝ³` have affinely equivalent polyhedral surfaces if and
only if their natural developments `R` and `R'` satisfy `NecessaryConditions` after relabeling by
some combinatorial octahedron automorphism `σ`. -/
theorem problem_1_surface_iff {x x' : Fin 6 → Vec3} {R R' : NaturalDevelopment}
    (hx : IsConvexOctahedron x) (hx' : IsConvexOctahedron x')
    (hR : IsNaturalDevelopmentOf R x) (hR' : IsNaturalDevelopmentOf R' x') :
    AffinelyEquivalentOctahedraSurface x x' ↔
      ∃ σ : Equiv.Perm (Fin 6), ∃ hσ : IsOctAutomorphism σ,
        NecessaryConditions (R.reindex σ hσ) R' := by
  rw [affinelyEquivalentOctahedraSurface_iff_exists_automorphism hx hx']
  refine exists_congr fun σ ↦ ⟨?_, ?_⟩
  · rintro ⟨hσ, heq⟩
    exact ⟨hσ, (alexandrov_theorem_2_devs (hσ.isConvexOctahedron hx) hx'
      (hR.reindex hσ) hR').mp heq⟩
  · rintro ⟨hσ, hnec⟩
    exact ⟨hσ, (alexandrov_theorem_2_devs (hσ.isConvexOctahedron hx) hx'
      (hR.reindex hσ) hR').mpr hnec⟩

/-! ### 4. Concrete positive and negative witnesses -/

private noncomputable def stretchLinear : Vec3 ≃ₗ[ℝ] Vec3 where
  toFun v := WithLp.toLp 2 ![v 0, 2 * v 1, 3 * v 2]
  invFun v := WithLp.toLp 2 ![v 0, v 1 / 2, v 2 / 3]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp <;> ring

/-- An anisotropic affine image of `regularOctahedron` obtained by scaling coordinates by
`(1, 2, 3)`. -/
noncomputable def stretchedRegularOctahedron : Fin 6 → Vec3
  | 0 => EuclideanSpace.single 0 1
  | 1 => EuclideanSpace.single 1 2
  | 2 => EuclideanSpace.single 2 3
  | 3 => -EuclideanSpace.single 2 3
  | 4 => -EuclideanSpace.single 1 2
  | 5 => -EuclideanSpace.single 0 1

/-- Equational specification of `stretchedRegularOctahedron`. -/
theorem stretchedRegularOctahedron_eq :
    stretchedRegularOctahedron 0 = EuclideanSpace.single 0 1 ∧
    stretchedRegularOctahedron 1 = EuclideanSpace.single 1 2 ∧
    stretchedRegularOctahedron 2 = EuclideanSpace.single 2 3 ∧
    stretchedRegularOctahedron 3 = -EuclideanSpace.single 2 3 ∧
    stretchedRegularOctahedron 4 = -EuclideanSpace.single 1 2 ∧
    stretchedRegularOctahedron 5 = -EuclideanSpace.single 0 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma regular_stretched_affinelyEquivalent :
    AffinelyEquivalentOctahedra regularOctahedron stretchedRegularOctahedron := by
  rw [affinelyEquivalentOctahedra_iff]
  refine ⟨stretchLinear.toAffineEquiv, fun i ↦ ?_⟩
  have hreg := regularOctahedron_eq
  have hstr := stretchedRegularOctahedron_eq
  fin_cases i
  · ext k; fin_cases k <;> simp [stretchLinear, hreg.1, hstr.1]
  · ext k; fin_cases k <;> simp [stretchLinear, hreg.2.1, hstr.2.1]
  · ext k; fin_cases k <;> simp [stretchLinear, hreg.2.2.1, hstr.2.2.1]
  · ext k; fin_cases k <;> simp [stretchLinear, hreg.2.2.2.1, hstr.2.2.2.1]
  · ext k; fin_cases k <;> simp [stretchLinear, hreg.2.2.2.2.1, hstr.2.2.2.2.1]
  · ext k; fin_cases k <;> simp [stretchLinear, hreg.2.2.2.2.2, hstr.2.2.2.2.2]

/-- `stretchedRegularOctahedron` is a convex octahedron in `ℝ³`. -/
theorem stretchedRegularOctahedron_isConvexOctahedron :
    IsConvexOctahedron stretchedRegularOctahedron :=
  regular_stretched_affinelyEquivalent.isConvexOctahedron_iff.mp
    regularOctahedron_isConvexOctahedron

/-- Concrete positive witness: `regularOctahedron` and `stretchedRegularOctahedron` are
affinely equivalent convex octahedra with non-isometric natural developments whose canonical
developments satisfy `NecessaryConditions`. -/
theorem regular_and_stretched_affinelyEquivalent_not_congruent :
    AffinelyEquivalentOctahedra regularOctahedron stretchedRegularOctahedron ∧
    ¬SameNaturalDevelopment
      (naturalDevelopmentOf regularOctahedron regularOctahedron_isOctahedron)
      (naturalDevelopmentOf stretchedRegularOctahedron
        stretchedRegularOctahedron_isConvexOctahedron.toIsOctahedron) ∧
    NecessaryConditions
      (naturalDevelopmentOf regularOctahedron regularOctahedron_isOctahedron)
      (naturalDevelopmentOf stretchedRegularOctahedron
        stretchedRegularOctahedron_isConvexOctahedron.toIsOctahedron) := by
  refine ⟨regular_stretched_affinelyEquivalent, ?_, ?_⟩
  · intro hsame
    have h01 := (sameNaturalDevelopment_iff_edgeLength_eq _ _).mp hsame 0 1
      (by decide : isOctEdge 0 1)
    rw [naturalDevelopmentOf_edgeLength _ _ (by decide : isOctEdge 0 1),
      naturalDevelopmentOf_edgeLength _ _ (by decide : isOctEdge 0 1)] at h01
    have hsq := congr_arg (fun t : ℝ ↦ t ^ 2) h01
    have hreg := regularOctahedron_eq
    have hstr := stretchedRegularOctahedron_eq
    have h1 : dist (regularOctahedron 0) (regularOctahedron 1) ^ 2 = 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [hreg.1, hreg.2.1]
      norm_num
    have h2 : dist (stretchedRegularOctahedron 0) (stretchedRegularOctahedron 1) ^ 2 = 5 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [hstr.1, hstr.2.1]
      norm_num
    linarith
  · exact (alexandrov_theorem_2 regularOctahedron_isConvexOctahedron
      stretchedRegularOctahedron_isConvexOctahedron).mp regular_stretched_affinelyEquivalent

/-- An asymmetric convex octahedron obtained from `regularOctahedron` by shifting vertex `0` to
`2 • e₀`, breaking central symmetry (`x 0 + x 5 = e₀ ≠ 0 = x 1 + x 4`). -/
noncomputable def asymmetricConvexOctahedron : Fin 6 → Vec3
  | 0 => EuclideanSpace.single 0 2
  | 1 => EuclideanSpace.single 1 1
  | 2 => EuclideanSpace.single 2 1
  | 3 => -EuclideanSpace.single 2 1
  | 4 => -EuclideanSpace.single 1 1
  | 5 => -EuclideanSpace.single 0 1

/-- Equational specification of `asymmetricConvexOctahedron`. -/
theorem asymmetricConvexOctahedron_eq :
    asymmetricConvexOctahedron 0 = EuclideanSpace.single 0 2 ∧
    asymmetricConvexOctahedron 1 = EuclideanSpace.single 1 1 ∧
    asymmetricConvexOctahedron 2 = EuclideanSpace.single 2 1 ∧
    asymmetricConvexOctahedron 3 = -EuclideanSpace.single 2 1 ∧
    asymmetricConvexOctahedron 4 = -EuclideanSpace.single 1 1 ∧
    asymmetricConvexOctahedron 5 = -EuclideanSpace.single 0 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private def asymAxis : Fin 6 → Fin 3
  | 0 | 5 => 0
  | 1 | 4 => 1
  | 2 | 3 => 2

private def asymScale : Fin 6 → ℝ
  | 0 => 2
  | 1 | 2 => 1
  | 3 | 4 | 5 => -1

private lemma asym_eq_smul (m : Fin 6) :
    asymmetricConvexOctahedron m = asymScale m • EuclideanSpace.single (asymAxis m) (1 : ℝ) := by
  have hasym := asymmetricConvexOctahedron_eq
  fin_cases m <;>
    ext k <;> fin_cases k <;>
    simp [asymScale, asymAxis, hasym.1, hasym.2.1, hasym.2.2.1, hasym.2.2.2.1,
      hasym.2.2.2.2.1, hasym.2.2.2.2.2]

private lemma asymAxis_opp (m : Fin 6) : asymAxis (opp m) = asymAxis m := by
  fin_cases m <;> decide

private lemma asymAxis_ne_of_face {i j k : Fin 6} (hf : isOctFace i j k) :
    asymAxis i ≠ asymAxis j ∧ asymAxis j ≠ asymAxis k ∧ asymAxis i ≠ asymAxis k := by
  revert i j k hf; decide

private lemma det3_basis_sq (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    det3 (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ))
      (EuclideanSpace.single c (1 : ℝ)) ^ 2 = 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp only [ne_eq, not_true_eq_false] at hab hbc hac <;>
    simp [det3_def]

/-- `asymmetricConvexOctahedron` is a convex octahedron in `ℝ³`. -/
theorem asymmetricConvexOctahedron_isConvexOctahedron :
    IsConvexOctahedron asymmetricConvexOctahedron := by
  rw [isConvexOctahedron_iff]
  intro i j k hf
  dsimp only
  set ei := EuclideanSpace.single (asymAxis i) (1 : ℝ)
  set ej := EuclideanSpace.single (asymAxis j) (1 : ℝ)
  set ek := EuclideanSpace.single (asymAxis k) (1 : ℝ)
  set D := asymScale i * asymScale j * asymScale k * det3 ei ej ek
  have hsi : asymScale i ≠ 0 := by fin_cases i <;> norm_num [asymScale]
  have hsj : asymScale j ≠ 0 := by fin_cases j <;> norm_num [asymScale]
  have hsk : asymScale k ≠ 0 := by fin_cases k <;> norm_num [asymScale]
  have hqi : (asymScale (opp i) - asymScale i) / asymScale i < 0 := by
    fin_cases i <;> norm_num [asymScale, opp_apply]
  have hqj : (asymScale (opp j) - asymScale j) / asymScale j < 0 := by
    fin_cases j <;> norm_num [asymScale, opp_apply]
  have hqk : (asymScale (opp k) - asymScale k) / asymScale k < 0 := by
    fin_cases k <;> norm_num [asymScale, opp_apply]
  have hdi : det3 (asymmetricConvexOctahedron j - asymmetricConvexOctahedron i)
      (asymmetricConvexOctahedron k - asymmetricConvexOctahedron i)
      (asymmetricConvexOctahedron (opp i) - asymmetricConvexOctahedron i) =
      ((asymScale (opp i) - asymScale i) / asymScale i) * D := by
    simp only [asym_eq_smul, asymAxis_opp, det3_def, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, ei, ej, ek, D]
    field_simp [hsi]
    ring
  have hdj : det3 (asymmetricConvexOctahedron j - asymmetricConvexOctahedron i)
      (asymmetricConvexOctahedron k - asymmetricConvexOctahedron i)
      (asymmetricConvexOctahedron (opp j) - asymmetricConvexOctahedron i) =
      ((asymScale (opp j) - asymScale j) / asymScale j) * D := by
    simp only [asym_eq_smul, asymAxis_opp, det3_def, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, ei, ej, ek, D]
    field_simp [hsj]
    ring
  have hdk : det3 (asymmetricConvexOctahedron j - asymmetricConvexOctahedron i)
      (asymmetricConvexOctahedron k - asymmetricConvexOctahedron i)
      (asymmetricConvexOctahedron (opp k) - asymmetricConvexOctahedron i) =
      ((asymScale (opp k) - asymScale k) / asymScale k) * D := by
    simp only [asym_eq_smul, asymAxis_opp, det3_def, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, ei, ej, ek, D]
    field_simp [hsk]
    ring
  obtain ⟨hij, hjk, hik⟩ := asymAxis_ne_of_face hf
  have hdet_sq : det3 ei ej ek ^ 2 = 1 := det3_basis_sq _ _ _ hij hjk hik
  have hdet_ne : det3 ei ej ek ≠ 0 := by
    intro h0; rw [h0] at hdet_sq; norm_num at hdet_sq
  have hD_ne : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hsi hsj) hsk) hdet_ne
  rw [hdi, hdj, hdk]
  rcases lt_or_gt_of_ne hD_ne with hD_neg | hD_pos
  · exact Or.inl ⟨mul_pos_of_neg_of_neg hqi hD_neg, mul_pos_of_neg_of_neg hqj hD_neg,
      mul_pos_of_neg_of_neg hqk hD_neg⟩
  · exact Or.inr ⟨mul_neg_of_neg_of_pos hqi hD_pos, mul_neg_of_neg_of_pos hqj hD_pos,
      mul_neg_of_neg_of_pos hqk hD_pos⟩

/-- Concrete negative witness: `regularOctahedron` and `asymmetricConvexOctahedron` are not
affinely equivalent even up to vertex relabeling (since central symmetry of diagonal midpoints is
an affine invariant), and their canonical natural developments do not satisfy
`NecessaryConditions`. -/
theorem regular_and_asymmetric_not_affinelyEquivalent :
    ¬AffinelyEquivalentOctahedraSurface regularOctahedron asymmetricConvexOctahedron ∧
    ¬NecessaryConditions
      (naturalDevelopmentOf regularOctahedron regularOctahedron_isOctahedron)
      (naturalDevelopmentOf asymmetricConvexOctahedron
        asymmetricConvexOctahedron_isConvexOctahedron.toIsOctahedron) := by
  have hnot_surf :
      ¬AffinelyEquivalentOctahedraSurface regularOctahedron asymmetricConvexOctahedron := by
    intro hsurf
    obtain ⟨σ, hσ, heq⟩ :=
      (affinelyEquivalentOctahedraSurface_iff_exists_automorphism
        regularOctahedron_isConvexOctahedron
        asymmetricConvexOctahedron_isConvexOctahedron).mp hsurf
    obtain ⟨A, hA⟩ := affinelyEquivalentOctahedra_iff.mp heq
    have hreg_opp : ∀ m : Fin 6, regularOctahedron (opp m) = -regularOctahedron m := by
      have hreg := regularOctahedron_eq
      intro m
      fin_cases m <;> simp [opp_apply, hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2.1,
        hreg.2.2.2.2.1, hreg.2.2.2.2.2]
    have hmid (i : Fin 6) :
        (1 / 2 : ℝ) • asymmetricConvexOctahedron i +
          (1 / 2 : ℝ) • asymmetricConvexOctahedron (opp i) = A 0 := by
      rw [← hA i, ← hA (opp i)]
      change (1 / 2 : ℝ) • A (regularOctahedron (σ i)) +
        (1 / 2 : ℝ) • A (regularOctahedron (σ (opp i))) = A 0
      rw [← affineEquiv_map_midpoint, hσ.opp_comm i, hreg_opp (σ i), smul_neg, add_neg_cancel]
    have heq_mid :
        (1 / 2 : ℝ) • asymmetricConvexOctahedron 0 +
          (1 / 2 : ℝ) • asymmetricConvexOctahedron 5 =
        (1 / 2 : ℝ) • asymmetricConvexOctahedron 1 +
          (1 / 2 : ℝ) • asymmetricConvexOctahedron 4 := by
      have h0 : opp (0 : Fin 6) = 5 := by decide
      have h1 : opp (1 : Fin 6) = 4 := by decide
      rw [← h0, ← h1, hmid 0, hmid 1]
    have hcoord := congr_arg (fun v : Vec3 ↦ v 0) heq_mid
    have hasym := asymmetricConvexOctahedron_eq
    simp [hasym.1, hasym.2.1, hasym.2.2.2.2.1, hasym.2.2.2.2.2] at hcoord
    norm_num at hcoord
  refine ⟨hnot_surf, fun hnec ↦ hnot_surf ?_⟩
  exact ((alexandrov_theorem_2 regularOctahedron_isConvexOctahedron
    asymmetricConvexOctahedron_isConvexOctahedron).mpr hnec).toSurface

end Papers.arxiv_2203_05305
