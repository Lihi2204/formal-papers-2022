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

public import Papers.arxiv_2209_09767.CodesAndProjSystems
public import Papers.arxiv_2209_09767.StandardFormAndKLarge

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.InformationTheory.Coding.GeneratorParityCheck
import TauCeti.InformationTheory.Coding.Matrix

/-!
# The Case `k > 3` and the `k = 4` Tightness Construction

Formalization of Section 5.1 (Lemma 5.6, Theorem 5.7, Lemma 5.8, and the `k = 4` MDS sufficiency
criterion) and Theorem 1.2 of Sam Adriaensen and Simeon Ball, *"On additive MDS codes with linear
projections"* (`arXiv:2209.09767`), under standard Lean axioms only:

1. **Semilinearity (`LmSemiLin`)**: `IsSubfieldSemilinear.mono`, `IsSubfieldSemilinear.symm`,
   `IsSubfieldSemilinear.comp`, `IsSubfieldSemilinear.linear_of_coeff_zero_ne_zero`, `lmSemiLin`.
2. **Main theorem (`k > 3`, Thm 5.7 & 1.2)**: `thmMainKLarge_part1`, `thmMainKLarge_part2`,
   `thmMainKLargeIntro_part1`, `thmMainKLargeIntro_part2`.
3. **Tightness (`k = 4`, Lemma 5.8 & MDS criterion)**: `modifiedK4BaseMatrix`, `modifiedK4Map`,
   `modifiedK4Code`, `lemma_5_8`, `isAdditiveMDS_modifiedK4Code`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_09767

open scoped Matrix

/-! ### 1. Semilinearity (`LmSemiLin`, Lemma 5.6) -/

section Semilinearity

private theorem mem_intermediateField_map_algEquiv {F E : Type*} [Field F]
    [Field E] [Finite E] [Algebra F E] (K : IntermediateField F E) (σ : E ≃ₐ[F] E)
    {α : E} (hα : α ∈ K) : σ α ∈ K := by
  rw [IntermediateField.mem_iff_pow_natCard_pow_finrank] at hα ⊢; rw [← map_pow, hα]

/-- Subfield semilinearity is downward-monotone in the intermediate field. -/
theorem IsSubfieldSemilinear.mono {F E : Type*} [Field F] [Field E] [Algebra F E]
    {K₁ K₂ : IntermediateField F E} {f : E →ₗ[F] E}
    (hK : K₁ ≤ K₂) (hf : IsSubfieldSemilinear K₂ f) : IsSubfieldSemilinear K₁ f :=
  let ⟨σ, hσ⟩ := isSubfieldSemilinear_iff.mp hf
  isSubfieldSemilinear_iff.mpr ⟨σ, fun α hα x ↦ hσ α (hK hα) x⟩

/-- The inverse of a `K`-semilinear `F`-linear automorphism is `K`-semilinear. -/
theorem IsSubfieldSemilinear.symm {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {K : IntermediateField F E} {f : E ≃ₗ[F] E}
    (hf : IsSubfieldSemilinear K f.toLinearMap) : IsSubfieldSemilinear K f.symm.toLinearMap :=
  let ⟨σ, hσ⟩ := isSubfieldSemilinear_iff.mp hf
  isSubfieldSemilinear_iff.mpr ⟨σ.symm, fun α hα x ↦ f.injective (by
    simpa using (hσ (σ.symm α) (mem_intermediateField_map_algEquiv K σ.symm hα) (f.symm x)).symm)⟩

/-- Composition of `K`-semilinear endomorphisms is `K`-semilinear. -/
theorem IsSubfieldSemilinear.comp {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {K : IntermediateField F E} {f g : E →ₗ[F] E}
    (hf : IsSubfieldSemilinear K f) (hg : IsSubfieldSemilinear K g) :
    IsSubfieldSemilinear K (f.comp g) :=
  let ⟨σ, hσ⟩ := isSubfieldSemilinear_iff.mp hf
  let ⟨τ, hτ⟩ := isSubfieldSemilinear_iff.mp hg
  isSubfieldSemilinear_iff.mpr ⟨σ * τ, fun α hα x ↦ by
    rw [LinearMap.comp_apply, hτ α hα x, hσ (τ α) (mem_intermediateField_map_algEquiv K τ hα) (g x),
      AlgEquiv.mul_apply, LinearMap.comp_apply]⟩

private theorem sum_qLin_mul_pow {F E : Type*} [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h) (f : E →ₗ[F] E) (a y : E) :
    ∑ i : Fin h, (FiniteField.qLinearizedFinEquiv F E hh).symm f i *
      a ^ (Nat.card F ^ (i : ℕ)) * y ^ (Nat.card F ^ (i : ℕ)) = f (a * y) := by
  rw [← FiniteField.qLinearizedFinEquiv_symm_eval hh f (a * y)]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow, mul_assoc]

private theorem sum_mul_qLin {F E : Type*} [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h) (f : E →ₗ[F] E) (b y : E) :
    ∑ i : Fin h, b * (FiniteField.qLinearizedFinEquiv F E hh).symm f i *
      y ^ (Nat.card F ^ (i : ℕ)) = b * f y := by
  rw [← FiniteField.qLinearizedFinEquiv_symm_eval hh f y, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_assoc]

/-- A `K`-semilinear map whose `0`-th `q`-linearized coefficient is nonzero is `K`-linear. -/
theorem IsSubfieldSemilinear.linear_of_coeff_zero_ne_zero {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {h : ℕ} (hh : Module.finrank F E = h)
    {K : IntermediateField F E} {f : E →ₗ[F] E} (hf : IsSubfieldSemilinear K f)
    (hc0 : (FiniteField.qLinearizedFinEquiv F E hh).symm f ⟨0, hh ▸ Module.finrank_pos⟩ ≠ 0) :
    ∀ α ∈ K, ∀ x : E, f (α * x) = α * f x := by
  obtain ⟨σ, hσ⟩ := isSubfieldSemilinear_iff.mp hf
  set c := (FiniteField.qLinearizedFinEquiv F E hh).symm f; intro α hα x
  have hcoeff : (fun i : Fin h ↦ c i * α ^ (Nat.card F ^ (i : ℕ))) = (fun i ↦ σ α * c i) :=
    FiniteField.qLinearizedEvalLinearMap_injective hh (LinearMap.ext fun y ↦ by
      simp only [FiniteField.qLinearizedEvalLinearMap_apply]
      rw [sum_qLin_mul_pow hh f α y, sum_mul_qLin hh f (σ α) y, hσ α hα y])
  have h0 := congrFun hcoeff ⟨0, hh ▸ Module.finrank_pos⟩; simp only [pow_zero, pow_one] at h0
  rw [hσ α hα x, mul_right_cancel₀ hc0 (h0.symm.trans (mul_comm _ _))]

private theorem pow_natCard_pow_modEq {E : Type*} [Monoid E] {q s : ℕ}
    {α : E} (hα : α ^ (q ^ s) = α) {i j : ℕ} (hij : i ≡ j [MOD s]) :
    α ^ (q ^ i) = α ^ (q ^ j) := by
  have hmod : ∀ n : ℕ, α ^ (q ^ n) = α ^ (q ^ (n % s)) := fun n ↦ by
    have hmul : ∀ k : ℕ, α ^ (q ^ (s * k)) = α := fun k ↦ by
      induction k with | zero => simp | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hα]
    conv_lhs => rw [← Nat.div_add_mod n s, pow_add, pow_mul, hmul]
  rw [hmod i, hmod j, hij]

/-- **Lemma 5.6** (`LmSemiLin`): an `F`-linear automorphism `f` of `E` is `F(a)`-semilinear iff
`x ↦ f (a * f.symm x)` is multiplication by a constant `b : E`. -/
theorem lmSemiLin {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (f : E ≃ₗ[F] E) (a : E) :
    IsSubfieldSemilinear (IntermediateField.adjoin F {a}) f.toLinearMap ↔
      ∃ b : E, ∀ x : E, f (a * f.symm x) = b * x := by
  constructor
  · rintro hf; obtain ⟨σ, hσ⟩ := isSubfieldSemilinear_iff.mp hf
    exact ⟨σ a, fun x ↦ by rw [show f (a * f.symm x) = f.toLinearMap (a * f.symm x) from rfl,
      hσ a (IntermediateField.mem_adjoin_simple_self F a) (f.symm x)]; simp⟩
  · rintro ⟨b, hb⟩; set h := Module.finrank F E; have hh : Module.finrank F E = h := rfl
    set c := (FiniteField.qLinearizedFinEquiv F E hh).symm f.symm.toLinearMap
    have hcoeff : (fun i : Fin h ↦ a * c i) = (fun i ↦ c i * b ^ (Nat.card F ^ (i : ℕ))) :=
      FiniteField.qLinearizedEvalLinearMap_injective hh (LinearMap.ext fun x ↦ by
        simp only [FiniteField.qLinearizedEvalLinearMap_apply]
        rw [sum_mul_qLin hh f.symm.toLinearMap a x, sum_qLin_mul_pow hh f.symm.toLinearMap b x]
        exact f.injective (by simpa [f.apply_symm_apply] using hb x))
    have hpow_eq : ∀ i, c i ≠ 0 → a = b ^ (Nat.card F ^ (i : ℕ)) :=
      fun i hci ↦ mul_left_cancel₀ hci (by rw [mul_comm, congrFun hcoeff i])
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (fun h0 ↦ one_ne_zero (f.symm.injective (by
      have hmap : f.symm.toLinearMap = 0 :=
        (map_eq_zero_iff _ (FiniteField.qLinearizedFinEquiv F E hh).symm.injective).mp h0
      simpa using congrFun (congrArg DFunLike.coe hmap) 1)))
    set K := IntermediateField.adjoin F {a}; set s := Module.finrank F K
    have hdvd : ∀ {u v : ℕ}, u ≤ v → a = b ^ (Nat.card F ^ u) →
        a = b ^ (Nat.card F ^ v) → s ∣ (v - u) := fun {u v} huv hau hav ↦ by
      have hfix : a ^ (Nat.card F ^ (v - u)) = a := by
        conv_lhs => rw [hau, ← pow_mul, ← pow_add, Nat.add_sub_cancel' huv]; exact hav.symm
      have hdv := (IntermediateField.le_iff_finrank_dvd K _).mp (IntermediateField.adjoin_le_iff.mpr
        (Set.singleton_subset_iff.mpr (IntermediateField.mem_frobeniusPow.mpr hfix)))
      rw [IntermediateField.finrank_frobeniusPow] at hdv; exact dvd_trans hdv (Nat.gcd_dvd_left _ _)
    have hmod : ∀ i : Fin h, c i ≠ 0 → (i : ℕ) ≡ (i₀ : ℕ) [MOD s] := fun i hci ↦ by
      rcases le_total (i₀ : ℕ) (i : ℕ) with hle | hle
      · exact ((Nat.modEq_iff_dvd' hle).mpr (hdvd hle (hpow_eq i₀ hi₀) (hpow_eq i hci))).symm
      · exact (Nat.modEq_iff_dvd' hle).mpr (hdvd hle (hpow_eq i hci) (hpow_eq i₀ hi₀))
    let _ := Fintype.ofFinite F
    let τ : E ≃ₐ[F] E := AlgEquiv.ofBijective ((FiniteField.frobeniusAlgHom F E) ^ (i₀ : ℕ))
      ⟨RingHom.injective _, Finite.injective_iff_surjective.mp (RingHom.injective _)⟩
    have hsymm_semi : IsSubfieldSemilinear K f.symm.toLinearMap := by
      rw [isSubfieldSemilinear_iff]; refine ⟨τ, fun α hα x ↦ ?_⟩
      have hα_fix := (IntermediateField.mem_iff_pow_natCard_pow_finrank K α).mp hα
      change f.symm.toLinearMap (α * x) = τ α * f.symm.toLinearMap x
      rw [← FiniteField.qLinearizedFinEquiv_symm_eval hh f.symm.toLinearMap (α * x),
        ← FiniteField.qLinearizedFinEquiv_symm_eval hh f.symm.toLinearMap x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hci : c i = 0; · change c i * _ = τ α * (c i * _); simp [hci]
      · have hτ := TauCeti.FiniteField.frobeniusAlgHom_pow_apply F E (i₀ : ℕ) α
        rw [mul_pow, pow_natCard_pow_modEq hα_fix (hmod i hci), ← show τ α = _ from hτ]; ring
    simpa using hsymm_semi.symm

end Semilinearity

/-! ### 2. Main Theorem for `k > 3` (Theorem 5.7 and Theorem 1.2) -/

section MainKLarge

private def linearityField {F E : Type*} [Field F] [Field E] [Algebra F E]
    (g : E →ₗ[F] E) : IntermediateField F E where
  carrier := {γ : E | ∀ x : E, g (γ * x) = γ * g x}
  add_mem' ha hb x := by rw [add_mul, map_add, ha x, hb x, add_mul]
  mul_mem' ha hb x := by rw [mul_assoc, ha (_ * x), hb x, mul_assoc]
  algebraMap_mem' c x := by rw [← Algebra.smul_def, map_smul, Algebra.smul_def]
  inv_mem' {a} ha x := by
    by_cases ha0 : a = 0; · subst ha0; simp
    · exact mul_left_cancel₀ ha0 (by
        rw [← ha (a⁻¹ * x), ← mul_assoc, mul_inv_cancel₀ ha0, one_mul, mul_inv_cancel_left₀ ha0])

private theorem mem_linearityField_symm {F E : Type*} [Field F] [Field E] [Algebra F E]
    (g : E ≃ₗ[F] E) {γ : E} (hγ : γ ∈ linearityField g.toLinearMap) (x : E) :
    g.symm (γ * x) = γ * g.symm x := g.injective (by
  change g (g.symm (γ * x)) = g.toLinearMap (γ * g.symm x)
  rw [g.apply_symm_apply, hγ]; exact (congrArg (γ * ·) (g.apply_symm_apply x)).symm)

private theorem det_ne_zero_of_linearIndependent_row {F : Type*} [Field F] {k : ℕ}
    {M : Matrix (Fin k) (Fin k) F} (hli : LinearIndependent F M.row) : M.det ≠ 0 := by
  have hinj : Function.Injective Mᵀ.mulVecLin := (injective_iff_map_eq_zero _).mpr fun v hv ↦
    funext (Fintype.linearIndependent_iff.mp hli v (funext fun j ↦ by
      simpa [Matrix.mulVec_transpose, Matrix.vecMul, dotProduct] using congrFun hv j))
  let e := LinearEquiv.ofBijective Mᵀ.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  rw [← Matrix.det_transpose M]; exact Matrix.det_ne_zero_of_left_inverse
    (B := LinearMap.toMatrix' e.symm.toLinearMap) (Matrix.toLin'.injective (LinearMap.ext fun v ↦ by
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply]
      change Matrix.toLin' (LinearMap.toMatrix' e.symm.toLinearMap) (Mᵀ.mulVecLin v) = v
      rw [Matrix.toLin'_toMatrix']; exact e.symm_apply_apply v))

private theorem injective_mulVecLin_of_linearIndependent_row {F E : Type*} [Field F] [Field E]
    [Algebra F E] {k : ℕ} {M : Matrix (Fin k) (Fin k) F} (hli : LinearIndependent F M.row) :
    Function.Injective (M.map (algebraMap F E)).mulVecLin := by
  let ME := M.map (algebraMap F E)
  have hdet : ME.det ≠ 0 := fun h0 ↦ det_ne_zero_of_linearIndependent_row hli
    ((algebraMap F E).injective (by
      rw [RingHom.map_det, show (algebraMap F E).mapMatrix M = ME from rfl, h0, map_zero]))
  exact (injective_iff_map_eq_zero _).mpr fun w hw ↦ by
    calc w = (ME⁻¹ * ME).mulVec w := by
            rw [Matrix.nonsing_inv_mul ME (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
      _ = ME⁻¹.mulVec (ME.mulVecLin w) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hw, Matrix.mulVec_zero]

private theorem bddAbove_maxLinearMDSLength (F : Type*) [Field F] [Finite F] [DecidableEq F]
    {m : ℕ} (hm : 2 ≤ m) : let _ := Fintype.ofFinite F
    BddAbove {n : ℕ | ∃ C : TauCeti.LinearCode F (Fin n),
      TauCeti.IsMDS C ∧ Module.finrank F C = m} := by
  let _ := Fintype.ofFinite F; refine ⟨Fintype.card F ^ m, ?_⟩; rintro n ⟨C, hMDS, hdim⟩
  have hmn : m ≤ n := hdim ▸ (Submodule.finrank_le C).trans_eq (by simp)
  obtain ⟨G, hG, hli⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
  have hcol := (TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
    hMDS.ne_bot hG hli).mp hMDS
  have hinj : Function.Injective G.col := fun i j hij ↦ by
    by_contra hne; obtain ⟨s, hsub, hs⟩ := Finset.exists_superset_card_eq (n := m) (s := {i, j})
      (by rw [Finset.card_pair hne]; exact hm) (by simpa using hmn)
    let f : Fin n → F := fun t ↦ if t = i then 1 else if t = j then -1 else 0
    have hi0 := linearIndepOn_iff'.mp (hcol (s : Set (Fin n)) (by simpa [hdim] using hs))
      {i, j} f (fun _ ht ↦ Finset.mem_coe.mpr (hsub ht))
      (by rw [Finset.sum_pair hne]; simp [f, Ne.symm hne, hij]) i (by simp)
    simp [f] at hi0
  calc n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
    _ ≤ Fintype.card (Fin (Module.finrank F C) → F) := Fintype.card_le_of_injective G.col hinj
    _ = Fintype.card F ^ m := by simp [hdim]

private def complFinEquiv {k : ℕ} (S : Finset (Fin k)) :
    Fin (k - S.card) ≃ {j : Fin k // j ∉ (S : Set (Fin k))} :=
  (finCongr (by rw [Finset.card_compl, Fintype.card_fin])).trans
    ((Finset.equivFin Sᶜ).symm.trans (Equiv.subtypeEquivRight fun _ ↦ by simp))

private def liftProj {E : Type*} [Zero E] {k : ℕ} (S : Finset (Fin k))
    (eU : Fin (k - S.card) ≃ {j : Fin k // j ∉ (S : Set (Fin k))})
    (u : Fin (k - S.card) → E) (j : Fin k) : E :=
  if hj : j ∈ S then 0 else u (eU.symm ⟨j, hj⟩)

private theorem liftProj_eU {E : Type*} [Zero E] {k : ℕ} (S : Finset (Fin k))
    (eU : Fin (k - S.card) ≃ {j : Fin k // j ∉ (S : Set (Fin k))})
    (u : Fin (k - S.card) → E) (t : Fin (k - S.card)) : liftProj S eU u (eU t).1 = u t := by
  have hnt : (eU t).1 ∉ S := (eU t).2
  simp [liftProj, hnt, show (⟨(eU t).1, hnt⟩ : {j // j ∉ (S : Set (Fin k))}) = eU t from rfl]

private theorem liftProj_single {E : Type*} [Zero E] {k : ℕ} (S : Finset (Fin k))
    (eU : Fin (k - S.card) ≃ {j : Fin k // j ∉ (S : Set (Fin k))})
    (s : Fin (k - S.card)) (x : E) : liftProj S eU (Pi.single s x) = Pi.single (eU s).1 x := by
  classical
  refine funext fun j ↦ ?_; by_cases hj : j ∈ S
  · simp [liftProj, hj, Pi.single_eq_of_ne (show j ≠ (eU s).1 from fun h ↦ (eU s).2 (h ▸ hj))]
  · simp only [liftProj, hj, ↓reduceDIte]; by_cases hjs : j = (eU s).1
    · subst hjs; simp [show (⟨(eU s).1, hj⟩ : {j // j ∉ (S : Set (Fin k))}) = eU s from rfl]
    · rw [Pi.single_eq_of_ne hjs,
        Pi.single_eq_of_ne fun h ↦ hjs (congrArg Subtype.val (eU.symm_apply_eq.mp h))]

private def projStdMap {F E : Type*} [Field F] [Field E] [Algebra F E] {k n : ℕ} (_hkn : k + 1 ≤ n)
    (f : (Fin k → E) →ₗ[F] (Fin (n - k) → E)) (S : Finset (Fin k))
    (eU : Fin (k - S.card) ≃ {j : Fin k // j ∉ (S : Set (Fin k))}) :
    (Fin (k - S.card) → E) →ₗ[F] (Fin (n - S.card - (k - S.card)) → E) where
  toFun u r := f (liftProj S eU u) ⟨r.1, by omega⟩
  map_add' u v := funext fun r ↦ by
    dsimp; rw [show liftProj S eU (u + v) = liftProj S eU u + liftProj S eU v from
      funext fun j ↦ by by_cases hj : j ∈ S <;> simp [liftProj, hj], map_add]; rfl
  map_smul' c u := funext fun r ↦ by
    dsimp; rw [show liftProj S eU (c • u) = c • liftProj S eU u from
      funext fun j ↦ by by_cases hj : j ∈ S <;> simp [liftProj, hj], map_smul]; rfl

private theorem sum_liftProj {E : Type*} [AddCommMonoid E] {k : ℕ} (S : Finset (Fin k))
    (eU : Fin (k - S.card) ≃ {j : Fin k // j ∉ (S : Set (Fin k))}) (g : Fin k → E)
    (hg : ∀ j ∈ S, g j = 0) : ∑ j : Fin k, g j = ∑ t : Fin (k - S.card), g (eU t).1 := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S),
    Finset.sum_eq_zero fun j hj ↦ hg j (Finset.mem_filter.mp hj).2, zero_add]
  exact (Finset.sum_bij (fun t _ ↦ (eU t).1)
    (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eU t).2⟩)
    (fun _ _ _ _ h ↦ eU.injective (Subtype.ext h))
    (fun j hj ↦ ⟨eU.symm ⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _,
      congrArg Subtype.val (eU.apply_symm_apply _)⟩) fun _ _ ↦ rfl).symm

private def projCoordEmb {k n : ℕ} (S : Finset (Fin k))
    (eU : Fin (k - S.card) ≃ {j : Fin k // j ∉ (S : Set (Fin k))})
    (hkn : k ≤ n) (t : Fin (n - S.card)) : Fin n :=
  if ht : t.1 < k - S.card then ⟨(eU ⟨t.1, ht⟩).1.1, lt_of_lt_of_le (eU ⟨t.1, ht⟩).1.2 hkn⟩
  else ⟨k + (t.1 - (k - S.card)), by have := t.2; omega⟩

private theorem projCoordEmb_lt {k n : ℕ} (S : Finset (Fin k))
    (eU : Fin (k - S.card) ≃ {j : Fin k // j ∉ (S : Set (Fin k))}) (hkn : k ≤ n)
    (t : Fin (n - S.card)) (ht : t.1 < k - S.card) :
    projCoordEmb S eU hkn t = ⟨(eU ⟨t.1, ht⟩).1.1, lt_of_lt_of_le (eU ⟨t.1, ht⟩).1.2 hkn⟩ := by
  simp [projCoordEmb, ht]

private theorem projCoordEmb_ge {k n : ℕ} (S : Finset (Fin k))
    (eU : Fin (k - S.card) ≃ {j : Fin k // j ∉ (S : Set (Fin k))}) (hkn : k ≤ n)
    (t : Fin (n - S.card)) (ht : ¬ t.1 < k - S.card) :
    projCoordEmb S eU hkn t = ⟨k + (t.1 - (k - S.card)), by have := t.2; omega⟩ := by
  simp [projCoordEmb, ht]

private theorem isFqEquivalent_codeProjSet_standardFormCode
    {F E : Type*} [Field F] [Field E] [Algebra F E] {k n : ℕ} (hkn : k + 1 ≤ n)
    (f : (Fin k → E) →ₗ[F] (Fin (n - k) → E)) (S : Finset (Fin k)) (_hSk : S.card < k)
    (eU : Fin (k - S.card) ≃ {j : Fin k // j ∉ (S : Set (Fin k))}) :
    IsFqEquivalent (codeProjSet (standardFormCode f)
      ((S.image (Fin.castLE (by omega)) : Finset (Fin n)) : Set (Fin n)))
      (standardFormCode (projStdMap hkn f S eU)) := by
  classical
  set Sn : Finset (Fin n) := S.image (Fin.castLE (by omega))
  have hSn : ∀ i : Fin n, i ∈ Sn ↔ ∃ h : i.1 < k, (⟨i.1, h⟩ : Fin k) ∈ S := fun i ↦ by
    simp only [Sn, Finset.mem_image]; exact ⟨fun ⟨j, hjS, hji⟩ ↦ ⟨congrArg Fin.val hji ▸ j.2,
      by rwa [show (⟨i.1, _⟩ : Fin k) = j from Fin.ext (congrArg Fin.val hji).symm]⟩,
      fun ⟨hi, hj⟩ ↦ ⟨⟨i.1, hi⟩, hj, Fin.ext rfl⟩⟩
  let eCod : Fin (n - S.card) ≃ {i : Fin n // i ∉ (Sn : Set (Fin n))} :=
    { toFun := fun t ↦ ⟨projCoordEmb S eU (by omega) t, fun hi ↦ by
        by_cases ht : t.1 < k - S.card
        · rw [projCoordEmb_lt S eU _ t ht] at hi
          exact (eU ⟨t.1, ht⟩).2 (by simpa using ((hSn _).mp hi).2)
        · rw [projCoordEmb_ge S eU _ t ht] at hi; obtain ⟨h, _⟩ := (hSn _).mp hi; dsimp at h; omega⟩
      invFun := fun i ↦ if hi : i.1.1 < k then ⟨(eU.symm ⟨⟨i.1.1, hi⟩, fun hm ↦
          i.2 ((hSn _).mpr ⟨hi, hm⟩)⟩).1, lt_of_lt_of_le (Fin.isLt _) (by omega)⟩
        else ⟨(k - S.card) + (i.1.1 - k), by have := i.1.2; omega⟩
      left_inv := fun t ↦ Fin.ext (by
        have := t.2; dsimp; by_cases ht : t.1 < k - S.card
        · simp only [projCoordEmb_lt S eU _ t ht, (eU ⟨t.1, ht⟩).1.2, ↓reduceDIte, Fin.eta]
          exact congrArg Fin.val (eU.symm_apply_apply ⟨t.1, ht⟩)
        · simp only [projCoordEmb_ge S eU _ t ht, show ¬ k + (t.1 - (k - S.card)) < k by omega,
            ↓reduceDIte]; omega)
      right_inv := fun i ↦ Subtype.ext (Fin.ext (by
        have := i.1.2; dsimp; by_cases hi : i.1.1 < k
        · simp only [hi, ↓reduceDIte, projCoordEmb_lt, Fin.isLt, Fin.eta]
          exact congrArg (Fin.val ∘ Subtype.val) (eU.apply_symm_apply _)
        · simp only [hi, ↓reduceDIte]
          rw [projCoordEmb_ge S eU _ _ (by dsimp; omega)]; dsimp; omega)) }
  have hgraph : ∀ u t, standardFormGraphMap f (liftProj S eU u) (eCod t).1 =
      standardFormGraphMap (projStdMap hkn f S eU) u t := fun u t ↦ by
    have := t.2
    change standardFormGraphMap f (liftProj S eU u) (projCoordEmb S eU (by omega) t) = _
    by_cases ht : t.1 < k - S.card
    · rw [projCoordEmb_lt S eU _ t ht, standardFormGraphMap_apply_lt f _ _ (eU ⟨t.1, ht⟩).1.2,
        standardFormGraphMap_apply_lt _ _ t ht]; exact liftProj_eU S eU u ⟨t.1, ht⟩
    · rw [projCoordEmb_ge S eU _ t ht, standardFormGraphMap_apply_ge f _ _ (by dsimp; omega),
        standardFormGraphMap_apply_ge _ _ t ht]
      exact congrArg (f (liftProj S eU u)) (Fin.ext (by dsimp; omega))
  rw [isFqEquivalent_iff]; refine ⟨eCod, fun _ ↦ LinearEquiv.refl F E, ?_⟩
  ext y; simp only [Submodule.mem_map, mem_codeProjSet, mem_standardFormCode]; constructor
  · rintro ⟨w, ⟨_, ⟨x, rfl⟩, hx0, hwx⟩, rfl⟩; refine ⟨fun t ↦ x (eU t).1, funext fun t ↦ ?_⟩
    have hxlift : liftProj S eU (fun s ↦ x (eU s).1) = x := funext fun j ↦ by
      by_cases hj : j ∈ S
      · have h0 := hx0 ⟨j.1, by omega⟩ ((hSn _).mpr ⟨j.2, hj⟩)
        rw [standardFormGraphMap_apply_lt f x _ j.2] at h0; simp [liftProj, hj, h0]
      · simp only [liftProj, hj, ↓reduceDIte]
        exact congrArg (fun p ↦ x p.1) (eU.apply_symm_apply _)
    simp only [LinearEquiv.coe_coe, coordMap_apply, LinearEquiv.refl_apply, ← hwx (eCod t)]
    rw [← hgraph (fun s ↦ x (eU s).1) t, hxlift]
  · rintro ⟨u, rfl⟩; refine ⟨fun i ↦ standardFormGraphMap f (liftProj S eU u) i.1,
      ⟨standardFormGraphMap f (liftProj S eU u), ⟨liftProj S eU u, rfl⟩, fun i hi ↦ ?_,
        fun _ ↦ rfl⟩, funext fun t ↦ ?_⟩
    · obtain ⟨h, hm⟩ := (hSn i).mp hi
      rw [standardFormGraphMap_apply_lt f _ i h]; simp [liftProj, hm]
    · simp only [LinearEquiv.coe_coe, coordMap_apply, LinearEquiv.refl_apply, hgraph u t]

private theorem exists_componentMap_eq_of_isEquivalentToLinear_codeProjSet
    {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (f : (Fin k → E) →ₗ[F] (Fin (n - k) → E)) (hf : IsStandardFormMap hk hkn f)
    (S : Finset (Fin k)) (h0S : ⟨0, hk⟩ ∉ S) (hSk : S.card < k)
    (hlin : IsEquivalentToLinear (codeProjSet (standardFormCode f)
      ((S.image (Fin.castLE (by omega)) : Finset (Fin n)) : Set (Fin n)))) :
    ∃ (g : E ≃ₗ[F] E) (a : Fin (n - k) → Fin k → E),
      ∀ r (j : Fin k), j ∉ S → ∀ x : E, componentMap f r j x = g (a r j * g.symm x) := by
  classical
  have hk' : 1 ≤ k - S.card := by omega
  let e0 := complFinEquiv S
  let eDom := (Equiv.swap (⟨0, hk'⟩ : Fin (k - S.card)) (e0.symm ⟨⟨0, hk⟩, h0S⟩)).trans e0
  have heDom0 : eDom ⟨0, hk'⟩ = ⟨⟨0, hk⟩, h0S⟩ := by simp [eDom]
  let fS := projStdMap hkn f S eDom
  have hfS_std : IsStandardFormMap hk' (by omega : (k - S.card) + 1 ≤ n - S.card) fS := by
    rw [isStandardFormMap_iff]; refine ⟨fun u ↦ ?_, fun r x ↦ ?_⟩
    · change f (liftProj S eDom u) ⟨0, by omega⟩ = ∑ t, u t
      rw [(isStandardFormMap_iff hk hkn).mp hf |>.1,
        sum_liftProj S eDom (liftProj S eDom u) (fun j hj ↦ by simp [liftProj, hj])]
      exact Finset.sum_congr rfl fun t _ ↦ liftProj_eU S eDom u t
    · change f (liftProj S eDom (Pi.single ⟨0, hk'⟩ x)) ⟨r.1, by omega⟩ = x
      rw [liftProj_single, heDom0, (isStandardFormMap_iff hk hkn).mp hf |>.2]
  obtain ⟨g, a', ha'⟩ := (lmEqLin hk' (by omega) fS hfS_std).mp
    ((isEquivalentToLinear_iff_of_isFqEquivalent
      (isFqEquivalent_codeProjSet_standardFormCode hkn f S hSk eDom)).mp hlin)
  refine ⟨g, fun r j ↦ if hj : j ∈ S then 0 else a' ⟨r.1, by omega⟩ (eDom.symm ⟨j, hj⟩),
    fun r j hj x ↦ ?_⟩
  simp only [hj, ↓reduceDIte]
  rw [show componentMap f r j x = componentMap fS ⟨r.1, by omega⟩ (eDom.symm ⟨j, hj⟩) x by
    simp only [componentMap_apply]; change f (Pi.single j x) r = f (liftProj S eDom _) ⟨r.1, _⟩
    rw [liftProj_single]; simp, ha']

private theorem not_forall_mem_subfield_of_lt_card
    {F E : Type*} [Field F] [Field E] [Algebra F E] [DecidableEq E]
    {k n : ℕ} (hk : 2 ≤ k) (hkn : k + 1 ≤ n) (f' : (Fin k → E) →ₗ[F] (Fin (n - k) → E))
    (hf'_MDS : IsAdditiveMDS (standardFormCode f') k)
    (S : Finset (Fin k)) (hSk : S.card ≤ k - 2) (a : Fin (n - k) → Fin k → E)
    (ha_eq : ∀ r (j : Fin k), j ∉ S → ∀ x : E, componentMap f' r j x = a r j * x)
    (K : Type*) [Field K] [Finite K] [DecidableEq K] [Algebra K E]
    (hnK : S.card + maxLinearMDSLength K (k - S.card) < n) :
    ¬ (∀ r (j : Fin k), j ∉ S → a r j ∈ Set.range (algebraMap K E)) := by
  classical
  let _ := Fintype.ofFinite K
  intro haK; set m := k - S.card; set nS := n - S.card; have hm : 2 ≤ m := by omega
  let eU := complFinEquiv S; choose aK haK_eq using haK
  let GK : Matrix (Fin m) (Fin nS) K := fun row col ↦ if h : col.1 < m then
    if row.1 = col.1 then 1 else 0 else aK ⟨col.1 - m, by omega⟩ (eU row).1 (eU row).2
  have hGK_row : ∀ r s : Fin m, GK r ⟨s.1, by omega⟩ = if r = s then 1 else 0 := fun r s ↦ by
    dsimp only [GK]; rw [dite_eq_left_iff.mpr (fun h ↦ absurd s.2 h)]
    by_cases h1 : r = s; · subst h1; simp
    · simp [h1, show r.1 ≠ s.1 from fun h ↦ h1 (Fin.ext h)]
  have hGK_li : LinearIndependent K GK.row := Fintype.linearIndependent_iff.mpr fun v hv row ↦ by
    have hrow := congrFun hv ⟨row.1, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply,
      hGK_row] at hrow; simpa using hrow
  have hGK_dim : Module.finrank K GK.generatedBy = m := by
    simpa using (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy GK) hGK_li).symm
  have hGK_ne : GK.generatedBy ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hGK_dim; omega
  have hGK_mds : TauCeti.IsMDS GK.generatedBy := by
    rw [TauCeti.isMDS_iff_of_ne_bot hGK_ne]
    apply le_antisymm (TauCeti.finrank_add_hammingMinDist_le_card_add_one hGK_ne)
    have hmin : Fintype.card (Fin nS) - m + 1 ≤
        (GK.generatedBy : Set (Fin nS → K)).hammingMinDist := by
      rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm
        (fun h ↦ hGK_ne (Submodule.toAddSubgroup_injective h))]
      intro w hw hw0; obtain ⟨v, rfl⟩ := Matrix.mem_generatedBy_iff.mp hw
      let u : Fin k → E := liftProj S eU fun r ↦ algebraMap K E (v r)
      let y : Fin n → E := standardFormGraphMap f' u; let ιC := projCoordEmb S eU (by omega : k ≤ n)
      have hy_ιC : ∀ col : Fin nS, y (ιC col) = algebraMap K E ((v ᵥ* GK) col) := fun col ↦ by
        have := col.2; by_cases hcol : col.1 < m
        · rw [show ιC col = ⟨(eU ⟨col.1, hcol⟩).1.1, by omega⟩ from projCoordEmb_lt S eU _ col hcol]
          dsimp only [y]; rw [standardFormGraphMap_apply_lt f' u _ (eU ⟨col.1, hcol⟩).1.2,
            show u (eU ⟨col.1, hcol⟩).1 = algebraMap K E (v ⟨col.1, hcol⟩) from
              liftProj_eU S eU _ ⟨col.1, hcol⟩, Matrix.vecMul, dotProduct,
            Finset.sum_eq_single ⟨col.1, hcol⟩]
          · simp [GK, hcol]
          · intro row _ hne; simp [GK, hcol, show row.1 ≠ col.1 from fun h ↦ hne (Fin.ext h)]
          · intro hm'; exact absurd (Finset.mem_univ _) hm'
        · rw [show ιC col = ⟨k + (col.1 - m), by omega⟩ from projCoordEmb_ge S eU _ col hcol]
          dsimp only [y]; rw [standardFormGraphMap_apply_ge f' u _ (by dsimp; omega),
            show (⟨(⟨k + (col.1 - m), by omega⟩ : Fin n).1 - k, by omega⟩ : Fin (n - k)) =
              ⟨col.1 - m, by omega⟩ from Fin.ext (by dsimp; omega), apply_eq_sum_componentMap,
            sum_liftProj S eU _ (fun j hj ↦ by simp [u, liftProj, hj]), Matrix.vecMul, dotProduct,
            map_sum]
          refine Finset.sum_congr rfl fun row _ ↦ ?_
          rw [ha_eq _ _ (eU row).2, show u (eU row).1 = algebraMap K E (v row) from
            liftProj_eU S eU _ row]
          simp only [GK, hcol, ↓reduceDIte, map_mul, haK_eq]; ring
      have hnorm : hammingNorm y ≤ hammingNorm (v ᵥ* GK) := by
        refine (Finset.card_le_card (t := (Finset.univ.filter fun c ↦ (v ᵥ* GK) c ≠ 0).image ιC)
          fun i hi ↦ ?_).trans Finset.card_image_le
        have hyi : y i ≠ 0 := (Finset.mem_filter.mp hi).2
        obtain ⟨col, hι⟩ : ∃ col : Fin nS, ιC col = i := by
          by_cases hik : i.1 < k
          · have hni : (⟨i.1, hik⟩ : Fin k) ∉ S := fun hm' ↦ hyi (by
              dsimp only [y]; rw [standardFormGraphMap_apply_lt f' u i hik]
              simp [u, liftProj, hm'])
            refine ⟨⟨(eU.symm ⟨⟨i.1, hik⟩, hni⟩).1, lt_of_lt_of_le (Fin.isLt _) (by omega)⟩,
              Fin.ext ?_⟩
            simp only [ιC, projCoordEmb_lt, Fin.isLt, Fin.eta]
            exact congrArg (Fin.val ∘ Subtype.val) (eU.apply_symm_apply _)
          · refine ⟨⟨m + (i.1 - k), by have := i.2; omega⟩, Fin.ext ?_⟩
            rw [show ιC _ = _ from projCoordEmb_ge S eU _ _ (by dsimp; omega)]; dsimp; omega
        exact Finset.mem_image.mpr ⟨col, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun h0 ↦ hyi (by rw [← hι, hy_ιC, h0, map_zero])⟩, hι⟩
      obtain ⟨col0, hcol0⟩ := Function.ne_iff.mp hw0
      have hy_ne : y ≠ 0 := fun h0 ↦
        hcol0 ((algebraMap K E).injective (by simpa [hy_ιC] using congrFun h0 (ιC col0)))
      have hge := hf'_MDS.forall_hammingNorm_ge y (mem_standardFormCode.mpr ⟨u, rfl⟩) hy_ne
      rw [Fintype.card_fin] at hge ⊢; have : nS - m = n - k := by dsimp [nS, m]; omega
      omega
    have hmnS : m ≤ nS := by
      rw [← hGK_dim]; exact (Submodule.finrank_le GK.generatedBy).trans_eq (by simp)
    rw [hGK_dim]; rw [Fintype.card_fin] at hmin ⊢; omega
  rw [maxLinearMDSLength_def] at hnK
  have hnle := le_csSup (bddAbove_maxLinearMDSLength K hm) ⟨GK.generatedBy, hGK_mds, hGK_dim⟩; omega

private theorem preimage_filter_fin {ι : Type*} [DecidableEq ι] {n k : ℕ}
    (hkn : k ≤ n) (σ : Fin n ≃ ι) (X : Finset ι) (hX : ∀ i : Fin n, σ i ∈ X → i.1 < k) :
    let X_k : Finset (Fin k) := Finset.univ.filter fun j ↦ σ ⟨j.1, by omega⟩ ∈ X
    σ ⁻¹' (X : Set ι) = ((X_k.image (Fin.castLE hkn) : Finset (Fin n)) : Set (Fin n)) ∧
      X_k.card = X.card := by
  intro X_k; refine ⟨?_, ?_⟩
  · ext i; simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_image, X_k]
    exact ⟨fun hi ↦ ⟨⟨i.1, hX i hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, Fin.ext rfl⟩,
      fun ⟨_, hj, hji⟩ ↦ hji ▸ (Finset.mem_filter.mp hj).2⟩
  · exact Finset.card_bij (fun j _ ↦ σ ⟨j.1, by omega⟩) (fun _ hj ↦ (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val (σ.injective h)))
      fun y hy ↦ ⟨⟨(σ.symm y).1, hX _ (by simpa using hy)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩, by simp⟩

private theorem kLarge_core
    {F E ι : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] [DecidableEq E]
    {k : ℕ} (_hk : 3 < k) {C : Submodule F (ι → E)} (hMDS : IsAdditiveMDS C k)
    (A B : Finset ι) (hdisj : Disjoint A B) (hAB : A.card + B.card ≤ k - 2)
    (hA : IsEquivalentToLinear (codeProjSet C (A : Set ι)))
    (hB : IsEquivalentToLinear (codeProjSet C (B : Set ι)))
    (hk1 : k + 1 ≤ Fintype.card ι) :
    ∃ (f' : (Fin k → E) →ₗ[F] (Fin (Fintype.card ι - k) → E)) (g' : E ≃ₗ[F] E)
      (a b' : Fin (Fintype.card ι - k) → Fin k → E) (A_k B_k : Finset (Fin k)),
      IsFqEquivalent C (standardFormCode f') ∧ IsAdditiveMDS (standardFormCode f') k ∧
      (A_k ∪ B_k).card = (A ∪ B).card ∧ Disjoint A_k B_k ∧
      (∀ r (j : Fin k), j ∉ A_k → ∀ x : E, componentMap f' r j x = a r j * x) ∧
      (∀ r (j : Fin k), j ∉ B_k → ∀ x : E, componentMap f' r j x = g' (b' r j * g'.symm x)) ∧
      (∀ r (j : Fin k), j ∉ A_k ∪ B_k → a r j ∈ linearityField g'.toLinearMap) := by
  classical
  set n := Fintype.card ι with hn_eq; have hk0 : 1 ≤ k := by omega
  have hABu := Finset.card_union_of_disjoint hdisj
  let m := (A ∪ B).card; have hm_lt : m < k := by omega
  let eAB : Fin m ≃ ↥((A ∪ B : Finset ι) : Set ι) :=
    (Finset.equivFin (A ∪ B)).symm.trans (Equiv.subtypeEquivRight fun _ ↦ by simp)
  have hcard_c : Fintype.card ↥(((A ∪ B : Finset ι) : Set ι)ᶜ) = n - m := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.mem_compl_iff _ _),
      Fintype.card_subtype_compl, Fintype.card_congr eAB.symm, Fintype.card_fin]
  let eRest : Fin (n - m) ≃ ↥(((A ∪ B : Finset ι) : Set ι)ᶜ) :=
    (Fintype.equivFinOfCardEq hcard_c).symm
  let eSum : Fin m ⊕ Fin (n - m) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  let σ₀ : Fin n ≃ ι := eSum.symm.trans ((Equiv.sumCongr eAB eRest).trans (Equiv.Set.sumCompl _))
  let p0 : Fin n := ⟨0, by omega⟩; let pm : Fin n := ⟨m, by omega⟩
  let σ : Fin n ≃ ι := (Equiv.swap p0 pm).trans σ₀
  have hσ₀ : ∀ j : Fin n, σ₀ j ∈ A ∪ B → j.1 < m := fun j hj ↦ by
    rcases h : eSum.symm j with t | u
    · rw [eSum.symm_apply_eq.mp h]; simp [eSum]
    · exact absurd (by simpa [show σ₀ j = (eRest u).1 from by dsimp [σ₀]; rw [h]; rfl] using hj)
        (eRest u).2
  have hσ_mem : ∀ i : Fin n, σ i ∈ A ∪ B → i.1 < k := fun i hi ↦ by
    have hlt := hσ₀ _ hi; by_cases h0 : i = p0; · subst h0; simp [pm] at hlt
    · by_cases hm' : i = pm; · subst hm'; exact hm_lt
      · rw [Equiv.swap_apply_of_ne_of_ne h0 hm'] at hlt; exact lt_trans hlt hm_lt
  obtain ⟨f, φ, hmap, hf_std, _⟩ := exists_standardForm_of_isAdditiveMDS C hn_eq hk0 hk1 hMDS σ
  obtain ⟨hA_pre, hAk_card⟩ := preimage_filter_fin (by omega : k ≤ n) σ A
    fun i hi ↦ hσ_mem i (Finset.mem_union_left B hi)
  obtain ⟨hB_pre, hBk_card⟩ := preimage_filter_fin (by omega : k ≤ n) σ B
    fun i hi ↦ hσ_mem i (Finset.mem_union_right A hi)
  let A_k : Finset (Fin k) := Finset.univ.filter fun j ↦ σ ⟨j.1, by omega⟩ ∈ A
  let B_k : Finset (Fin k) := Finset.univ.filter fun j ↦ σ ⟨j.1, by omega⟩ ∈ B
  have hσ0_not : σ p0 ∉ A ∪ B := fun h ↦ by
    have hlt := hσ₀ _ h; rw [Equiv.swap_apply_left] at hlt; simp [pm] at hlt
  have h0Ak : ⟨0, hk0⟩ ∉ A_k :=
    fun h0 ↦ hσ0_not (Finset.mem_union_left B (Finset.mem_filter.mp h0).2)
  have h0Bk : ⟨0, hk0⟩ ∉ B_k :=
    fun h0 ↦ hσ0_not (Finset.mem_union_right A (Finset.mem_filter.mp h0).2)
  have hdisj_k : Disjoint A_k B_k := Finset.disjoint_left.mpr fun j hjA hjB ↦
    Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hjA).2 (Finset.mem_filter.mp hjB).2
  obtain ⟨g₁, a, ha⟩ := exists_componentMap_eq_of_isEquivalentToLinear_codeProjSet hk0 hk1 f hf_std
    A_k h0Ak (by dsimp [A_k]; rw [hAk_card]; omega)
    (hA_pre ▸ (isEquivalentToLinear_codeProjSet_of_map_coordMap σ φ hmap A).mp hA)
  obtain ⟨g₂, b, hb⟩ := exists_componentMap_eq_of_isEquivalentToLinear_codeProjSet hk0 hk1 f hf_std
    B_k h0Bk (by dsimp [B_k]; rw [hBk_card]; omega)
    (hB_pre ▸ (isEquivalentToLinear_codeProjSet_of_map_coordMap σ φ hmap B).mp hB)
  let f' : (Fin k → E) →ₗ[F] (Fin (n - k) → E) :=
    (LinearEquiv.piCongrRight fun _ ↦ g₁.symm).toLinearMap.comp
      (f.comp (LinearEquiv.piCongrRight fun _ ↦ g₁).toLinearMap)
  have hconj_eq : (standardFormCode f).map
      (coordMap (Equiv.refl (Fin n)) (fun _ ↦ g₁.symm)).toLinearMap = standardFormCode f' := by
    ext z; simp only [Submodule.mem_map, mem_standardFormCode]; constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; refine ⟨fun j ↦ g₁.symm (x j), funext fun i ↦ ?_⟩
      simp only [LinearEquiv.coe_coe, coordMap_apply, Equiv.refl_apply]
      by_cases hi : i.1 < k; · simp [standardFormGraphMap_apply_lt, hi]
      · rw [standardFormGraphMap_apply_ge f x i hi, standardFormGraphMap_apply_ge f' _ i hi]
        exact congrArg (fun u ↦ g₁.symm (f u ⟨i.1 - k, by omega⟩))
          (funext fun j ↦ g₁.apply_symm_apply (x j))
    · rintro ⟨y, rfl⟩
      refine ⟨standardFormGraphMap f (fun j ↦ g₁ (y j)), ⟨_, rfl⟩, funext fun i ↦ ?_⟩
      simp only [LinearEquiv.coe_coe, coordMap_apply, Equiv.refl_apply]
      by_cases hi : i.1 < k; · simp [standardFormGraphMap_apply_lt, hi]
      · rw [standardFormGraphMap_apply_ge f _ i hi, standardFormGraphMap_apply_ge f' y i hi]; rfl
  have hfq_C_f' : IsFqEquivalent C (standardFormCode f') :=
    (isFqEquivalent_iff.mpr ⟨σ, φ, hmap⟩).trans
      (isFqEquivalent_iff.mpr ⟨Equiv.refl (Fin n), fun _ ↦ g₁.symm, hconj_eq⟩)
  have hcomp_f' : ∀ r (j : Fin k) (x : E),
      componentMap f' r j x = g₁.symm (componentMap f r j (g₁ x)) := fun r j x ↦ by
    simp only [componentMap_apply]; dsimp [f']
    exact congrArg (fun z ↦ g₁.symm (f z r)) (funext fun j' ↦ by by_cases hj' : j' =
      j <;> simp [hj'])
  have ⟨g', ψ, hg'0, hconj_g⟩ :=
    exists_conj_coeff_zero_ne_zero (rfl : Module.finrank F E = _) (g₂.trans g₁.symm)
  refine ⟨f', g', a, fun r j ↦ ψ (b r j), A_k, B_k, hfq_C_f', hfq_C_f'.isAdditiveMDS_iff.mp hMDS,
    by rw [Finset.card_union_of_disjoint hdisj_k, hAk_card, hBk_card, hABu], hdisj_k,
    fun r j hj x ↦ by rw [hcomp_f', ha r j hj]; simp,
    fun r j hj x ↦ by rw [hcomp_f', hb r j hj]; exact hconj_g (b r j) x, fun r j hj x ↦ ?_⟩
  have heq : ∀ y : E, g' (ψ (b r j) * g'.symm y) = a r j * y := fun y ↦ by
    rw [← hconj_g (b r j) y]; have h1 := hcomp_f' r j y; have h2 := hcomp_f' r j y
    rw [ha r j (fun h ↦ hj (Finset.mem_union_left B_k h)) (g₁ y)] at h1
    simp only [LinearEquiv.symm_apply_apply] at h1
    rw [hb r j (fun h ↦ hj (Finset.mem_union_right A_k h)) (g₁ y)] at h2; exact h2.symm.trans h1
  have hsemi : IsSubfieldSemilinear (IntermediateField.adjoin F {a r j}) g'.toLinearMap := by
    simpa using ((lmSemiLin g'.symm (a r j)).mpr ⟨ψ (b r j), fun y ↦
      g'.injective (by simpa [LinearEquiv.apply_symm_apply] using (heq (g' y)).symm)⟩).symm
  exact hsemi.linear_of_coeff_zero_ne_zero rfl hg'0 (a r j)
    (IntermediateField.mem_adjoin_simple_self F (a r j)) x

private theorem isEquivalentToSubfieldLinear_of_kLarge_data
    {F E ι : Type*} [Field F] [Field E] [Algebra F E] {k n : ℕ}
    (K : IntermediateField F E) (f' : (Fin k → E) →ₗ[F] (Fin (n - k) → E))
    (g' : E ≃ₗ[F] E) (a b' : Fin (n - k) → Fin k → E) (A_k B_k : Finset (Fin k))
    (hdisj_k : Disjoint A_k B_k)
    (ha_eq : ∀ r (j : Fin k), j ∉ A_k → ∀ x : E, componentMap f' r j x = a r j * x)
    (hb'_eq : ∀ r (j : Fin k), j ∉ B_k → ∀ x : E, componentMap f' r j x = g' (b' r j * g'.symm x))
    (hK_sub : K ≤ linearityField g'.toLinearMap)
    {C : Submodule F (ι → E)} (hC : IsFqEquivalent C (standardFormCode f')) :
    IsEquivalentToSubfieldLinear K C := by
  have hf'_lin : ∀ r j (α : K) (x : E),
      componentMap f' r j ((α : E) * x) = (α : E) * componentMap f' r j x := fun r j α x ↦ by
    by_cases hjA : j ∈ A_k
    · have hjB := Finset.disjoint_left.mp hdisj_k hjA
      rw [hb'_eq r j hjB, hb'_eq r j hjB, mem_linearityField_symm g' (hK_sub α.2), mul_left_comm]
      exact hK_sub α.2 _
    · rw [ha_eq r j hjA, ha_eq r j hjA]; ring
  let D : Submodule K (Fin n → E) :=
    { carrier := (standardFormCode f' : Set (Fin n → E))
      add_mem' := (standardFormCode f').add_mem, zero_mem' := (standardFormCode f').zero_mem
      smul_mem' := fun α z hz ↦ by
        obtain ⟨x, rfl⟩ := mem_standardFormCode.mp hz; rw [SetLike.mem_coe, mem_standardFormCode]
        refine ⟨fun j ↦ (α : E) * x j, funext fun i ↦ ?_⟩
        by_cases hi : i.1 < k; · simp [standardFormGraphMap_apply_lt, hi]; rfl
        · rw [standardFormGraphMap_apply_ge _ _ i hi, Pi.smul_apply,
            standardFormGraphMap_apply_ge f' x i hi, apply_eq_sum_componentMap]
          change _ = (α : E) * f' x ⟨i.1 - k, by omega⟩
          rw [apply_eq_sum_componentMap, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ hf'_lin _ j α (x j) }
  obtain ⟨σ, φ, hmap⟩ := isFqEquivalent_iff.mp hC
  let D' : Submodule K (ι → E) := D.map (LinearEquiv.funCongrLeft K E σ.symm).toLinearMap
  exact isEquivalentToSubfieldLinear_iff.mpr ⟨D', (isFqEquivalent_iff.mpr ⟨σ, φ, hmap⟩).trans
    (isFqEquivalent_iff.mpr ⟨σ.symm, fun _ ↦ LinearEquiv.refl F E, by
      ext y
      simp only [Submodule.mem_map, Submodule.restrictScalars_mem, D', LinearEquiv.coe_coe]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, funext fun i ↦ by simp⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, funext fun i ↦ by simp⟩⟩)⟩

private theorem finrank_intermediateField_dvd {F E : Type*} [Field F] [Field E] [Algebra F E]
    (K : IntermediateField F E) : Module.finrank F K ∣ Module.finrank F E := by
  have h := IntermediateField.finrank_dvd_of_le_right (le_top : K ≤ ⊤)
  rwa [IntermediateField.topEquiv.toLinearEquiv.finrank_eq] at h

private theorem kLarge_intermediateField
    {F E ι : Type*} [Field F] [Finite F] [DecidableEq F] [Field E] [Finite E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] [DecidableEq E]
    {k : ℕ} (hk : 3 < k) {C : Submodule F (ι → E)} (hMDS : IsAdditiveMDS C k)
    (A B : Finset ι) (hdisj : Disjoint A B) (hAB : A.card + B.card ≤ k - 2)
    (hA : IsEquivalentToLinear (codeProjSet C (A : Set ι)))
    (hB : IsEquivalentToLinear (codeProjSet C (B : Set ι))) (hk1 : k + 1 ≤ Fintype.card ι) :
    ∃ K : IntermediateField F E, IsEquivalentToSubfieldLinear K C ∧
      (K = ⊥ → Fintype.card ι ≤ (A ∪ B).card + maxLinearMDSLength F (k - (A ∪ B).card)) ∧
      Fintype.card ι ≤ (A ∪ B).card + maxLinearMDSLength K (k - (A ∪ B).card) := by
  classical
  let _ := Fintype.ofFinite F
  have hABu := Finset.card_union_of_disjoint hdisj
  obtain ⟨f', g', a, b', A_k, B_k, hfq, hf'_MDS, hS_union, hdisj_k, ha_eq, hb'_eq, ha_lin⟩ :=
    kLarge_core hk hMDS A B hdisj hAB hA hB hk1
  let K := linearityField g'.toLinearMap
  have hKC := isEquivalentToSubfieldLinear_of_kLarge_data K f' g' a b' A_k B_k hdisj_k ha_eq hb'_eq
    le_rfl hfq
  refine ⟨K, hKC, fun hbot ↦ ?_, ?_⟩
  · by_contra! hlt
    exact not_forall_mem_subfield_of_lt_card (by omega) hk1 f' hf'_MDS (A_k ∪ B_k) (by omega) a
      (fun r j hj ↦ ha_eq r j fun h ↦ hj (Finset.mem_union_left B_k h)) F (hS_union ▸ hlt)
      fun r j hj ↦ IntermediateField.mem_bot.mp (hbot ▸ ha_lin r j hj)
  · by_contra! hlt
    exact not_forall_mem_subfield_of_lt_card (by omega) hk1 f' hf'_MDS (A_k ∪ B_k) (by omega) a
      (fun r j hj ↦ ha_eq r j fun h ↦ hj (Finset.mem_union_left B_k h)) K (hS_union ▸ hlt)
      fun r j hj ↦ ⟨⟨a r j, ha_lin r j hj⟩, rfl⟩

/-- **Theorem 5.7, Part 1** (`ThmMainKLarge`): if `k > 3`, `C` is an additive MDS code of
parameter `k`, `A` and `B` are disjoint coordinate subsets with `|A| + |B| ≤ k - 2` whose
projections are equivalent to linear codes, and `n > |A ∪ B| + n_q(k - |A ∪ B|)`, then `C` is
`F`-equivalent to a `K`-linear code for some proper subfield `K > F` (`1 < [K : F] ∣ [E : F]`). -/
theorem thmMainKLarge_part1
    {F E ι : Type*} [Field F] [Finite F] [DecidableEq F] [Field E] [Finite E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] [DecidableEq E]
    {k : ℕ} (hk : 3 < k) {C : Submodule F (ι → E)} (hMDS : IsAdditiveMDS C k)
    (A B : Finset ι) (hdisj : Disjoint A B) (hAB : A.card + B.card ≤ k - 2)
    (hA : IsEquivalentToLinear (codeProjSet C (A : Set ι)))
    (hB : IsEquivalentToLinear (codeProjSet C (B : Set ι)))
    (hn : (A ∪ B).card + maxLinearMDSLength F (k - (A ∪ B).card) < Fintype.card ι) :
    ∃ K : IntermediateField F E, ⊥ < K ∧ 1 < Module.finrank F K ∧
      Module.finrank F K ∣ Module.finrank F E ∧ IsEquivalentToSubfieldLinear K C := by
  let _ := Fintype.ofFinite F
  have hABu := Finset.card_union_of_disjoint hdisj
  have hlen := add_one_le_maxLinearMDSLength F (by omega : 2 ≤ k - (A ∪ B).card)
  obtain ⟨K, hKC, hbot, _⟩ := kLarge_intermediateField hk hMDS A B hdisj hAB hA hB (by omega)
  have hK_bot : ⊥ < K := lt_of_le_of_ne bot_le fun h ↦ absurd (hbot h.symm) (by omega)
  have h1lt : 1 < Module.finrank F K := by
    have h := Submodule.finrank_lt_finrank_of_lt
      (show (⊥ : IntermediateField F E).toSubmodule < K.toSubmodule from hK_bot)
    simpa using h
  exact ⟨K, hK_bot, h1lt, finrank_intermediateField_dvd K, hKC⟩

/-- **Theorem 5.7, Part 2** (`ThmMainKLarge`): under the same hypotheses with `e` the largest
proper divisor of `h = [E : F]` and `n > |A ∪ B| + n_{q^e}(k - |A ∪ B|)`, `C` is equivalent to an
`E`-linear code. -/
theorem thmMainKLarge_part2
    {F E ι : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] [DecidableEq E]
    {k : ℕ} (hk : 3 < k) {C : Submodule F (ι → E)} (hMDS : IsAdditiveMDS C k)
    (A B : Finset ι) (hdisj : Disjoint A B) (hAB : A.card + B.card ≤ k - 2)
    (hA : IsEquivalentToLinear (codeProjSet C (A : Set ι)))
    (hB : IsEquivalentToLinear (codeProjSet C (B : Set ι)))
    (e : ℕ)
    (he_dvd : e ∣ Module.finrank F E) (_he_lt : e < Module.finrank F E)
    (he_max : ∀ d, d ∣ Module.finrank F E → d < Module.finrank F E → d ≤ e)
    (hn : (A ∪ B).card +
      maxLinearMDSLength (IntermediateField.frobeniusPow F E e) (k - (A ∪ B).card) <
        Fintype.card ι) :
    IsEquivalentToLinear C := by
  classical
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite (IntermediateField.frobeniusPow F E e)
  have hABu := Finset.card_union_of_disjoint hdisj
  have hk_sub : 2 ≤ k - (A ∪ B).card := by omega
  have hlen := add_one_le_maxLinearMDSLength (IntermediateField.frobeniusPow F E e) hk_sub
  obtain ⟨K, hKC, _, hK_len⟩ := kLarge_intermediateField hk hMDS A B hdisj hAB hA hB (by omega)
  have hK_top : K = ⊤ := by
    by_contra hne
    have hK_lt : Module.finrank F K < Module.finrank F E := by
      have h := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
        (show K.toSubmodule ≤ (⊤ : IntermediateField F E).toSubmodule from le_top)
        fun h ↦ hne (IntermediateField.ext fun x ↦ SetLike.ext_iff.mp h x))
      change Module.finrank F K < Module.finrank F ↥(⊤ : IntermediateField F E) at h
      rwa [IntermediateField.topEquiv.toLinearEquiv.finrank_eq] at h
    let _ := Fintype.ofFinite K
    have hle_e : Module.finrank F K ≤ Module.finrank F (IntermediateField.frobeniusPow F E e) := by
      rw [IntermediateField.finrank_frobeniusPow_of_dvd he_dvd]
      exact he_max _ (finrank_intermediateField_dvd K) hK_lt
    have hmono := maxLinearMDSLength_mono_subfield_finrank K (IntermediateField.frobeniusPow F E e)
      hk_sub hle_e
    have hle := hK_len; omega
  rw [isEquivalentToLinear_iff_top]; exact hK_top ▸ hKC

/-- **Theorem 1.2, Part 1** (`ThmMainKLargeIntro`): if `n > q + k` under the hypotheses of
Theorem 5.7, then `C` is `F`-equivalent to a `K`-linear code for some proper subfield `K > F`. -/
theorem thmMainKLargeIntro_part1
    {F E ι : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    [Fintype ι] [DecidableEq E]
    {k : ℕ} (hk : 3 < k) {C : Submodule F (ι → E)} (hMDS : IsAdditiveMDS C k)
    (A B : Finset ι) (hdisj : Disjoint A B) (hAB : A.card + B.card ≤ k - 2)
    (hA : IsEquivalentToLinear (codeProjSet C (A : Set ι)))
    (hB : IsEquivalentToLinear (codeProjSet C (B : Set ι)))
    (hn : Fintype.card F + k < Fintype.card ι) :
    ∃ K : IntermediateField F E, ⊥ < K ∧ 1 < Module.finrank F K ∧
      Module.finrank F K ∣ Module.finrank F E ∧ IsEquivalentToSubfieldLinear K C := by
  classical
  have hABu := Finset.card_union_of_disjoint hdisj
  have hub := maxLinearMDSLength_le_card_add_sub_one F (by omega : 2 ≤ k - (A ∪ B).card)
  exact thmMainKLarge_part1 hk hMDS A B hdisj hAB hA hB (by omega)

/-- **Theorem 1.2, Part 2** (`ThmMainKLargeIntro`): if `n > q^e + k` (with `e` the largest proper
divisor of `h = [E : F]`) under the hypotheses of Theorem 5.7, then `C` is equivalent to an
`E`-linear code. -/
theorem thmMainKLargeIntro_part2
    {F E ι : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    [Fintype ι] [DecidableEq E]
    {k : ℕ} (hk : 3 < k) {C : Submodule F (ι → E)} (hMDS : IsAdditiveMDS C k)
    (A B : Finset ι) (hdisj : Disjoint A B) (hAB : A.card + B.card ≤ k - 2)
    (hA : IsEquivalentToLinear (codeProjSet C (A : Set ι)))
    (hB : IsEquivalentToLinear (codeProjSet C (B : Set ι)))
    (e : ℕ) (he_dvd : e ∣ Module.finrank F E) (he_lt : e < Module.finrank F E)
    (he_max : ∀ d, d ∣ Module.finrank F E → d < Module.finrank F E → d ≤ e)
    (hn : Fintype.card F ^ e + k < Fintype.card ι) : IsEquivalentToLinear C := by
  classical
  let _ := Fintype.ofFinite (IntermediateField.frobeniusPow F E e)
  have hABu := Finset.card_union_of_disjoint hdisj
  have hcard_e : Fintype.card (IntermediateField.frobeniusPow F E e) = Fintype.card F ^ e := by
    rw [← Nat.card_eq_fintype_card, IntermediateField.natCard_frobeniusPow_of_dvd he_dvd,
      Nat.card_eq_fintype_card]
  have hub := maxLinearMDSLength_le_card_add_sub_one
    (IntermediateField.frobeniusPow F E e) (by omega : 2 ≤ k - (A ∪ B).card)
  rw [hcard_e] at hub
  exact thmMainKLarge_part2 hk hMDS A B hdisj hAB hA hB e he_dvd he_lt he_max (by omega)

end MainKLarge

/-! ### 3. Tightness Construction for `k = 4` (Lemma 5.8 and MDS Criterion) -/

section TightnessK4

/-- The underlying `4 × n` `F`-matrix `(I_4 | 1 | a)` in standard form. -/
@[expose]
def modifiedK4BaseMatrix {F : Type*} [Field F] {n : ℕ} (_hn : 6 ≤ n)
    (a : Fin (n - 4) → Fin 4 → F) : Matrix (Fin 4) (Fin n) F :=
  fun row i ↦ if i.1 < 4 then if row.1 = i.1 then 1 else 0
    else if i.1 = 4 then 1 else if row = 0 then 1 else a ⟨i.1 - 4, by omega⟩ row

/-- Definitional unfolding of `modifiedK4BaseMatrix`. -/
theorem modifiedK4BaseMatrix_def {F : Type*} [Field F] {n : ℕ} (hn : 6 ≤ n)
    (a : Fin (n - 4) → Fin 4 → F) : modifiedK4BaseMatrix hn a = fun row i ↦
      if i.1 < 4 then if row.1 = i.1 then 1 else 0 else if i.1 = 4 then 1
      else if row = 0 then 1 else a ⟨i.1 - 4, by omega⟩ row := rfl

/-- Entrywise evaluation of `modifiedK4BaseMatrix`. -/
@[simp, grind =]
theorem modifiedK4BaseMatrix_apply {F : Type*} [Field F] {n : ℕ} (hn : 6 ≤ n)
    (a : Fin (n - 4) → Fin 4 → F) (row : Fin 4) (i : Fin n) : modifiedK4BaseMatrix hn a row i =
      if i.1 < 4 then if row.1 = i.1 then 1 else 0 else if i.1 = 4 then 1
      else if row = 0 then 1 else a ⟨i.1 - 4, by omega⟩ row := rfl

/-- The modified standard-form map `(Fin 4 → E) →ₗ[F] (Fin (n - 4) → E)` from Section 5.1. -/
@[expose]
def modifiedK4Map {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (_hn : 6 ≤ n) (a : Fin (n - 4) → Fin 4 → F) (α β : E) (g : E ≃ₗ[F] E) :
    (Fin 4 → E) →ₗ[F] (Fin (n - 4) → E) where
  toFun x r := if r.1 = 0 then x 0 + x 1 + x 2 + x 3
    else if r.1 + 1 = n - 4 then x 0 + algebraMap F E (a r 1) * x 1 + α * x 2 + g (β * g.symm (x 3))
    else x 0 + algebraMap F E (a r 1) * x 1 + algebraMap F E (a r 2) * x 2 +
      algebraMap F E (a r 3) * x 3
  map_add' x y := funext fun r ↦ by
    by_cases h0 : r.1 = 0; · simp only [h0, ↓reduceIte, Pi.add_apply]; ring
    · by_cases hl : r.1 + 1 = n - 4 <;>
        simp only [h0, ↓reduceIte, hl, Pi.add_apply, mul_add, map_add] <;> ring
  map_smul' c x := funext fun r ↦ by
    by_cases h0 : r.1 = 0 <;> [skip; by_cases hl : r.1 + 1 = n - 4] <;>
      simp only [h0, ↓reduceIte, Pi.smul_apply, RingHom.id_apply, Algebra.smul_def]
    · ring
    · simp only [hl, ↓reduceIte]
      rw [show g (β * g.symm (algebraMap F E c * x 3)) = algebraMap F E c * g (β * g.symm (x 3)) by
        rw [← Algebra.smul_def, map_smul, Algebra.smul_def, mul_left_comm, ← Algebra.smul_def,
          map_smul, Algebra.smul_def]]; ring
    · simp only [hl, ↓reduceIte]; ring

/-- Evaluation of `modifiedK4Map` at `x : Fin 4 → E` and `r : Fin (n - 4)`. -/
@[simp, grind =]
theorem modifiedK4Map_apply {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (hn : 6 ≤ n) (a : Fin (n - 4) → Fin 4 → F) (α β : E) (g : E ≃ₗ[F] E)
    (x : Fin 4 → E) (r : Fin (n - 4)) : modifiedK4Map hn a α β g x r =
      if r.1 = 0 then x 0 + x 1 + x 2 + x 3 else if r.1 + 1 = n - 4 then
        x 0 + algebraMap F E (a r 1) * x 1 + α * x 2 + g (β * g.symm (x 3))
      else x 0 + algebraMap F E (a r 1) * x 1 + algebraMap F E (a r 2) * x 2 +
        algebraMap F E (a r 3) * x 3 := rfl

/-- The `k = 4` tightness example code `standardFormCode (modifiedK4Map hn a α β g)`. -/
def modifiedK4Code {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (hn : 6 ≤ n) (a : Fin (n - 4) → Fin 4 → F) (α β : E) (g : E ≃ₗ[F] E) :
    Submodule F (Fin n → E) := standardFormCode (modifiedK4Map hn a α β g)

/-- Definitional unfolding of `modifiedK4Code`. -/
theorem modifiedK4Code_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (hn : 6 ≤ n) (a : Fin (n - 4) → Fin 4 → F) (α β : E) (g : E ≃ₗ[F] E) :
    modifiedK4Code hn a α β g = standardFormCode (modifiedK4Map hn a α β g) := by
  unfold modifiedK4Code; rfl

/-- Membership in `modifiedK4Code`. -/
@[simp, grind =]
theorem mem_modifiedK4Code {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} {hn : 6 ≤ n} {a : Fin (n - 4) → Fin 4 → F} {α β : E} {g : E ≃ₗ[F] E} {y : Fin n → E} :
    y ∈ modifiedK4Code hn a α β g ↔
      ∃ x : Fin 4 → E, standardFormGraphMap (modifiedK4Map hn a α β g) x = y := by
  rw [modifiedK4Code_def, mem_standardFormCode]

private theorem isStandardFormMap_modifiedK4Map {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (hn : 6 ≤ n) (a : Fin (n - 4) → Fin 4 → F) (α β : E) (g : E ≃ₗ[F] E) :
    IsStandardFormMap (by omega : 1 ≤ 4) (by omega : 4 + 1 ≤ n) (modifiedK4Map hn a α β g) := by
  rw [isStandardFormMap_iff]; refine ⟨fun _ ↦ by simp [modifiedK4Map_apply, Fin.sum_univ_four],
    fun r _ ↦ ?_⟩
  by_cases h0 : r.1 = 0; · simp [modifiedK4Map_apply, h0]
  · by_cases hl : r.1 + 1 = n - 4 <;> simp [modifiedK4Map_apply, h0, hl]

private def k4Skip (p : Fin 4) : {i : Fin 4 // i ≠ p} ≃ Fin 3 where
  toFun i := ⟨if i.1.1 < p.1 then i.1.1 else i.1.1 - 1,
    by have : i.1.1 ≠ p.1 := fun h ↦ i.2 (Fin.ext h); have := i.1.2; split_ifs <;> omega⟩
  invFun t := ⟨⟨if t.1 < p.1 then t.1 else t.1 + 1, by have := t.2; have := p.2; split_ifs <;>
    omega⟩, fun h ↦ by have h1 := congrArg Fin.val h; dsimp at h1; split_ifs at h1 <;> omega⟩
  left_inv i := Subtype.ext (Fin.ext (by
    dsimp; have : i.1.1 ≠ p.1 := fun h ↦ i.2 (Fin.ext h); split_ifs <;> omega))
  right_inv t := Fin.ext (by dsimp; split_ifs <;> omega)

private def k4ZeroAt {E : Type*} [Zero E] (p : Fin 4) (u : Fin 3 → E) (i : Fin 4) : E :=
  if hi : i = p then 0 else u (k4Skip p ⟨i, hi⟩)

private def k4ProjLinMap {E : Type*} [Field E] {n : ℕ} (_hn : 4 ≤ n) (p : Fin 4)
    (c : Fin (n - 4) → Fin 3 → E) :
    (Fin 3 → E) →ₗ[E] ({j : Fin n // j ≠ ⟨p.1, by omega⟩} → E) where
  toFun u j := if h : j.1.1 < 4 then
      u (k4Skip p ⟨⟨j.1.1, h⟩, fun heq ↦ j.2 (Fin.ext (by simpa using congrArg Fin.val heq))⟩)
    else ∑ t : Fin 3, c ⟨j.1.1 - 4, by have := j.1.2; omega⟩ t * u t
  map_add' _ _ := funext fun j ↦ by by_cases h : j.1.1 < 4 <;>
    simp [h, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun j ↦ by
    by_cases h : j.1.1 < 4; · simp [h]
    · simp only [h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

private theorem isEquivalentToLinear_codeProj_modifiedK4
    {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ} (hn : 6 ≤ n) (p : Fin 4)
    (f : (Fin 4 → E) →ₗ[F] (Fin (n - 4) → E)) (φ : E ≃ₗ[F] E) (c : Fin (n - 4) → Fin 3 → E)
    (hmatch : ∀ (u : Fin 3 → E) (r : Fin (n - 4)),
      φ (f (k4ZeroAt p fun t ↦ φ.symm (u t)) r) = ∑ t : Fin 3, c r t * u t) :
    IsEquivalentToLinear (codeProj (standardFormCode f) ⟨p.1, by omega⟩) := by
  rw [isEquivalentToLinear_iff]; refine ⟨LinearMap.range (k4ProjLinMap (by omega : 4 ≤ n) p c),
    isFqEquivalent_iff.mpr ⟨Equiv.refl _, fun _ ↦ φ, ?_⟩⟩
  ext z; simp only [Submodule.mem_map, Submodule.restrictScalars_mem, mem_codeProj,
    mem_standardFormCode, LinearMap.mem_range]; constructor
  · rintro ⟨w, ⟨_, ⟨x, rfl⟩, hxp, hwx⟩, rfl⟩
    have hxp0 : x p = 0 := by simpa [standardFormGraphMap_apply_lt] using hxp
    refine ⟨fun t ↦ φ (x (k4Skip p |>.symm t).1), funext fun j ↦ ?_⟩
    simp only [LinearEquiv.coe_coe, coordMap_apply, Equiv.refl_apply, ← hwx j, k4ProjLinMap,
      LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h : j.1.1 < 4
    · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply, standardFormGraphMap_apply_lt]
    · simp only [h, ↓reduceDIte]; rw [standardFormGraphMap_apply_ge f x j.1 h]
      have hx_eq : x = k4ZeroAt p fun t ↦ φ.symm (φ (x ((k4Skip p).symm t).1)) := funext fun i ↦ by
        dsimp only [k4ZeroAt]; by_cases hi : i = p; · subst hi; simp [hxp0]
        · simp only [hi, ↓reduceDIte, Equiv.symm_apply_apply, φ.symm_apply_apply]
      conv_rhs => rw [hx_eq]
      exact (hmatch _ ⟨j.1.1 - 4, by have := j.1.2; omega⟩).symm
  · rintro ⟨u, rfl⟩; let x : Fin 4 → E := k4ZeroAt p fun t ↦ φ.symm (u t)
    refine ⟨fun j ↦ standardFormGraphMap f x j.1, ⟨standardFormGraphMap f x, ⟨x, rfl⟩,
      by rw [standardFormGraphMap_apply_lt f x _ p.2]; simp [x, k4ZeroAt], fun _ ↦ rfl⟩,
      funext fun j ↦ ?_⟩
    simp only [LinearEquiv.coe_coe, coordMap_apply, Equiv.refl_apply, k4ProjLinMap,
      LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h : j.1.1 < 4
    · simp only [h, ↓reduceDIte]; rw [standardFormGraphMap_apply_lt f x j.1 h]
      simp [x, k4ZeroAt, show (⟨j.1.1, h⟩ : Fin 4) ≠ p from fun heq ↦
        j.2 (Fin.ext (by simpa using congrArg Fin.val heq))]
    · simp only [h, ↓reduceDIte]; rw [standardFormGraphMap_apply_ge f x j.1 h]
      exact hmatch u ⟨j.1.1 - 4, by have := j.1.2; omega⟩

/-- **Lemma 5.8**: the projections of `modifiedK4Code` from coordinates `2` and `3` (the 3rd and
4th positions) are equivalent to linear codes, yet `modifiedK4Code` itself is not equivalent to a
linear code whenever `g` fails to be semilinear over `F(α) ∩ F(β)` (with `⊥ < F(α) ∩ F(β)`). -/
theorem lemma_5_8
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    {n : ℕ} (hn : 6 ≤ n) (a : Fin (n - 4) → Fin 4 → F) (α β : E) (g : E ≃ₗ[F] E)
    (_hK : ⊥ < IntermediateField.adjoin F {α} ⊓ IntermediateField.adjoin F {β})
    (hg : ¬ IsSubfieldSemilinear
      (IntermediateField.adjoin F {α} ⊓ IntermediateField.adjoin F {β}) g.toLinearMap) :
    IsEquivalentToLinear (codeProj (modifiedK4Code hn a α β g) ⟨2, by omega⟩) ∧
      IsEquivalentToLinear (codeProj (modifiedK4Code hn a α β g) ⟨3, by omega⟩) ∧
      ¬ IsEquivalentToLinear (modifiedK4Code hn a α β g) := by
  refine ⟨?_, ?_, ?_⟩
  · let c₂ : Fin (n - 4) → Fin 3 → E := fun r t ↦ if r.1 = 0 then 1 else if r.1 + 1 = n - 4
      then if t = 0 then 1 else if t = 1 then algebraMap F E (a r 1) else β
      else if t = 0 then 1 else if t = 1 then algebraMap F E (a r 1) else algebraMap F E (a r 3)
    refine isEquivalentToLinear_codeProj_modifiedK4 hn 2 (modifiedK4Map hn a α β g) g.symm c₂
      fun u r ↦ ?_
    rw [modifiedK4Map_apply, show k4ZeroAt 2 (fun t ↦ g.symm.symm (u t)) =
      ![g (u 0), g (u 1), 0, g (u 2)] by ext i; fin_cases i <;> rfl]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_three, c₂]
    by_cases h0 : r.1 = 0; · simp [h0, map_add]
    · have hlin : ∀ (c : F) (y : E), g.symm (algebraMap F E c * g y) = algebraMap F E c * y :=
        fun c y ↦ by rw [← Algebra.smul_def, map_smul, Algebra.smul_def, g.symm_apply_apply]
      by_cases hl : r.1 + 1 = n - 4 <;> simp only [h0, ↓reduceIte, hl, mul_zero, add_zero, map_add,
        LinearEquiv.symm_apply_apply, Fin.reduceEq, hlin] <;> ring
  · let c₃ : Fin (n - 4) → Fin 3 → E := fun r t ↦ if r.1 = 0 then 1 else if r.1 + 1 = n - 4
      then if t = 0 then 1 else if t = 1 then algebraMap F E (a r 1) else α
      else if t = 0 then 1 else if t = 1 then algebraMap F E (a r 1) else algebraMap F E (a r 2)
    refine isEquivalentToLinear_codeProj_modifiedK4 hn 3 (modifiedK4Map hn a α β g)
      (LinearEquiv.refl F E) c₃ fun u r ↦ ?_
    rw [modifiedK4Map_apply, show k4ZeroAt 3 (fun t ↦ (LinearEquiv.refl F E).symm (u t)) =
      ![u 0, u 1, u 2, 0] by ext i; fin_cases i <;> rfl]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, LinearEquiv.refl_apply,
      Fin.sum_univ_three, c₃]
    by_cases h0 : r.1 = 0; · simp [h0]
    · by_cases hl : r.1 + 1 = n - 4 <;> simp [h0, hl]
  · intro hlin; rw [modifiedK4Code_def] at hlin
    obtain ⟨f, c, hc⟩ := (lmEqLin (by omega : 1 ≤ 4) (by omega : 4 + 1 ≤ n)
      (modifiedK4Map hn a α β g) (isStandardFormMap_modifiedK4Map hn a α β g)).mp hlin
    let r₀ : Fin (n - 4) := ⟨n - 5, by omega⟩
    have hr0_ne : r₀.1 ≠ 0 := by dsimp [r₀]; omega
    have hr0_last : r₀.1 + 1 = n - 4 := by dsimp [r₀]; omega
    have hf_semi : IsSubfieldSemilinear (IntermediateField.adjoin F {α}) f.toLinearMap := by
      simpa using ((lmSemiLin f.symm α).mpr ⟨c r₀ 2, fun y ↦ f.injective (by
        have h := hc r₀ 2 (f y)
        simp only [componentMap_apply, modifiedK4Map_apply, hr0_ne, hr0_last, ↓reduceIte,
          f.symm_apply_apply] at h; simpa using h)⟩).symm
    have hgf_semi : IsSubfieldSemilinear (IntermediateField.adjoin F {β})
        (g.trans f.symm).toLinearMap := (lmSemiLin (g.trans f.symm) β).mpr ⟨c r₀ 3, fun x ↦ by
      have h := hc r₀ 3 (f x)
      simp only [componentMap_apply, modifiedK4Map_apply, hr0_ne, hr0_last, ↓reduceIte,
        f.symm_apply_apply, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
        LinearEquiv.symm_symm] at h ⊢
      exact f.injective (by simpa [f.apply_symm_apply] using h)⟩
    rw [show g.toLinearMap = f.toLinearMap.comp (g.trans f.symm).toLinearMap from
      LinearMap.ext fun x ↦ by simp] at hg
    exact hg ((hf_semi.mono inf_le_left).comp (hgf_semi.mono inf_le_right))

private theorem linearIndependent_modifiedK4BaseMatrix_row {F : Type*} [Field F] {n : ℕ}
    (hn : 6 ≤ n) (a : Fin (n - 4) → Fin 4 → F) :
    LinearIndependent F (modifiedK4BaseMatrix hn a).row :=
  Fintype.linearIndependent_iff.mpr fun v hv row ↦ by
    have h := congrFun hv ⟨row.1, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply,
      modifiedK4BaseMatrix_apply, row.2, ↓reduceIte] at h
    rw [Finset.sum_eq_single row] at h; · simpa using h
    · intro r _ hr; simp [show r.1 ≠ row.1 from fun heq ↦ hr (Fin.ext heq)]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem injective_finCons {α : Type*} {m : ℕ} (a : α) (f : Fin m → α)
    (ha : ∀ r, f r ≠ a) (hf : Function.Injective f) : Function.Injective (Fin.cons a f) :=
  fun r₁ r₂ h ↦ Fin.cases (fun r₂ h ↦ Fin.cases (fun _ ↦ rfl) (fun r h ↦ absurd h.symm (ha r)) r₂ h)
    (fun r₁ r₂ h ↦ Fin.cases (fun h ↦ absurd h (ha r₁))
      (fun r₂ h ↦ congrArg Fin.succ (hf (by simpa using h))) r₂ h) r₁ r₂ h

private theorem modifiedK4_last_zero_eq_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (hn : 6 ≤ n) (a : Fin (n - 4) → Fin 4 → F) (α β : E) (g : E ≃ₗ[F] E)
    (hα : α ∉ Set.range (algebraMap F E)) (hno : ∀ x : E, x ≠ 0 → ∀ μ₁ μ₂ : F,
      g (β * g.symm x) ≠ (algebraMap F E μ₁ * α + algebraMap F E μ₂) * x)
    (c : Fin 4 → F) (t : E) (x : Fin 4 → E) (hx_eq : ∀ j, x j = t * algebraMap F E (c j))
    (r₀ : Fin (n - 4)) (hr0_ne : r₀.1 ≠ 0) (hr0_last : r₀.1 + 1 = n - 4)
    (hc_sum : c 0 + a r₀ 1 * c 1 + a r₀ 2 * c 2 + a r₀ 3 * c 3 = 1)
    (hlast_zero : modifiedK4Map hn a α β g x r₀ = 0) : x = 0 := by
  rw [modifiedK4Map_apply] at hlast_zero; simp only [hr0_ne, ↓reduceIte, hr0_last] at hlast_zero
  by_cases ht0 : t = 0; · exact funext fun j ↦ by simp [hx_eq j, ht0]
  · by_cases hc3 : c 3 = 0
    · have hx3 : x 3 = 0 := by simp [hx_eq 3, hc3]
      rw [hx3, g.symm.map_zero, mul_zero, g.map_zero, add_zero] at hlast_zero
      have hlin := (mul_eq_zero.mp (show t * (algebraMap F E (c 0 + a r₀ 1 * c 1) +
          algebraMap F E (c 2) * α) = 0 by
        rw [← hlast_zero, hx_eq 0, hx_eq 1, hx_eq 2]; simp only [map_add, map_mul]; ring))
        |>.resolve_left ht0
      by_cases hc2 : c 2 = 0
      · have h01 : c 0 + a r₀ 1 * c 1 = 0 := (algebraMap F E).injective (by simpa [hc2] using hlin)
        rw [hc2, hc3, mul_zero, add_zero, mul_zero, add_zero, h01] at hc_sum
        exact absurd hc_sum zero_ne_one
      · have hc2E : algebraMap F E (c 2) ≠ 0 :=
          fun h ↦ hc2 ((algebraMap F E).injective (by simpa using h))
        exfalso; apply hα; refine ⟨-(c 0 + a r₀ 1 * c 1) / c 2, mul_left_cancel₀ hc2E ?_⟩
        rw [← map_mul, mul_div_cancel₀ _ hc2, map_neg]
        exact (eq_neg_of_add_eq_zero_right hlin).symm
    · have hc3E : algebraMap F E (c 3) ≠ 0 :=
        fun h ↦ hc3 ((algebraMap F E).injective (by simpa using h))
      have hx_ratio : ∀ j : Fin 4, x j = algebraMap F E (c j / c 3) * x 3 := fun j ↦ by
        rw [hx_eq j, hx_eq 3, map_div₀]; field_simp [hc3E]
      exfalso; refine hno (x 3) (by rw [hx_eq 3]; exact mul_ne_zero ht0 hc3E)
        (-(c 2 / c 3)) (-((c 0 + a r₀ 1 * c 1) / c 3)) ?_
      rw [hx_ratio 0, hx_ratio 1, hx_ratio 2] at hlast_zero
      rw [eq_neg_of_add_eq_zero_right hlast_zero]
      simp only [map_neg, map_div₀, map_add, map_mul]; ring

/-- **MDS sufficiency criterion for `modifiedK4Code`**: if the underlying `F`-matrix
`(I_4 | 1 | a)` generates an MDS code over `F`, `α ∉ F`, and
`g (β * g.symm x) ≠ (μ₁ * α + μ₂) * x` for all `x ≠ 0` and `μ₁, μ₂ ∈ F`, then
`IsAdditiveMDS (modifiedK4Code hn a α β g) 4`. -/
theorem isAdditiveMDS_modifiedK4Code
    {F E : Type*} [Field F] [DecidableEq F] [Field E] [Finite E] [Algebra F E]
    [DecidableEq E]
    {n : ℕ} (hn : 6 ≤ n) (a : Fin (n - 4) → Fin 4 → F) (α β : E) (g : E ≃ₗ[F] E)
    (hMDS : TauCeti.IsMDS (modifiedK4BaseMatrix hn a).generatedBy)
    (hα : α ∉ Set.range (algebraMap F E)) (hno : ∀ x : E, x ≠ 0 → ∀ μ₁ μ₂ : F,
      g (β * g.symm x) ≠ (algebraMap F E μ₁ * α + algebraMap F E μ₂) * x) :
    IsAdditiveMDS (modifiedK4Code hn a α β g) 4 := by
  classical
  rw [isAdditiveMDS_iff_forall_hammingNorm_ge (by omega : 1 ≤ 4) (by simp; omega)]
  have hinj : Function.Injective (standardFormGraphMap (modifiedK4Map hn a α β g)) :=
    fun _ _ hxy ↦ funext fun j ↦ by
      simpa [standardFormGraphMap_apply_lt] using congrFun hxy ⟨j.1, by omega⟩
  have hfin : Module.finrank F (modifiedK4Code hn a α β g) = 4 * Module.finrank F E := by
    rw [modifiedK4Code_def, standardFormCode_def, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨hfin, fun y hy hy0 ↦ ?_⟩; obtain ⟨x, rfl⟩ := mem_modifiedK4Code.mp hy
  by_contra hlt; push Not at hlt; rw [Fintype.card_fin] at hlt
  let Z : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    standardFormGraphMap (modifiedK4Map hn a α β g) x i = 0
  have hZ_card : Z.card = n - hammingNorm (standardFormGraphMap (modifiedK4Map hn a α β g) x) := by
    rw [show Z = (Finset.univ.filter fun i : Fin n ↦
        standardFormGraphMap (modifiedK4Map hn a α β g) x i ≠ 0)ᶜ by ext; simp [Z],
      Finset.card_compl, Fintype.card_fin]; rfl
  obtain ⟨S, hSZ, hS_card⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ Z.card)
  let B := modifiedK4BaseMatrix hn a; have hB_li := linearIndependent_modifiedK4BaseMatrix_row hn a
  have hB_col := (TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
    hMDS.ne_bot (Matrix.isGeneratorMatrix_generatedBy B) hB_li).mp hMDS
  have hB_dim : Module.finrank F B.generatedBy = 4 := by
    simpa using (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy B) hB_li).symm
  have hdot_lt : ∀ i : Fin n, i.1 < n - 1 → standardFormGraphMap (modifiedK4Map hn a α β g) x i =
      dotProduct (fun row ↦ algebraMap F E (B row i)) x := fun i hi ↦ by
    by_cases hi4 : i.1 < 4
    · rw [standardFormGraphMap_apply_lt _ x i hi4, dotProduct, Finset.sum_eq_single ⟨i.1, hi4⟩]
      · simp [B, modifiedK4BaseMatrix_apply, hi4]
      · intro r _ hne; simp [B, modifiedK4BaseMatrix_apply, hi4,
          show r.1 ≠ i.1 from fun h ↦ hne (Fin.ext h)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [standardFormGraphMap_apply_ge _ x i hi4, modifiedK4Map_apply]
      by_cases hi4_eq : i.1 = 4
      · simp [dotProduct, B, modifiedK4BaseMatrix_apply, hi4_eq, Fin.sum_univ_four]
      · simp [dotProduct, B, modifiedK4BaseMatrix_apply, hi4, hi4_eq, Fin.sum_univ_four,
          show i.1 - 4 ≠ 0 by omega, show (i.1 - 4) + 1 ≠ n - 4 by omega]
  have hx0 : x = 0 := by
    let lastIdx : Fin n := ⟨n - 1, by omega⟩
    by_cases hlast : lastIdx ∈ S
    · let eS' := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, Finset.card_erase_of_mem hlast,
        hS_card] : Fintype.card ↥(S.erase lastIdx) = 3)).symm
      let ιS : Fin 4 → Fin n := Fin.cons lastIdx fun r ↦ (eS' r).1
      let M₄ : Matrix (Fin 4) (Fin 4) F := fun r row ↦ B row (ιS r)
      have hM₄_li : LinearIndependent F M₄.row :=
        (hB_col (S : Set (Fin n)) (by rw [Set.ncard_coe_finset, hS_card, hB_dim])).comp
          (fun r ↦ ⟨ιS r, Fin.cases hlast (fun r ↦ Finset.erase_subset _ _ (eS' r).2) r⟩)
          fun _ _ h ↦ injective_finCons lastIdx _ (fun r ↦ Finset.ne_of_mem_erase (eS' r).2)
            (fun _ _ h ↦ eS'.injective (Subtype.ext h)) (congrArg Subtype.val h)
      let c : Fin 4 → F := M₄⁻¹.mulVec (Pi.single 0 1)
      have hM₄c : M₄.mulVec c = Pi.single 0 1 := by
        dsimp only [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M₄
          (isUnit_iff_ne_zero.mpr (det_ne_zero_of_linearIndependent_row hM₄_li)), Matrix.one_mulVec]
      let M₄E := M₄.map (algebraMap F E); let t : E := M₄E.mulVec x 0
      have hx_S' : ∀ r : Fin 3, M₄E.mulVec x r.succ = 0 := fun r ↦ by
        have hlt : (eS' r).1.1 < n - 1 := by_contra fun hge ↦ Finset.ne_of_mem_erase (eS' r).2
          (Fin.ext (by dsimp [lastIdx]; have := (eS' r).1.2; omega))
        rw [show M₄E.mulVec x r.succ = dotProduct (fun row ↦ algebraMap F E (B row (eS' r).1)) x by
            simp only [M₄E, M₄, ιS, Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦
              congrArg (fun idx ↦ algebraMap F E (B _ idx) * x _) (Fin.cons_succ _ _ r),
          ← hdot_lt (eS' r).1 hlt]
        exact (Finset.mem_filter.mp (hSZ (Finset.erase_subset _ _ (eS' r).2))).2
      have hx_eq : x = t • fun j ↦ algebraMap F E (c j) :=
        injective_mulVecLin_of_linearIndependent_row hM₄_li (funext fun r ↦ by
          change M₄E.mulVec x r = M₄E.mulVec (t • fun j ↦ algebraMap F E (c j)) r
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, show M₄E.mulVec
            (fun j ↦ algebraMap F E (c j)) r = algebraMap F E (M₄.mulVec c r) by
              simp [M₄E, Matrix.mulVec, dotProduct], hM₄c]
          refine Fin.cases ?_ (fun r' ↦ ?_) r <;> simp [t, hx_S'])
      have hlast_ge : ¬ lastIdx.1 < 4 := by dsimp [lastIdx]; omega
      let r₀ : Fin (n - 4) := ⟨lastIdx.1 - 4, by dsimp [lastIdx]; omega⟩
      have hc_sum : c 0 + a r₀ 1 * c 1 + a r₀ 2 * c 2 + a r₀ 3 * c 3 = 1 := by
        have h0 := congrFun hM₄c 0
        have hBlast : ∀ row : Fin 4, B row lastIdx = if row = 0 then 1 else a r₀ row := fun row ↦ by
          simp [B, modifiedK4BaseMatrix_apply, hlast_ge,
            show lastIdx.1 ≠ 4 by dsimp [lastIdx]; omega, r₀]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, M₄, ιS, Fin.cons_zero, hBlast,
          Pi.single_eq_same] at h0; simpa [mul_comm] using h0
      exact modifiedK4_last_zero_eq_zero hn a α β g hα hno c t x
        (fun j ↦ by simp only [hx_eq, Pi.smul_apply, smul_eq_mul]) r₀
        (by dsimp [r₀, lastIdx]; omega)
        (by dsimp [r₀, lastIdx]; omega) hc_sum (by
          rw [← standardFormGraphMap_apply_ge _ x lastIdx hlast_ge]
          exact (Finset.mem_filter.mp (hSZ hlast)).2)
    · have hlt_S : ∀ i ∈ S, i.1 < n - 1 := fun i hi ↦ by_contra fun hge ↦
        hlast ((Fin.ext (by dsimp [lastIdx]; have := i.2; omega) : i = lastIdx) ▸ hi)
      let eS : Fin 4 ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
      let M : Matrix (Fin 4) (Fin 4) F := fun r row ↦ B row (eS r).1
      have hM_li : LinearIndependent F M.row :=
        (hB_col (S : Set (Fin n)) (by rw [Set.ncard_coe_finset, hS_card, hB_dim])).comp
          eS eS.injective
      have hME_mul : (M.map (algebraMap F E)).mulVec x = 0 := funext fun r ↦ by
        rw [show (M.map (algebraMap F E)).mulVec x r =
            dotProduct (fun row ↦ algebraMap F E (B row (eS r).1)) x from rfl,
          ← hdot_lt (eS r).1 (hlt_S (eS r).1 (eS r).2)]
        exact (Finset.mem_filter.mp (hSZ (eS r).2)).2
      exact injective_mulVecLin_of_linearIndependent_row hM_li
        (by simpa [LinearMap.map_zero] using hME_mul)
  exact hy0 (funext fun i ↦ by rw [hx0, map_zero, Pi.zero_apply])

end TightnessK4

end Papers.arxiv_2209_09767
