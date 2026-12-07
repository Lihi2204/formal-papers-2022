module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Panasenko, "On radicals of Novikov
   algebras", arXiv:2212.13358 (v2), https://arxiv.org/abs/2212.13358, DOI:
   https://doi.org/10.1080/00927872.2023.2235420. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13358.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Shestakov–Zhang Theorems for Novikov Algebras

Characteristic-free formalization of the Shestakov–Zhang results cited in Panasenko's
"On radicals of Novikov algebras" (`arXiv:2212.13358v2`): minimal ideal dichotomy and simplicity of
the heart in class `ℬ`, equivalence of solvability, right-nilpotency, and nilpotency of `⊤ * ⊤`,
solvability permanence, and equality `baerRadical F A = solvableRadical F A` in finite dimension.

## Main declarations

- `isSimple_or_sq_eq_bot_of_minimal_ideal`, `isSimple_heart_of_inClassB`
- `isTwoSidedIdealSubmodule_rightPower`, `rightPower_antitone`, `derivedSeries_le_rightPower`,
  `isSolvable_of_isRightNilpotent`, `isNilpotent_square_of_isRightNilpotent`,
  `isRightNilpotent_of_isSolvable`, `isSolvable_iff_isRightNilpotent`,
  `isSolvable_iff_isNilpotent_square`
- `isSolvable_subalgebra`, `isSolvable_ideal`, `isSolvable_quotient`,
  `isSolvable_of_ideal_and_quotient`, `isSolvable_sup_ideals`, `isSolvable_solvableRadical`,
  `isSemiprimeAlgebra_quotient_solvableRadical`,
  `baerRadical_eq_solvableRadical_of_finiteDimensional`

## Source correspondence

- `main.tex` (`arXiv:2212.13358v2`, `\cite{ShestZhang}` in
  Introduction and Sections 3–4).

## Formalization Notes

None.
-/

public section


open scoped NonUnitalAlgEquiv
namespace Papers.arxiv_2212_13358

open NonAssocAlgebra NonAssocRing

section Helpers
section RingHelpers
variable {F A : Type*} [CommRing F] [NonUnitalNonAssocRing A] [Module F A]

private lemma coe_add_ideal {I : AlgIdeal F A} (x y : ↥I) :
    ((x + y : ↥I) : A) = (x : A) + (y : A) := by
  rw [← AlgIdeal.subtypeHom_apply I, map_add, AlgIdeal.subtypeHom_apply, AlgIdeal.subtypeHom_apply]

private lemma coe_sub_ideal {I : AlgIdeal F A} (x y : ↥I) :
    ((x - y : ↥I) : A) = (x : A) - (y : A) := by
  rw [← AlgIdeal.subtypeHom_apply I, map_sub, AlgIdeal.subtypeHom_apply, AlgIdeal.subtypeHom_apply]

private lemma coe_smul_ideal {I : AlgIdeal F A} (r : F) (x : ↥I) :
    ((r • x : ↥I) : A) = r • (x : A) := by
  rw [← AlgIdeal.subtypeHom_apply I, map_smul, AlgIdeal.subtypeHom_apply]

private lemma subtypeHom_map_top (I : AlgIdeal F A) :
    (⊤ : Submodule F ↥I).map (nonUnitalAlgHomToLinearMap I.subtypeHom) = I.toSubmodule := by
  rw [Submodule.map_top]; ext x
  simp only [LinearMap.mem_range, nonUnitalAlgHomToLinearMap_apply, AlgIdeal.subtypeHom_apply,
    AlgIdeal.mem_toSubmodule]
  exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

private lemma span_left_mul_mem [SMulCommClass F A A] {S : Set A} {M : Submodule F A} {a y : A}
    (hy : y ∈ Submodule.span F S) (hS : ∀ w ∈ S, a * w ∈ M) : a * y ∈ M :=
  Submodule.span_induction hS (by rw [mul_zero]; exact M.zero_mem)
    (fun _ _ _ _ hu hv ↦ by rw [mul_add]; exact M.add_mem hu hv)
    (fun r _ _ hu ↦ by rw [mul_smul_comm]; exact M.smul_mem r hu) hy

private lemma span_right_mul_mem [IsScalarTower F A A] {S : Set A} {M : Submodule F A} {y a : A}
    (hy : y ∈ Submodule.span F S) (hS : ∀ w ∈ S, w * a ∈ M) : y * a ∈ M :=
  Submodule.span_induction hS (by rw [zero_mul]; exact M.zero_mem)
    (fun _ _ _ _ hu hv ↦ by rw [add_mul]; exact M.add_mem hu hv)
    (fun r _ _ hu ↦ by rw [smul_mul_assoc]; exact M.smul_mem r hu) hy
end RingHelpers

section HomHelpers
variable {F A B : Type*} [CommSemiring F] [NonUnitalNonAssocSemiring A]
  [NonUnitalNonAssocSemiring B] [Module F A] [Module F B]

private lemma mulSubmodule_map_hom (f : A →ₙₐ[F] B) (I J : Submodule F A) :
    (mulSubmodule F I J).map (nonUnitalAlgHomToLinearMap f) =
      mulSubmodule F (I.map (nonUnitalAlgHomToLinearMap f))
        (J.map (nonUnitalAlgHomToLinearMap f)) := by
  rw [mulSubmodule_def, mulSubmodule_def, Submodule.map_span]; congr 1; ext b
  simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.mem_map, nonUnitalAlgHomToLinearMap_apply]
  exact ⟨fun ⟨_, ⟨x, hx, y, hy, rfl⟩, h⟩ ↦
      ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, h ▸ map_mul f x y⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨x * y, ⟨x, hx, y, hy, rfl⟩, h ▸ map_mul f x y⟩⟩

private lemma eq_bot_of_map_le_bot {f : A →ₙₐ[F] B} (hf : Function.Injective f) {S : Submodule F A}
    (hle : S.map (nonUnitalAlgHomToLinearMap f) ≤ ⊥) : S = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx; have hfx := hle (Submodule.mem_map_of_mem hx)
  rw [Submodule.mem_bot, nonUnitalAlgHomToLinearMap_apply, ← map_zero f] at hfx; exact hf hfx

private lemma derivedSeries_map_of_surjective (f : A →ₙₐ[F] B) (hf : Function.Surjective f)
    (m : ℕ) : (derivedSeries F A m).map (nonUnitalAlgHomToLinearMap f) = derivedSeries F B m := by
  induction m with
  | zero =>
    rw [derivedSeries_zero, derivedSeries_zero, Submodule.map_top, LinearMap.range_eq_top]
    intro y; obtain ⟨x, rfl⟩ := hf y; exact ⟨x, nonUnitalAlgHomToLinearMap_apply f x⟩
  | succ m ih => rw [derivedSeries_succ, derivedSeries_succ, mulSubmodule_map_hom, ih]
end HomHelpers
end Helpers

/-! ### 1. Minimal ideal dichotomy and simplicity of the heart -/

section MinimalIdeal

private lemma mul_mul_eq_leftPreLie {A : Type*} [LeftPreLieRing A] (x y z : A) :
    x * (y * z) = (x * y) * z - (y * x) * z + y * (x * z) := by
  have h := LeftPreLieRing.assoc_symm x y z; simp only [associator_apply] at h
  rw [← sub_zero ((x * y) * z - (y * x) * z + y * (x * z)), ← sub_eq_zero.mpr h]; abel

section MinimalPrivate
variable {F A : Type*} [CommRing F] [LeftNovikovRing A] [LeftNovikovAlgebra F A]

private def stepIdeal {I : AlgIdeal F A} (L : AlgIdeal F ↥I) : AlgIdeal F ↥I where
  toSubmodule := Submodule.span F {y : ↥I | y ∈ L ∨
    (∃ x ∈ L, ∃ a : A, (y : A) = (x : A) * a) ∨ (∃ a : A, ∃ x ∈ L, (y : A) = a * (x : A))}
  mul_mem_left' i {y} hy := span_left_mul_mem hy fun w hw ↦ by
    rcases hw with hwL | ⟨x, hx, a, hwa⟩ | ⟨a, x, hx, hwa⟩
    · exact Submodule.subset_span (Or.inl (L.mul_mem_left i hwL))
    · rw [show i * w = ⟨(i * x).1 * a, I.mul_mem_right a (i * x).2⟩ -
          ⟨(x * i).1 * a, I.mul_mem_right a (x * i).2⟩ + x * ⟨i.1 * a, I.mul_mem_right a i.2⟩ from
        Subtype.ext <| by
          rw [coe_add_ideal, coe_sub_ideal]; simp only [AlgIdeal.coe_mul, hwa]
          exact mul_mul_eq_leftPreLie i.1 x.1 a]
      exact Submodule.add_mem _ (Submodule.sub_mem _
        (Submodule.subset_span (Or.inr (Or.inl ⟨i * x, L.mul_mem_left i hx, a, rfl⟩)))
        (Submodule.subset_span (Or.inr (Or.inl ⟨x * i, L.mul_mem_right i hx, a, rfl⟩))))
        (Submodule.subset_span (Or.inl (L.mul_mem_right _ hx)))
    · rw [show i * w = ⟨i.1 * a, I.mul_mem_right a i.2⟩ * x -
          ⟨a * i.1, I.mul_mem_left a i.2⟩ * x + ⟨a * (i * x).1, I.mul_mem_left a (i * x).2⟩ from
        Subtype.ext <| by
          rw [coe_add_ideal, coe_sub_ideal]; simp only [AlgIdeal.coe_mul, hwa]
          exact mul_mul_eq_leftPreLie i.1 a x.1]
      exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.subset_span (Or.inl
        (L.mul_mem_left _ hx))) (Submodule.subset_span (Or.inl (L.mul_mem_left _ hx))))
        (Submodule.subset_span (Or.inr (Or.inr ⟨a, i * x, L.mul_mem_left i hx, rfl⟩)))
  mul_mem_right' {y} i hy := span_right_mul_mem hy fun w hw ↦ by
    rcases hw with hwL | ⟨x, hx, a, hwa⟩ | ⟨a, x, hx, hwa⟩
    · exact Submodule.subset_span (Or.inl (L.mul_mem_right i hwL))
    · rw [show w * i = ⟨(x * i).1 * a, I.mul_mem_right a (x * i).2⟩ from Subtype.ext <| by
        simp only [AlgIdeal.coe_mul, hwa, LeftNovikovRing.mul_right_comm]]
      exact Submodule.subset_span (Or.inr (Or.inl ⟨x * i, L.mul_mem_right i hx, a, rfl⟩))
    · rw [show w * i = ⟨a * i.1, I.mul_mem_left a i.2⟩ * x from Subtype.ext <| by
        simp only [AlgIdeal.coe_mul, hwa, LeftNovikovRing.mul_right_comm]]
      exact Submodule.subset_span (Or.inl (L.mul_mem_left _ hx))

private def stepIter {I : AlgIdeal F A} (M : AlgIdeal F ↥I) : ℕ → AlgIdeal F ↥I
  | 0 => M | k + 1 => stepIdeal (stepIter M k)

private lemma novikov_step_right_sq (x a i₁ i₂ : A) :
    (x * a) * (i₁ * i₂) = (i₁ * a) * (x * i₂) - (a * i₁) * (x * i₂) -
      ((i₁ * i₂) * a) * x + (x * (a * i₂)) * i₁ + ((a * i₂) * x) * i₁ := by
  have h1 := congrArg (· * a) (LeftPreLieRing.assoc_symm i₁ x i₂)
  have h2 := congrArg (· * i₁) (LeftPreLieRing.assoc_symm x a i₂)
  simp only [associator_apply, sub_mul] at h1 h2
  rw [LeftNovikovRing.mul_right_comm i₁ (x * i₂) a, LeftNovikovRing.mul_right_comm i₁ x i₂,
    LeftNovikovRing.mul_right_comm (i₁ * i₂) x a, LeftNovikovRing.mul_right_comm x i₁ i₂,
    LeftNovikovRing.mul_right_comm (x * i₂) i₁ a, LeftNovikovRing.mul_right_comm x i₂ a] at h1
  rw [LeftNovikovRing.mul_right_comm a x i₂, LeftNovikovRing.mul_right_comm a (x * i₂) i₁] at h2
  rw [LeftNovikovRing.mul_right_comm x a (i₁ * i₂)]
  have h0 := congrArg₂ (· + ·) (sub_eq_zero.mpr h1) (sub_eq_zero.mpr h2)
  rw [add_zero] at h0; exact eq_of_sub_eq_zero (by rw [← h0]; abel)

private lemma stepIdeal_mul_sq_mem {I : AlgIdeal F A} {L : AlgIdeal F ↥I} {y : ↥I}
    (hy : y ∈ stepIdeal L) (i₁ i₂ : ↥I) : y * (i₁ * i₂) ∈ L :=
  span_right_mul_mem (hy : y ∈ (stepIdeal L).toSubmodule) fun w hw ↦ by
    rcases hw with hwL | ⟨x, hx, a, hwa⟩ | ⟨a, x, hx, hwa⟩
    · exact L.mul_mem_right (i₁ * i₂) hwL
    · rw [show w * (i₁ * i₂) = ⟨i₁.1 * a, I.mul_mem_right a i₁.2⟩ * (x * i₂) -
          ⟨a * i₁.1, I.mul_mem_left a i₁.2⟩ * (x * i₂) -
          ⟨(i₁.1 * i₂.1) * a, I.mul_mem_right a (i₁ * i₂).2⟩ * x +
          (x * ⟨a * i₂.1, I.mul_mem_left a i₂.2⟩) * i₁ +
          (⟨a * i₂.1, I.mul_mem_left a i₂.2⟩ * x) * i₁ from Subtype.ext <| by
        simp only [coe_add_ideal, coe_sub_ideal, AlgIdeal.coe_mul, hwa]
        exact novikov_step_right_sq x.1 a i₁.1 i₂.1]
      exact L.add_mem (L.add_mem (L.sub_mem (L.sub_mem
        (L.mul_mem_left _ (L.mul_mem_right i₂ hx)) (L.mul_mem_left _ (L.mul_mem_right i₂ hx)))
        (L.mul_mem_left _ hx)) (L.mul_mem_right i₁ (L.mul_mem_right _ hx)))
        (L.mul_mem_right i₁ (L.mul_mem_left _ hx))
    · rw [show w * (i₁ * i₂) = ⟨a * (i₁.1 * i₂.1), I.mul_mem_left a (i₁ * i₂).2⟩ * x from
        Subtype.ext <| by simp only [AlgIdeal.coe_mul, hwa, LeftNovikovRing.mul_right_comm]]
      exact L.mul_mem_left _ hx

private lemma sq_mul_stepIdeal_mem {I : AlgIdeal F A} {L : AlgIdeal F ↥I} {y : ↥I}
    (hy : y ∈ stepIdeal L) (i₁ i₂ : ↥I) : (i₁ * i₂) * y ∈ L :=
  span_left_mul_mem (hy : y ∈ (stepIdeal L).toSubmodule) fun w hw ↦ by
    rcases hw with hwL | ⟨x, hx, a, hwa⟩ | ⟨a, x, hx, hwa⟩
    · exact L.mul_mem_left (i₁ * i₂) hwL
    · have hstep := stepIdeal_mul_sq_mem
        (Submodule.subset_span (Or.inr (Or.inl ⟨x, hx, a, hwa⟩))) i₁ i₂
      rw [show (i₁ * i₂) * w = ⟨(i₁.1 * i₂.1) * a, I.mul_mem_right a (i₁ * i₂).2⟩ * x -
          w * (i₁ * i₂) + x * ⟨(i₁.1 * i₂.1) * a, I.mul_mem_right a (i₁ * i₂).2⟩ from
        Subtype.ext <| by
          simp only [coe_add_ideal, coe_sub_ideal, AlgIdeal.coe_mul, hwa]
          rw [LeftNovikovRing.mul_right_comm (i₁.1 * i₂.1) a x.1,
            LeftNovikovRing.mul_right_comm x.1 a (i₁.1 * i₂.1)]
          exact mul_mul_eq_leftPreLie (i₁.1 * i₂.1) x.1 a]
      exact L.add_mem (L.sub_mem (L.mul_mem_left _ hx) hstep) (L.mul_mem_right _ hx)
    · have ha1 := LeftPreLieRing.assoc_symm (i₁.1 * i₂.1) a x.1
      have ha2 := LeftPreLieRing.assoc_symm a (i₁.1 * x.1) i₂.1
      simp only [associator_apply] at ha1 ha2
      have hrc1 : (i₁.1 * i₂.1) * x.1 = (i₁.1 * x.1) * i₂.1 :=
        LeftNovikovRing.mul_right_comm i₁.1 i₂.1 x.1
      rw [LeftNovikovRing.mul_right_comm a (i₁.1 * x.1) i₂.1,
        LeftNovikovRing.mul_right_comm (i₁.1 * x.1) a i₂.1, ← hrc1,
        LeftNovikovRing.mul_right_comm (i₁.1 * i₂.1) x.1 a] at ha2
      have hsum := congrArg₂ (· + ·) (sub_eq_zero.mpr ha1.symm) (sub_eq_zero.mpr ha2.symm)
      rw [add_zero] at hsum
      rw [show (i₁ * i₂) * w = ⟨a * i₂.1, I.mul_mem_left a i₂.2⟩ * (i₁ * x) +
          (i₁ * x) * ⟨a * i₂.1, I.mul_mem_left a i₂.2⟩ -
          ⟨a * (i₁.1 * i₂.1), I.mul_mem_left a (i₁ * i₂).2⟩ * x from Subtype.ext <| by
        simp only [coe_add_ideal, coe_sub_ideal, AlgIdeal.coe_mul, hwa]
        exact eq_of_sub_eq_zero (by rw [← hsum]; abel)]
      exact L.sub_mem (L.add_mem (L.mul_mem_left _ (L.mul_mem_left i₁ hx))
        (L.mul_mem_right _ (L.mul_mem_left i₁ hx))) (L.mul_mem_left _ hx)

private lemma top_eq_span_mul_of_idem {H : AlgIdeal F A} (hHH : H * H = H) (Q : Submodule F ↥H)
    (hQ : ∀ u v : ↥H, u * v ∈ Q) : Q = ⊤ := by
  have hle : (H * H).toSubmodule ≤ Q.map (nonUnitalAlgHomToLinearMap H.subtypeHom) := by
    rw [AlgIdeal.toSubmodule_mul, mulSubmodule_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    refine Submodule.mem_map.mpr ⟨⟨x, hx⟩ * ⟨y, hy⟩, hQ ⟨x, hx⟩ ⟨y, hy⟩, ?_⟩
    rw [nonUnitalAlgHomToLinearMap_apply, AlgIdeal.subtypeHom_apply]; rfl
  rw [hHH] at hle; refine eq_top_iff.mpr fun z _ ↦ ?_
  rcases Submodule.mem_map.mp (hle z.2) with ⟨w, hwQ, hwz⟩
  rw [nonUnitalAlgHomToLinearMap_apply, AlgIdeal.subtypeHom_apply] at hwz
  exact (Subtype.ext hwz : w = z) ▸ hwQ

end MinimalPrivate

private def mulClosureSubmodule {F H : Type*} [CommRing F] [NonUnitalNonAssocRing H]
    [Module F H] [IsScalarTower F H H] [SMulCommClass F H H] (L : AlgIdeal F H) (x : H) :
    Submodule F H where
  carrier := {u : H | x * u ∈ L ∧ u * x ∈ L}
  add_mem' h₁ h₂ :=
    ⟨by rw [mul_add]; exact L.add_mem h₁.1 h₂.1, by rw [add_mul]; exact L.add_mem h₁.2 h₂.2⟩
  zero_mem' := ⟨by rw [mul_zero]; exact L.zero_mem, by rw [zero_mul]; exact L.zero_mem⟩
  smul_mem' r _ h :=
    ⟨by rw [mul_smul_comm]; exact L.smul_mem r h.1, by rw [smul_mul_assoc]; exact L.smul_mem r h.2⟩

private lemma isSimpleRing_of_isSimple {F B : Type*} [CommRing F]
    [NonUnitalNonAssocRing B] [Module F B] [IsScalarTower F B B] [SMulCommClass F B B]
    (hB : IsSimple F B) : IsSimpleRing B := by
  rw [isSimple_iff] at hB; rcases hB with ⟨⟨x₀, y₀, hxy₀⟩, hsimp⟩
  have hnt : Nontrivial B := ⟨⟨x₀ * y₀, 0, hxy₀⟩⟩
  refine IsSimpleRing.of_eq_bot_or_eq_top fun J ↦ ?_
  let L : AlgIdeal F B :=
    { carrier := {x : B | x ∈ J ∧ ∀ c : F, c • x ∈ J}
      add_mem' := fun hu hv ↦
        ⟨J.add_mem hu.1 hv.1, fun c ↦ by rw [smul_add]; exact J.add_mem (hu.2 c) (hv.2 c)⟩
      zero_mem' := ⟨J.zero_mem, fun _ ↦ by rw [smul_zero]; exact J.zero_mem⟩
      smul_mem' := fun r _ hx ↦ ⟨hx.2 r, fun c ↦ by rw [smul_smul]; exact hx.2 (c * r)⟩
      mul_mem_left' := fun a _ hx ↦ ⟨J.mul_mem_left a _ hx.1,
        fun c ↦ by rw [← smul_mul_assoc]; exact J.mul_mem_left (c • a) _ hx.1⟩
      mul_mem_right' := fun a hx ↦ ⟨J.mul_mem_right _ a hx.1,
        fun c ↦ by rw [← mul_smul_comm]; exact J.mul_mem_right _ (c • a) hx.1⟩ }
  rcases hsimp L.toSubmodule L.isTwoSidedIdealSubmodule_toSubmodule with hLbot | hLtop
  · left
    let ann : AlgIdeal F B :=
      { toSubmodule := annihilator F B
        mul_mem_left' := fun a _ hx _ ↦ by have h := (mem_annihilator_iff.mp hx) a; simp [h.2]
        mul_mem_right' := fun a hx _ ↦ by have h := (mem_annihilator_iff.mp hx) a; simp [h.1] }
    have hann_bot : ann.toSubmodule = ⊥ :=
      (hsimp ann.toSubmodule ann.isTwoSidedIdealSubmodule_toSubmodule).resolve_right fun htop ↦
        hxy₀ (((mem_annihilator_iff.mp (htop ▸ Submodule.mem_top : x₀ ∈ ann.toSubmodule)) y₀).1)
    ext j; simp only [TwoSidedIdeal.mem_bot]; refine ⟨fun hj ↦ ?_, fun hj ↦ hj ▸ J.zero_mem⟩
    have hj_ann : j ∈ ann.toSubmodule := mem_annihilator_iff.mpr fun a ↦
      ⟨(Submodule.mem_bot F).mp (hLbot ▸ (⟨J.mul_mem_right j a hj, fun c ↦ by
          rw [← mul_smul_comm]; exact J.mul_mem_right j (c • a) hj⟩ : j * a ∈ L.toSubmodule)),
       (Submodule.mem_bot F).mp (hLbot ▸ (⟨J.mul_mem_left a j hj, fun c ↦ by
          rw [← smul_mul_assoc]; exact J.mul_mem_left (c • a) j hj⟩ : a * j ∈ L.toSubmodule))⟩
    exact (Submodule.mem_bot F).mp (hann_bot ▸ hj_ann)
  · right; ext x; simp only [TwoSidedIdeal.mem_top, iff_true]
    exact (hLtop ▸ Submodule.mem_top : x ∈ L.toSubmodule).1

/-- **Shestakov–Zhang minimal ideal dichotomy**: over any commutative ring `F`, a minimal nonzero
two-sided ideal `H` of a Novikov `F`-algebra `A` either satisfies `H * H = ⊥` or is a simple
algebra (and simple ring). -/
theorem isSimple_or_sq_eq_bot_of_minimal_ideal {F A : Type*} [CommRing F]
    [LeftNovikovRing A] [LeftNovikovAlgebra F A] {H : AlgIdeal F A}
    (hH_ne : H ≠ ⊥) (hH_min : ∀ K : AlgIdeal F A, K ≤ H → K = ⊥ ∨ K = H) :
    H * H = ⊥ ∨ (NonAssocAlgebra.IsSimple F ↥H ∧ IsSimpleRing ↥H) := by
  classical
  rcases hH_min (H * H) AlgIdeal.mul_le_left with hbot | hidem
  · exact Or.inl hbot
  · right
    have hnz : IsNonZeroMul ↥H := by
      have hne : H * H ≠ ⊥ := hidem.symm ▸ hH_ne
      rw [ne_eq, AlgIdeal.mul_eq_bot_iff] at hne; push Not at hne
      rcases hne with ⟨x, hx, y, hy, hxy⟩
      exact ⟨⟨x, hx⟩, ⟨y, hy⟩, fun h0 ↦ hxy (congrArg Subtype.val h0)⟩
    have hsimp : IsSimple F ↥H := by
      rw [isSimple_iff]; refine ⟨hnz, fun S hS ↦ ?_⟩
      let M : AlgIdeal F ↥H := AlgIdeal.mkOfIsTwoSided S hS
      by_cases hM : M = ⊥
      · left; exact (AlgIdeal.toSubmodule_mkOfIsTwoSided S hS).symm.trans <| by
          change M.toSubmodule = ⊥; rw [hM, AlgIdeal.toSubmodule_bot]
      · right
        have hmono : Monotone (stepIter M) :=
          monotone_nat_of_le_succ fun _ _ hx ↦ Submodule.subset_span (Or.inl hx)
        have hsq_step : ∀ k (y : ↥H), y ∈ stepIter M (k + 1) →
            ∀ u : ↥H, y * u ∈ stepIter M k ∧ u * y ∈ stepIter M k := fun k y hy u ↦
          ((top_eq_span_mul_of_idem hidem (mulClosureSubmodule (stepIter M k) y)
            fun a b ↦ ⟨stepIdeal_mul_sq_mem hy a b, sq_mul_stepIdeal_mem hy a b⟩) ▸
              Submodule.mem_top : u ∈ mulClosureSubmodule (stepIter M k) y)
        have habsorb : ∀ k (x : ↥H), x ∈ stepIter M k → ∀ u : ↥H, x * u ∈ M ∧ u * x ∈ M := by
          intro k; induction k with
          | zero => intro x hx u; exact ⟨M.mul_mem_right u hx, M.mul_mem_left u hx⟩
          | succ k ih =>
            intro x hx u
            exact ((top_eq_span_mul_of_idem hidem (mulClosureSubmodule M x) fun a b ↦ by
              have hxa := (hsq_step k x hx a).1; have hax := (hsq_step k x hx a).2
              refine ⟨?_, by rw [LeftNovikovRing.mul_right_comm]; exact (ih _ hax b).1⟩
              rw [mul_mul_eq_leftPreLie]
              exact M.add_mem (M.sub_mem (ih _ hxa b).1 (ih _ hax b).1)
                (ih _ (hsq_step k x hx b).1 a).2) ▸ Submodule.mem_top :
                u ∈ mulClosureSubmodule M x)
        let U : AlgIdeal F ↥H := ⨆ k : ℕ, stepIter M k
        have hmem_U : ∀ x : ↥H, x ∈ U ↔ ∃ k : ℕ, x ∈ stepIter M k := fun x ↦ by
          rw [← AlgIdeal.mem_toSubmodule, AlgIdeal.toSubmodule_iSup]
          exact Submodule.mem_iSup_of_directed _ (Monotone.directed_le fun _ _ h ↦ hmono h)
        have hL : ∀ (a : A), ∀ x ∈ U, (⟨a * x.1, H.mul_mem_left a x.2⟩ : ↥H) ∈ U := fun a x hx ↦
          let ⟨k, hk⟩ := (hmem_U x).mp hx
          (hmem_U _).mpr ⟨k + 1, Submodule.subset_span (Or.inr (Or.inr ⟨a, x, hk, rfl⟩))⟩
        have hR : ∀ (x : ↥H), x ∈ U → ∀ (a : A), (⟨x.1 * a, H.mul_mem_right a x.2⟩ : ↥H) ∈ U :=
          fun x hx a ↦ let ⟨k, hk⟩ := (hmem_U x).mp hx
          (hmem_U _).mpr ⟨k + 1, Submodule.subset_span (Or.inr (Or.inl ⟨x, hk, a, rfl⟩))⟩
        let K : AlgIdeal F A := AlgIdeal.ofSubIdeal U hL hR
        have hK_ne : K ≠ ⊥ := by
          rw [AlgIdeal.eq_bot_iff] at hM; push Not at hM
          rw [ne_eq, AlgIdeal.eq_bot_iff]; push Not; rcases hM with ⟨x, hxM, hx0⟩
          exact ⟨x.1, AlgIdeal.mem_ofSubIdeal.mpr ⟨x.2, (hmem_U x).mpr ⟨0, hxM⟩⟩,
            fun h0 ↦ hx0 (Subtype.ext h0)⟩
        have hU_top : U = ⊤ := by
          have h1 := AlgIdeal.restrict_ofSubIdeal U hL hR; change AlgIdeal.restrict H K = U at h1
          rw [(hH_min K (AlgIdeal.ofSubIdeal_le U hL hR)).resolve_left hK_ne,
            AlgIdeal.restrict_self] at h1
          exact h1.symm
        exact (AlgIdeal.toSubmodule_mkOfIsTwoSided S hS).symm.trans <|
          top_eq_span_mul_of_idem hidem M.toSubmodule fun u v ↦ by
            rcases (hmem_U u).mp (hU_top ▸ AlgIdeal.mem_top u) with ⟨k, hk⟩
            exact (habsorb k u hk v).1
    exact ⟨hsimp, isSimpleRing_of_isSimple hsimp⟩

/-- The heart `heart F A` of any Novikov algebra `A` in class `ℬ` is a simple algebra (and simple
ring). -/
theorem isSimple_heart_of_inClassB {F A : Type*} [CommRing F] [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] (hB : InClassB F A) :
    NonAssocAlgebra.IsSimple F ↥(heart F A) ∧ IsSimpleRing ↥(heart F A) := by
  classical
  rw [inClassB_iff, hasIdempotentHeart_iff, isSubdirectlyIrreducible_iff] at hB
  have hmin : ∀ K : AlgIdeal F A, K ≤ heart F A → K = ⊥ ∨ K = heart F A := fun K hKH ↦
    if hK : K = ⊥ then Or.inl hK else Or.inr (le_antisymm hKH (heart_le_of_ne_bot hK))
  rcases isSimple_or_sq_eq_bot_of_minimal_ideal hB.1 hmin with hbot | hsimp
  · exact absurd (hB.2.symm.trans hbot) hB.1
  · exact hsimp

end MinimalIdeal

/-! ### 2. Shestakov–Zhang solvability equivalence -/

section ShestakovZhangEquiv

/-- Every right power `rightPower F A k` of a Novikov `F`-algebra is a two-sided ideal
submodule. -/
theorem isTwoSidedIdealSubmodule_rightPower (F A : Type*) [CommRing F] [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] (k : ℕ) :
    IsTwoSidedIdealSubmodule F (rightPower F A k) := by
  induction k with
  | zero => exact (isTwoSidedIdealSubmodule_top F : IsTwoSidedIdealSubmodule F (rightPower F A 0))
  | succ k ih =>
    rcases k with _ | k
    · rw [rightPower_one]; exact isTwoSidedIdealSubmodule_top F
    · rw [rightPower_succ F A (by omega), mulSubmodule_def]
      refine ⟨fun a z hz ↦ span_left_mul_mem hz fun _ hw ↦ ?_,
        fun z hz a ↦ span_right_mul_mem hz fun _ hw ↦ ?_⟩
      · rcases hw with ⟨r, hr, b, _, rfl⟩; rw [mul_mul_eq_leftPreLie]
        exact Submodule.add_mem _ (Submodule.sub_mem _
          (Submodule.subset_span ⟨a * r, ih.1 a r hr, b, Submodule.mem_top, rfl⟩)
          (Submodule.subset_span ⟨r * a, ih.2 r hr a, b, Submodule.mem_top, rfl⟩))
          (Submodule.subset_span ⟨r, hr, a * b, Submodule.mem_top, rfl⟩)
      · rcases hw with ⟨r, hr, b, _, rfl⟩; rw [LeftNovikovRing.mul_right_comm]
        exact Submodule.subset_span ⟨r * a, ih.2 r hr a, b, Submodule.mem_top, rfl⟩

/-- Right powers form a descending chain for indices `≥ 1` in any Novikov algebra. -/
theorem rightPower_antitone (F A : Type*) [CommRing F] [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    rightPower F A n ≤ rightPower F A m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    refine le_trans ?_ ih
    rw [show m + (d + 1) = (m + d) + 1 by omega, rightPower_succ F A (by omega),
      mulSubmodule_le_iff]
    exact fun x hx a _ ↦ (isTwoSidedIdealSubmodule_rightPower F A (m + d)).2 x hx a

/-- The `m`-th derived term is contained in the `(m + 1)`-th right power in any Novikov
algebra. -/
theorem derivedSeries_le_rightPower (F A : Type*) [CommRing F] [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] (m : ℕ) :
    derivedSeries F A m ≤ rightPower F A (m + 1) := by
  induction m with
  | zero => simp [derivedSeries_zero, rightPower_one]
  | succ m ih =>
    rw [derivedSeries_succ, rightPower_succ F A (by omega)]; exact mulSubmodule_mono ih le_top

/-- Every right-nilpotent Novikov algebra is solvable. -/
theorem isSolvable_of_isRightNilpotent {F A : Type*} [CommRing F] [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] (h : IsRightNilpotent F A) : IsSolvable F A := by
  rcases h with ⟨k, hk, hbot⟩; refine ⟨k - 1, le_bot_iff.mp ?_⟩
  have hle := derivedSeries_le_rightPower F A (k - 1); rwa [Nat.sub_add_cancel hk, hbot] at hle

/-- If a Novikov algebra `A` is right-nilpotent, then its square `⊤ * ⊤` is nilpotent. -/
theorem isNilpotent_square_of_isRightNilpotent {F A : Type*} [CommRing F] [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] (h : IsRightNilpotent F A) :
    IsNilpotent F ↥(⊤ * ⊤ : AlgIdeal F A) := by
  let B : AlgIdeal F A := ⊤ * ⊤
  have hB_left : ∀ {k : ℕ}, 1 ≤ k →
      mulSubmodule F B.toSubmodule (rightPower F A k) ≤ rightPower F A (k + 1) := by
    intro k hk; rw [mulSubmodule_le_iff]; intro b hb u hu
    rw [AlgIdeal.toSubmodule_mul, AlgIdeal.toSubmodule_top, mulSubmodule_def] at hb
    refine span_right_mul_mem hb fun _ hw ↦ ?_; rcases hw with ⟨x, _, y, _, rfl⟩
    rw [LeftNovikovRing.mul_right_comm, rightPower_succ F A hk]
    exact mul_mem_mulSubmodule ((isTwoSidedIdealSubmodule_rightPower F A k).1 x u hu)
      Submodule.mem_top
  have hpow : ∀ (d n : ℕ), 2 ^ d ≤ n →
      (lowerPower F ↥B n).map (nonUnitalAlgHomToLinearMap B.subtypeHom) ≤
        rightPower F A (d + 2) := by
    intro d; induction d with
    | zero =>
      intro n _; rw [zero_add, Submodule.map_le_iff_le_comap]; intro x _
      rw [Submodule.mem_comap, nonUnitalAlgHomToLinearMap_apply, AlgIdeal.subtypeHom_apply,
        rightPower_succ F A le_rfl, rightPower_one,
        ← AlgIdeal.toSubmodule_top (F := F) (A := A), ← AlgIdeal.toSubmodule_mul]
      exact x.2
    | succ d ih =>
      intro n hn
      have h2n : 2 ≤ n := le_trans (Nat.le_self_pow (Nat.succ_ne_zero d) 2) hn
      rw [lowerPower_eq_iSup F ↥B h2n, Submodule.map_iSup]; refine iSup_le fun i ↦ ?_
      rw [Submodule.map_iSup]; refine iSup_le fun hi ↦ ?_; simp only [Finset.mem_Ico] at hi
      rw [mulSubmodule_map_hom]
      have htop_map : ∀ k, (lowerPower F ↥B k).map (nonUnitalAlgHomToLinearMap B.subtypeHom) ≤
          B.toSubmodule := fun k ↦ (Submodule.map_mono le_top).trans_eq (subtypeHom_map_top B)
      have hsplit : 2 ^ d ≤ i ∨ 2 ^ d ≤ n - i := by
        set p := 2 ^ d; have : 2 ^ (d + 1) = p + p := by rw [pow_succ, mul_two]
        omega
      rcases hsplit with hleft | hright
      · exact (mulSubmodule_mono (ih i hleft) (htop_map (n - i))).trans <| by
          rw [rightPower_succ F A (by omega)]; exact mulSubmodule_mono le_rfl le_top
      · exact (mulSubmodule_mono (htop_map i) (ih (n - i) hright)).trans (hB_left (by omega))
  rcases h with ⟨k, hk, hbot⟩
  refine ⟨2 ^ k, Nat.one_le_pow k 2 (by omega), eq_bot_of_map_le_bot B.subtypeHom_injective ?_⟩
  exact (hpow k (2 ^ k) le_rfl).trans ((rightPower_antitone F A hk (by omega)).trans_eq hbot)

private lemma novikov_four_mul_identity {A : Type*} [LeftNovikovRing A] (u c d e : A) :
    ((u * c) * d) * e = (u * d) * (c * e) + (u * e) * (c * d) - u * ((c * d) * e) := by
  have ha1 := LeftPreLieRing.assoc_symm u (c * d) e
  have ha2 := LeftPreLieRing.assoc_symm c u e
  simp only [associator_apply] at ha1 ha2
  have ha2d := congrArg (· * d) ha2; simp only [sub_mul] at ha2d
  rw [LeftNovikovRing.mul_right_comm u (c * d) e, LeftNovikovRing.mul_right_comm c d u,
    LeftNovikovRing.mul_right_comm (c * u) d e, LeftNovikovRing.mul_right_comm c d (u * e)] at ha1
  rw [LeftNovikovRing.mul_right_comm (u * c) e d] at ha2d
  rw [LeftNovikovRing.mul_right_comm u (c * e) d] at ha2d
  rw [← add_zero ((u * d) * (c * e) + (u * e) * (c * d) - u * ((c * d) * e)),
    ← sub_eq_zero.mpr (ha1.trans ha2d).symm]; abel

private def sqRightPower (F A : Type*) [CommRing F] [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] : ℕ → AlgIdeal F A
  | 0 => ⊤ | 1 => ⊤ * ⊤ | k + 2 => sqRightPower F A (k + 1) * (⊤ * ⊤)

private lemma isRightNilpotent_of_isRightNilpotent_square {F A : Type*} [CommRing F]
    [LeftNovikovRing A] [LeftNovikovAlgebra F A]
    (hB : IsRightNilpotent F ↥(⊤ * ⊤ : AlgIdeal F A)) : IsRightNilpotent F A := by
  let B : AlgIdeal F A := ⊤ * ⊤
  have hR_map : ∀ k ≥ 1, (rightPower F ↥B k).map (nonUnitalAlgHomToLinearMap B.subtypeHom) =
      (sqRightPower F A k).toSubmodule := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
    induction m with
    | zero => simpa [rightPower_one, sqRightPower] using subtypeHom_map_top B
    | succ m ih =>
      rw [rightPower_succ F ↥B (by omega), mulSubmodule_map_hom, ih, subtypeHom_map_top B,
        ← AlgIdeal.toSubmodule_mul]; rfl
  have hstep : ∀ k ≥ 1, rightPower F A (3 * k - 1) ≤ (sqRightPower F A k).toSubmodule := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
    induction m with
    | zero =>
      change rightPower F A 2 ≤ (⊤ * ⊤ : AlgIdeal F A).toSubmodule
      rw [rightPower_succ F A le_rfl, rightPower_one, AlgIdeal.toSubmodule_mul,
        AlgIdeal.toSubmodule_top]
    | succ m ih =>
      let n := 3 * (m + 1) - 1; rw [show 3 * (m + 1 + 1) - 1 = n + 3 by omega]
      have h1 : ∀ w ∈ rightPower F A (n + 1), ∀ d e : A,
          (w * d) * e ∈ sqRightPower F A (m + 1 + 1) := fun w hw d e ↦ by
        rw [rightPower_succ F A (by omega), mulSubmodule_def] at hw
        refine Submodule.span_induction (p := fun z _ ↦ (z * d) * e ∈ sqRightPower F A (m + 1 + 1))
          (fun _ h ↦ ?_) (by rw [zero_mul, zero_mul]; exact (sqRightPower F A _).zero_mem)
          (fun _ _ _ _ hu hv ↦ by simp only [add_mul]; exact (sqRightPower F A _).add_mem hu hv)
          (fun r _ _ hu ↦ by simp only [smul_mul_assoc]; exact (sqRightPower F A _).smul_mem r hu)
          hw
        rcases h with ⟨u, hu, c, _, rfl⟩
        change _ ∈ sqRightPower F A (m + 1) * B; rw [novikov_four_mul_identity]
        exact sub_mem (add_mem
          (AlgIdeal.mul_mem_mul ((sqRightPower F A (m + 1)).mul_mem_right d (ih hu))
            (AlgIdeal.mul_mem_mul (AlgIdeal.mem_top c) (AlgIdeal.mem_top e)))
          (AlgIdeal.mul_mem_mul ((sqRightPower F A (m + 1)).mul_mem_right e (ih hu))
            (AlgIdeal.mul_mem_mul (AlgIdeal.mem_top c) (AlgIdeal.mem_top d))))
          (AlgIdeal.mul_mem_mul (ih hu) (B.mul_mem_right e
            (AlgIdeal.mul_mem_mul (AlgIdeal.mem_top c) (AlgIdeal.mem_top d))))
      rw [rightPower_succ F A (by omega), mulSubmodule_def]
      refine Submodule.span_le.mpr fun _ ⟨v, hv, e, _, hz⟩ ↦ hz ▸ ?_
      rw [rightPower_succ F A (by omega), mulSubmodule_def] at hv
      exact span_right_mul_mem hv fun _ h ↦ by rcases h with ⟨w, hw, d, _, rfl⟩; exact h1 w hw d e
  rcases hB with ⟨k, hk, hbot⟩
  have hR_bot : (sqRightPower F A k).toSubmodule = ⊥ := by
    rw [← hR_map k hk, hbot, Submodule.map_bot]
  exact ⟨3 * k - 1, by omega, le_bot_iff.mp ((hstep k hk).trans_eq hR_bot)⟩

private lemma derivedSeries_square_map_le {F A : Type*} [CommRing F] [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] (m : ℕ) :
    (derivedSeries F ↥(⊤ * ⊤ : AlgIdeal F A) m).map
        (nonUnitalAlgHomToLinearMap (⊤ * ⊤ : AlgIdeal F A).subtypeHom) ≤
      derivedSeries F A (m + 1) := by
  induction m with
  | zero =>
    rw [derivedSeries_zero, derivedSeries_one, subtypeHom_map_top, squareSubmodule_def,
      ← AlgIdeal.toSubmodule_top (F := F) (A := A), ← AlgIdeal.toSubmodule_mul]
  | succ m ih =>
    rw [derivedSeries_succ, derivedSeries_succ, mulSubmodule_map_hom]; exact mulSubmodule_mono ih ih

private lemma isRightNilpotent_of_derivedSeries_eq_bot :
    ∀ (m : ℕ) {F A : Type*} [CommRing F] [LeftNovikovRing A] [LeftNovikovAlgebra F A],
      derivedSeries F A m = ⊥ → IsRightNilpotent F A
  | 0, F, A, _, _, _, h0 =>
    ⟨1, le_rfl, by rwa [rightPower_one, ← derivedSeries_zero (R := F) (A := A)]⟩
  | m + 1, F, A, _, _, _, hm =>
    isRightNilpotent_of_isRightNilpotent_square <| isRightNilpotent_of_derivedSeries_eq_bot m <|
      eq_bot_of_map_le_bot (⊤ * ⊤ : AlgIdeal F A).subtypeHom_injective <|
        (derivedSeries_square_map_le m).trans_eq hm

/-- **Shestakov–Zhang theorem (solvability implies right-nilpotency)**: every solvable Novikov
algebra is right-nilpotent. -/
theorem isRightNilpotent_of_isSolvable {F A : Type*} [CommRing F] [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] (h : IsSolvable F A) : IsRightNilpotent F A := by
  rcases h with ⟨m, hm⟩; exact isRightNilpotent_of_derivedSeries_eq_bot m hm

/-- **Shestakov–Zhang equivalence**: a Novikov algebra is solvable if and only if it is
right-nilpotent. -/
theorem isSolvable_iff_isRightNilpotent (F A : Type*) [CommRing F] [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] : IsSolvable F A ↔ IsRightNilpotent F A :=
  ⟨isRightNilpotent_of_isSolvable, isSolvable_of_isRightNilpotent⟩

/-- **Shestakov–Zhang equivalence**: a Novikov algebra `A` is solvable if and only if `⊤ * ⊤` is
nilpotent. -/
theorem isSolvable_iff_isNilpotent_square (F A : Type*) [CommRing F] [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] :
    IsSolvable F A ↔ IsNilpotent F ↥(⊤ * ⊤ : AlgIdeal F A) :=
  ⟨fun h ↦ isNilpotent_square_of_isRightNilpotent (isRightNilpotent_of_isSolvable h),
    fun h ↦ isSolvable_of_isRightNilpotent
      (isRightNilpotent_of_isRightNilpotent_square h.isRightNilpotent)⟩

end ShestakovZhangEquiv

/-! ### 3. Solvability of ideals, quotients, extensions, and finite-dimensional radicals -/

section SolvabilityProperties

private lemma isSolvable_of_injective {F A B : Type*} [CommRing F] [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] [Module F A] [Module F B] (f : A →ₙₐ[F] B)
    (hf : Function.Injective f) (hB : IsSolvable F B) : IsSolvable F A := by
  have hmap : ∀ m : ℕ, (derivedSeries F A m).map (nonUnitalAlgHomToLinearMap f) ≤
      derivedSeries F B m := fun m ↦ by
    induction m with
    | zero => simp [derivedSeries_zero]
    | succ m ih =>
      rw [derivedSeries_succ, derivedSeries_succ, mulSubmodule_map_hom]
      exact mulSubmodule_mono ih ih
  rcases hB with ⟨m, hm⟩; exact ⟨m, eq_bot_of_map_le_bot hf ((hmap m).trans_eq hm)⟩

private lemma isSolvable_of_surjective {F A B : Type*} [CommRing F] [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] [Module F A] [Module F B] (f : A →ₙₐ[F] B)
    (hf : Function.Surjective f) (hA : IsSolvable F A) : IsSolvable F B := by
  rcases hA with ⟨m, hm⟩
  exact ⟨m, by rw [← derivedSeries_map_of_surjective f hf m, hm, Submodule.map_bot]⟩

/-- Every non-unital subalgebra of a solvable algebra is solvable. -/
theorem isSolvable_subalgebra {F A : Type*} [CommRing F] [NonUnitalNonAssocRing A]
    [Module F A] (hA : IsSolvable F A) (S : NonUnitalSubalgebra F A) : IsSolvable F ↥S :=
  isSolvable_of_injective (NonUnitalSubalgebraClass.subtype S) Subtype.coe_injective hA

/-- Every two-sided ideal of a solvable algebra is solvable. -/
theorem isSolvable_ideal {F A : Type*} [CommRing F] [NonUnitalNonAssocRing A]
    [Module F A] (hA : IsSolvable F A) (I : AlgIdeal F A) : IsSolvable F ↥I :=
  isSolvable_of_injective I.subtypeHom I.subtypeHom_injective hA

/-- Every quotient of a solvable algebra by a two-sided ideal is solvable. -/
theorem isSolvable_quotient {F A : Type*} [CommRing F] [NonUnitalNonAssocRing A]
    [Module F A] (hA : IsSolvable F A) (I : AlgIdeal F A) : IsSolvable F (A ⧸ I) :=
  isSolvable_of_surjective (AlgIdeal.Quotient.mk I) (AlgIdeal.Quotient.mk_surjective I) hA

/-- Solvability is closed under extensions: if `I` and `A ⧸ I` are solvable, then `A` is
solvable. -/
theorem isSolvable_of_ideal_and_quotient {F A : Type*} [CommRing F] [NonUnitalNonAssocRing A]
    [Module F A] {I : AlgIdeal F A} (hI : IsSolvable F ↥I)
    (hQ : IsSolvable F (A ⧸ I)) : IsSolvable F A := by
  rcases hQ with ⟨n, hn⟩
  have hle_I : derivedSeries F A n ≤ I.toSubmodule := fun x hx ↦ by
    have hmx : AlgIdeal.Quotient.mk I x ∈ derivedSeries F (A ⧸ I) n := by
      rw [← derivedSeries_map_of_surjective _ (AlgIdeal.Quotient.mk_surjective I) n]
      exact Submodule.mem_map.mpr ⟨x, hx, nonUnitalAlgHomToLinearMap_apply _ x⟩
    rw [hn, Submodule.mem_bot] at hmx; exact AlgIdeal.Quotient.eq_zero_iff_mem.mp hmx
  have hstep : ∀ k : ℕ, derivedSeries F A (n + k) ≤
      (derivedSeries F ↥I k).map (nonUnitalAlgHomToLinearMap I.subtypeHom) := fun k ↦ by
    induction k with
    | zero => rw [add_zero, derivedSeries_zero, subtypeHom_map_top I]; exact hle_I
    | succ k ih =>
      rw [← add_assoc, derivedSeries_succ, derivedSeries_succ, mulSubmodule_map_hom]
      exact mulSubmodule_mono ih ih
  rcases hI with ⟨k, hk⟩; refine ⟨n + k, le_bot_iff.mp ?_⟩
  have hle := hstep k; rwa [hk, Submodule.map_bot] at hle

/-- The sum `I ⊔ J` of two solvable two-sided ideals is solvable. -/
theorem isSolvable_sup_ideals {F A : Type*} [CommRing F] [NonUnitalNonAssocRing A]
    [Module F A] {I J : AlgIdeal F A} (hI : IsSolvable F ↥I) (hJ : IsSolvable F ↥J) :
    IsSolvable F ↥(I ⊔ J) := by
  let K : AlgIdeal F A := I ⊔ J; let RJ : AlgIdeal F ↥K := AlgIdeal.restrict K J
  let eJ : ↥RJ ≃ₙₐ[F] ↥J :=
    { toFun := fun x ↦ ⟨x.1.1, AlgIdeal.mem_restrict.mp x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, (le_sup_right : J ≤ K) y.2⟩, AlgIdeal.mem_restrict.mpr y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let ι : ↥I →ₙₐ[F] ↥K :=
    { toFun := fun x ↦ ⟨x.1, (le_sup_left : I ≤ K) x.2⟩
      map_smul' := fun r x ↦ by
        simp only [MonoidHom.id_apply]; exact Subtype.ext (by rw [coe_smul_ideal, coe_smul_ideal])
      map_zero' := rfl
      map_add' := fun x y ↦ Subtype.ext (by rw [coe_add_ideal, coe_add_ideal])
      map_mul' := fun x y ↦ Subtype.ext (by simp only [AlgIdeal.coe_mul]) }
  let φ : ↥I →ₙₐ[F] (↥K ⧸ RJ) := (AlgIdeal.Quotient.mk RJ).comp ι
  have hφ : Function.Surjective φ := fun q ↦ by
    obtain ⟨z, rfl⟩ := AlgIdeal.Quotient.mk_surjective RJ q
    rcases AlgIdeal.mem_sup.mp z.2 with ⟨u, hu, v, hv, huv⟩
    refine ⟨⟨u, hu⟩, ?_⟩
    change AlgIdeal.Quotient.mk RJ (ι ⟨u, hu⟩) = AlgIdeal.Quotient.mk RJ z
    rw [AlgIdeal.Quotient.eq_iff, AlgIdeal.mem_restrict]
    have hsub : (ι ⟨u, hu⟩ - z : ↥K).1 = -v := by
      rw [coe_sub_ideal]; change u - z.1 = -v; rw [← huv]; abel
    rw [hsub]; exact J.neg_mem hv
  exact isSolvable_of_ideal_and_quotient ((isSolvable_congr eJ).mpr hJ)
    (isSolvable_of_surjective φ hφ hI)

section FiniteDimensional

private def derivedIdeal {F B : Type*} [Field F] [LeftNovikovRing B]
    [LeftNovikovAlgebra F B] (K : AlgIdeal F B) : ℕ → AlgIdeal F B
  | 0 => K | m + 1 => derivedIdeal K m * derivedIdeal K m

private lemma eq_bot_of_isSemiprime_of_isSolvable {F B : Type*} [Field F] [LeftNovikovRing B]
    [LeftNovikovAlgebra F B] (hB : IsSemiprimeAlgebra F B) {K : AlgIdeal F B}
    (hK : IsSolvable F ↥K) : K = ⊥ := by
  have hM_map : ∀ m : ℕ, (derivedSeries F ↥K m).map (nonUnitalAlgHomToLinearMap K.subtypeHom) =
      (derivedIdeal K m).toSubmodule := fun m ↦ by
    induction m with
    | zero => simpa [derivedSeries_zero, derivedIdeal] using subtypeHom_map_top K
    | succ m ih =>
      rw [derivedSeries_succ, mulSubmodule_map_hom, ih]
      exact (AlgIdeal.toSubmodule_mul (derivedIdeal K m) (derivedIdeal K m)).symm
  have hdown : ∀ m : ℕ, derivedIdeal K m = ⊥ → K = ⊥ := fun m ↦ by
    induction m with
    | zero => exact id
    | succ m ih => intro hm; exact ih ((isSemiprimeAlgebra_iff.mp hB) (derivedIdeal K m) hm)
  rcases hK with ⟨m, hm⟩
  exact hdown m <| AlgIdeal.toSubmodule_injective <| by
    rw [← hM_map m, hm, Submodule.map_bot, AlgIdeal.toSubmodule_bot]

/-- In a finite-dimensional Novikov algebra over a field `F`, the solvable radical
`solvableRadical F A` is itself solvable. -/
theorem isSolvable_solvableRadical (F A : Type*) [Field F] [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] [FiniteDimensional F A] :
    IsSolvable F ↥(solvableRadical F A) := by
  let S : Set (AlgIdeal F A) := {I : AlgIdeal F A | IsSolvable F ↥I}
  have hbot_mem : (⊥ : AlgIdeal F A) ∈ S := ⟨0, by
    rw [derivedSeries_zero, Submodule.eq_bot_iff]
    exact fun x _ ↦ Subtype.ext (AlgIdeal.mem_bot.mp x.2)⟩
  let D : Set ℕ := {n : ℕ | ∃ I ∈ S, Module.finrank F I.toSubmodule = n}
  have hD_ne : D.Nonempty := ⟨Module.finrank F (⊥ : AlgIdeal F A).toSubmodule, ⊥, hbot_mem, rfl⟩
  have hD_bdd : BddAbove D :=
    ⟨Module.finrank F A, by rintro _ ⟨I, _, rfl⟩; exact Submodule.finrank_le _⟩
  rcases Nat.sSup_mem hD_ne hD_bdd with ⟨M, hM, hM_max⟩
  have hle_M : ∀ I ∈ S, I ≤ M := fun I hI ↦ by
    have hrank_le : Module.finrank F (M ⊔ I).toSubmodule ≤ Module.finrank F M.toSubmodule := by
      rw [hM_max]; exact le_csSup hD_bdd ⟨M ⊔ I, isSolvable_sup_ideals hM hI, rfl⟩
    exact le_sup_right.trans (AlgIdeal.toSubmodule_injective
      (Submodule.eq_of_le_of_finrank_le le_sup_left hrank_le)).symm.le
  have hrad_eq : solvableRadical F A = M := by
    rw [solvableRadical_def]; exact le_antisymm (sSup_le hle_M) (le_sSup hM)
  rwa [hrad_eq]

/-- In a finite-dimensional Novikov algebra over a field `F`, the quotient by the solvable radical
is semiprime. -/
theorem isSemiprimeAlgebra_quotient_solvableRadical (F A : Type*) [Field F] [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] [FiniteDimensional F A] :
    IsSemiprimeAlgebra F (A ⧸ solvableRadical F A) := by
  rw [isSemiprimeAlgebra_quotient_iff]; intro L hLL
  let R := solvableRadical F A
  let K : AlgIdeal F (A ⧸ R) :=
    AlgIdeal.map (AlgIdeal.Quotient.mk R) (AlgIdeal.Quotient.mk_surjective R) L
  have hKK : K * K = ⊥ := AlgIdeal.mul_eq_bot_iff.mpr fun u hu v hv ↦ by
    rcases AlgIdeal.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases AlgIdeal.mem_map.mp hv with ⟨y, hy, rfl⟩
    rw [← AlgIdeal.Quotient.mk_mul, AlgIdeal.Quotient.eq_zero_iff_mem]
    exact hLL (AlgIdeal.mul_mem_mul hx hy)
  have hK_solv : IsSolvable F ↥K := ⟨1, by
    rw [derivedSeries_one, squareSubmodule_def, mulSubmodule_def, Submodule.span_eq_bot]
    rintro _ ⟨x, _, y, _, rfl⟩
    exact Subtype.ext ((AlgIdeal.mul_eq_bot_iff.mp hKK) x.1 x.2 y.1 y.2)⟩
  let j : ↥(AlgIdeal.restrict L R) →ₙₐ[F] ↥R :=
    { toFun := fun x ↦ ⟨x.1.1, AlgIdeal.mem_restrict.mp x.2⟩
      map_smul' := fun _ _ ↦ rfl, map_zero' := rfl
      map_add' := fun _ _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  have hj : Function.Injective j :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥R → A) h))
  have hQ_solv : IsSolvable F (↥L ⧸ AlgIdeal.restrict L R) :=
    (isSolvable_congr (AlgIdeal.quotientInfEquivSupQuotient L R)).mpr (by exact hK_solv)
  have hL_solv : IsSolvable F ↥L := isSolvable_of_ideal_and_quotient
    (isSolvable_of_injective j hj (isSolvable_solvableRadical F A)) hQ_solv
  rw [solvableRadical_def]; exact le_sSup hL_solv

/-- In a finite-dimensional Novikov algebra over a field `F`, the Baer radical coincides with the
solvable radical. -/
theorem baerRadical_eq_solvableRadical_of_finiteDimensional (F A : Type*) [Field F]
    [LeftNovikovRing A] [LeftNovikovAlgebra F A] [FiniteDimensional F A] :
    baerRadical F A = solvableRadical F A := by
  refine le_antisymm
    (baerRadical_le_of_isSemiprime (isSemiprimeAlgebra_quotient_solvableRadical F A)) ?_
  let B := baerRadical F A
  let K : AlgIdeal F (A ⧸ B) := AlgIdeal.map (AlgIdeal.Quotient.mk B)
    (AlgIdeal.Quotient.mk_surjective B) (solvableRadical F A)
  have hK_solv : IsSolvable F ↥K :=
    (isSolvable_congr (AlgIdeal.quotientInfEquivSupQuotient (solvableRadical F A) B)).mp
      (isSolvable_quotient (isSolvable_solvableRadical F A) _)
  have hK_bot : K = ⊥ :=
    eq_bot_of_isSemiprime_of_isSolvable (isSemiprimeAlgebra_quotient_baerRadical F A) hK_solv
  intro x hx
  have hqx : AlgIdeal.Quotient.mk B x ∈ K := AlgIdeal.mem_map.mpr ⟨x, hx, rfl⟩
  rw [hK_bot, AlgIdeal.mem_bot] at hqx
  exact AlgIdeal.Quotient.eq_zero_iff_mem.mp hqx

end FiniteDimensional

end SolvabilityProperties

end Papers.arxiv_2212_13358
