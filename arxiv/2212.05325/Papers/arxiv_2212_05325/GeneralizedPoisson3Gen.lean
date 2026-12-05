module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Il'inskaya, "Description of the class
   of probability measures on the group ${\mathbb Z}_2^3$ that have a trivial equivalence
   class", arXiv:2212.05325, https://arxiv.org/abs/2212.05325. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05325.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2212_05325.FourierFamilies
import Papers.arxiv_2212_05325.FourierSystems
import Papers.arxiv_2212_05325.SignPatterns
import Papers.arxiv_2212_05325.Subgroups
import Papers.arxiv_2212_05325.SymmetryInvariance
import Papers.arxiv_2212_05325.WalshFourier

/-!
# Three-Generator Generalized Poisson Measures on $\mathbb{Z}_2^3$ (Theorem 2)

This module defines the 3-generator generalized Poisson measure `poisson3Gen` on $\mathbb{Z}_2^3$
and the cyclic inequality condition `Theorem2Condition`, proves the generator-automorphism
reduction (`mkCubeAddEquiv_of_generators`, `poisson3Gen_map_addEquiv`), verifies Condition II.1
sufficiency (`theorem2_condII1`), and proves necessity (`theorem2_necessity`).

## Main declarations

* `poisson3GenSpec`, `poisson3GenSpec_def`, `poisson3Gen`, `poisson3Gen_def`: 3-point spectral
  measure and generalized Poisson distribution on $\mathbb{Z}_2^3$.
* `Theorem2System`, `theorem2System_iff`, `Theorem2Condition`, `theorem2Condition_iff`:
  Theorem 2 inequality systems.
* `mkCubeAddEquiv_of_generators`, `poisson3Gen_map_addEquiv`: generator basis isomorphism and
  pushforward identity.
* `theorem2_condII1`: `Theorem2Condition a b c` implies `CondII1 (poisson3Gen x₁ x₂ x₃ a b c)`.
* `theorem2_necessity`: `¬ Theorem2Condition a b c` implies
  `¬ HasTrivialEquivalenceClass (poisson3Gen v₁ v₂ v₃ a b c)` for any generators $v_1, v_2, v_3$.

## Source correspondence

* `main.tex`, Section 1 (Theorem 2, lines 122–138) and Section 4
  (line 808).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05325

open MeasureTheory
open scoped ENNReal

section Theorem2

/-- Spectral measure concentrated on three points $v_1, v_2, v_3 \in \mathbb{Z}_2^3$ with masses
$a, b, c$. -/
noncomputable def poisson3GenSpec (v₁ v₂ v₃ : Z2Cube) (a b c : ℝ) : Measure Z2Cube :=
  ENNReal.ofReal a • Measure.dirac v₁ + ENNReal.ofReal b • Measure.dirac v₂ +
    ENNReal.ofReal c • Measure.dirac v₃

/-- Definitional expansion of `poisson3GenSpec`. -/
lemma poisson3GenSpec_def (v₁ v₂ v₃ : Z2Cube) (a b c : ℝ) :
    poisson3GenSpec v₁ v₂ v₃ a b c =
      ENNReal.ofReal a • Measure.dirac v₁ + ENNReal.ofReal b • Measure.dirac v₂ +
        ENNReal.ofReal c • Measure.dirac v₃ := by
  rfl

/-- Generalized Poisson distribution on $\mathbb{Z}_2^3$ whose spectral measure is supported on
three elements $v_1, v_2, v_3$ with masses $a, b, c$. -/
noncomputable def poisson3Gen (v₁ v₂ v₃ : Z2Cube) (a b c : ℝ) : Measure Z2Cube :=
  generalizedPoisson (poisson3GenSpec v₁ v₂ v₃ a b c)

/-- Definitional expansion of `poisson3Gen`. -/
lemma poisson3Gen_def (v₁ v₂ v₃ : Z2Cube) (a b c : ℝ) :
    poisson3Gen v₁ v₂ v₃ a b c = generalizedPoisson (poisson3GenSpec v₁ v₂ v₃ a b c) := by
  rfl

/-- Inequality system appearing in Theorem 2 (`main.tex:129-136`). -/
def Theorem2System (a b c : ℝ) : Prop :=
  1 < Real.exp (-2 * a) + Real.exp (-2 * b) + Real.exp (-2 * (a + b)) ∧
  1 < Real.exp (-2 * b) + Real.exp (-2 * c) + Real.exp (-2 * (b + c)) ∧
  1 < Real.exp (-2 * a) - Real.exp (-2 * b) + Real.exp (-2 * c) +
      Real.exp (-2 * (a + b)) + Real.exp (-2 * (b + c)) -
      Real.exp (-2 * (c + a)) + Real.exp (-2 * (a + b + c))

/-- Definitional equivalence for `Theorem2System`. -/
lemma theorem2System_iff (a b c : ℝ) :
    Theorem2System a b c ↔
      1 < Real.exp (-2 * a) + Real.exp (-2 * b) + Real.exp (-2 * (a + b)) ∧
      1 < Real.exp (-2 * b) + Real.exp (-2 * c) + Real.exp (-2 * (b + c)) ∧
      1 < Real.exp (-2 * a) - Real.exp (-2 * b) + Real.exp (-2 * c) +
          Real.exp (-2 * (a + b)) + Real.exp (-2 * (b + c)) -
          Real.exp (-2 * (c + a)) + Real.exp (-2 * (a + b + c)) := by
  rfl

/-- Cyclic disjunction of the three Theorem 2 inequality systems (`main.tex:127-137`). -/
def Theorem2Condition (a b c : ℝ) : Prop :=
  Theorem2System a b c ∨ Theorem2System b c a ∨ Theorem2System c a b

/-- Definitional equivalence for `Theorem2Condition`. -/
lemma theorem2Condition_iff (a b c : ℝ) :
    Theorem2Condition a b c ↔
      Theorem2System a b c ∨ Theorem2System b c a ∨ Theorem2System c a b := by
  rfl

private def z2Smul (b : ZMod 2) (v : Z2Cube) : Z2Cube :=
  if b = 0 then 0 else v

private lemma z2Smul_add (b₁ b₂ : ZMod 2) (v : Z2Cube) :
    z2Smul (b₁ + b₂) v = z2Smul b₁ v + z2Smul b₂ v := by
  fin_cases b₁ <;> fin_cases b₂
  · change z2Smul 0 v = z2Smul 0 v + z2Smul 0 v; simp [z2Smul]
  · change z2Smul 1 v = z2Smul 0 v + z2Smul 1 v; simp [z2Smul]
  · change z2Smul 1 v = z2Smul 1 v + z2Smul 0 v; simp [z2Smul]
  · change z2Smul 0 v = z2Smul 1 v + z2Smul 1 v
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [z2Smul, h10, z2Pow_add_self]

/-- Any three generators $v_1, v_2, v_3$ of $\mathbb{Z}_2^3$ are the images of the standard
basis $x_1, x_2, x_3$ under a group automorphism $e : \mathbb{Z}_2^3 \simeq+ \mathbb{Z}_2^3$. -/
lemma mkCubeAddEquiv_of_generators {v₁ v₂ v₃ : Z2Cube}
    (hv : AddSubgroup.closure ({v₁, v₂, v₃} : Set Z2Cube) = ⊤) :
    ∃ e : Z2Cube ≃+ Z2Cube, e x₁ = v₁ ∧ e x₂ = v₂ ∧ e x₃ = v₃ := by
  let f : Z2Cube →+ Z2Cube :=
    { toFun := fun x ↦ z2Smul (x 0) v₁ + z2Smul (x 1) v₂ + z2Smul (x 2) v₃
      map_zero' := by simp [z2Smul]
      map_add' := fun x y ↦ by simp only [Pi.add_apply, z2Smul_add]; abel }
  have hf1 : f x₁ = v₁ := by simp [f, x₁_def, z2Smul]
  have hf2 : f x₂ = v₂ := by simp [f, x₂_def, z2Smul]
  have hf3 : f x₃ = v₃ := by simp [f, x₃_def, z2Smul]
  have hrange : f.range = ⊤ := by
    apply top_le_iff.mp; rw [← hv, AddSubgroup.closure_le]; intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨x₁, hf1⟩
    · exact ⟨x₂, hf2⟩
    · exact ⟨x₃, hf3⟩
  have hsurj : Function.Surjective f := fun y ↦ hrange.ge (AddSubgroup.mem_top y)
  exact ⟨AddEquiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩,
    hf1, hf2, hf3⟩

private lemma isFiniteMeasure_poisson3GenSpec (v₁ v₂ v₃ : Z2Cube) (a b c : ℝ) :
    IsFiniteMeasure (poisson3GenSpec v₁ v₂ v₃ a b c) := by
  refine ⟨?_⟩
  rw [poisson3GenSpec_def, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
    Measure.dirac_apply_of_mem (Set.mem_univ _)]
  simp [ENNReal.add_lt_top]

private lemma walshCharFun_poisson3Gen (v₁ v₂ v₃ : Z2Cube) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (y : Z2Cube) :
    walshCharFun (poisson3Gen v₁ v₂ v₃ a b c) y =
      Real.exp (a * (z2Sign v₁ y - 1) + b * (z2Sign v₂ y - 1) + c * (z2Sign v₃ y - 1)) := by
  have := isFiniteMeasure_poisson3GenSpec v₁ v₂ v₃ a b c
  rw [poisson3Gen_def, walshCharFun_generalizedPoisson]; congr 1
  have hdir : ∀ v x : Z2Cube, (Measure.dirac v) {x} = if x = v then 1 else 0 := fun v x ↦ by
    by_cases h : x = v
    · subst h; simp
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm h))]
  have hlt : ∀ (v x : Z2Cube) (r : ℝ), (ENNReal.ofReal r • Measure.dirac v) {x} ≠ ⊤ :=
    fun v x r ↦ by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hpt : ∀ x : Z2Cube, (poisson3GenSpec v₁ v₂ v₃ a b c).real {x} =
      (if x = v₁ then a else 0) + (if x = v₂ then b else 0) + (if x = v₃ then c else 0) := by
    intro x
    rw [poisson3GenSpec_def, Measure.real_def, add_apply, add_apply,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hlt v₁ x a, hlt v₂ x b⟩) (hlt v₃ x c),
      ENNReal.toReal_add (hlt v₁ x a) (hlt v₂ x b), smul_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hdir v₁ x, hdir v₂ x, hdir v₃ x]
    split_ifs <;> simp [ha, hb, hc]
  simp_rw [hpt, add_mul, Finset.sum_add_distrib]
  have hterm : ∀ (v : Z2Cube) (r : ℝ),
      ∑ x : Z2Cube, (if x = v then r else 0) * (z2Sign x y - 1) = r * (z2Sign v y - 1) := by
    intro v r; rw [Finset.sum_eq_single v]
    · simp
    · intro x _ hxv; simp [hxv]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  rw [hterm v₁ a, hterm v₂ b, hterm v₃ c]

/-- Pushforward of `poisson3Gen x₁ x₂ x₃ a b c` under an automorphism $e$ is
`poisson3Gen (e x₁) (e x₂) (e x₃) a b c`. -/
lemma poisson3Gen_map_addEquiv (e : Z2Cube ≃+ Z2Cube) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) :
    (poisson3Gen x₁ x₂ x₃ a b c).map e = poisson3Gen (e x₁) (e x₂) (e x₃) a b c := by
  have := isFiniteMeasure_poisson3GenSpec x₁ x₂ x₃ a b c
  have := isFiniteMeasure_poisson3GenSpec (e x₁) (e x₂) (e x₃) a b c
  have : IsProbabilityMeasure (poisson3Gen x₁ x₂ x₃ a b c) :=
    generalizedPoisson_isProbabilityMeasure _
  have : IsProbabilityMeasure (poisson3Gen (e x₁) (e x₂) (e x₃) a b c) :=
    generalizedPoisson_isProbabilityMeasure _
  have : IsFiniteMeasure ((poisson3Gen x₁ x₂ x₃ a b c).map e) :=
    ⟨by rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ]
        exact measure_lt_top _ Set.univ⟩
  refine measure_eq_of_walshCharFun_eq fun y ↦ ?_
  let ψ : AddChar Z2Cube Circle :=
    { toFun := fun x ↦ z2CircleChar y (e x)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun u v ↦ by rw [map_add, AddChar.map_add_eq_mul] }
  obtain ⟨y', hy'⟩ := exists_z2CircleChar_eq ψ
  have hsign : ∀ x : Z2Cube, z2Sign (e x) y = z2Sign x y' := fun x ↦ by
    have h := congrArg (fun c : Circle ↦ (c : ℂ))
      (congrArg (fun χ : AddChar Z2Cube Circle ↦ χ x) hy')
    change ((z2CircleChar y (e x) : Circle) : ℂ) = ((z2CircleChar y' x : Circle) : ℂ) at h
    rw [z2CircleChar_coe_apply, z2CircleChar_coe_apply] at h
    exact Complex.ofReal_inj.mp h
  have hreal_map : ∀ x : Z2Cube, ((poisson3Gen x₁ x₂ x₃ a b c).map e).real {e x} =
      (poisson3Gen x₁ x₂ x₃ a b c).real {x} := fun x ↦ by
    have hpre : (⇑e : Z2Cube → Z2Cube) ⁻¹' {e x} = {x} := by ext z; simp [e.injective.eq_iff]
    rw [Measure.real_def, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      hpre, Measure.real_def]
  rw [walshCharFun_def, ← Equiv.sum_comp e.toEquiv]
  change ∑ x : Z2Cube, ((poisson3Gen x₁ x₂ x₃ a b c).map e).real {e x} * z2Sign (e x) y = _
  have heq : ∑ x : Z2Cube, ((poisson3Gen x₁ x₂ x₃ a b c).map e).real {e x} * z2Sign (e x) y =
      walshCharFun (poisson3Gen x₁ x₂ x₃ a b c) y' := by
    rw [walshCharFun_def]; exact Finset.sum_congr rfl fun x _ ↦ by rw [hreal_map x, hsign x]
  rw [heq, walshCharFun_poisson3Gen x₁ x₂ x₃ ha hb hc y',
    walshCharFun_poisson3Gen (e x₁) (e x₂) (e x₃) ha hb hc y, hsign x₁, hsign x₂, hsign x₃]

private lemma z2Sign_eq_one_of_decide {x y : Z2Cube}
    (h : ∑ i : Fin 3, x i * y i = 0) : z2Sign x y = 1 := by
  rw [z2Sign_def, ite_eq_left_iff]; exact fun hn ↦ absurd h hn

private lemma z2Sign_eq_neg_one_of_decide {x y : Z2Cube}
    (h : ∑ i : Fin 3, x i * y i ≠ 0) : z2Sign x y = -1 := by
  rw [z2Sign_def, ite_eq_right_iff]; exact fun he ↦ absurd he h

private lemma poisson3Gen_masses {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    let μ := poisson3Gen x₁ x₂ x₃ a b c
    let u := Real.exp (-2 * a); let v := Real.exp (-2 * b); let w := Real.exp (-2 * c)
    mass μ 0 = (1 + u) * (1 + v) * (1 + w) / 8 ∧ mass μ 1 = (1 - u) * (1 + v) * (1 + w) / 8 ∧
    mass μ 2 = (1 + u) * (1 - v) * (1 + w) / 8 ∧ mass μ 3 = (1 + u) * (1 + v) * (1 - w) / 8 ∧
    mass μ 4 = (1 - u) * (1 - v) * (1 + w) / 8 ∧ mass μ 5 = (1 - u) * (1 + v) * (1 - w) / 8 ∧
    mass μ 6 = (1 + u) * (1 - v) * (1 - w) / 8 ∧ mass μ 7 = (1 - u) * (1 - v) * (1 - w) / 8 := by
  intro μ u v w
  have hw := walshCharFun_poisson3Gen x₁ x₂ x₃ ha hb hc
  have s1 := @z2Sign_eq_one_of_decide; have s0 := @z2Sign_eq_neg_one_of_decide
  have hw0 : walshCharFun μ x₀ = 1 := by
    rw [hw, s1 (by decide), s1 (by decide), s1 (by decide)]; norm_num
  have hw1 : walshCharFun μ x₁ = u := by
    rw [hw, s0 (by decide), s1 (by decide), s1 (by decide)]; congr 1; ring
  have hw2 : walshCharFun μ x₂ = v := by
    rw [hw, s1 (by decide), s0 (by decide), s1 (by decide)]; congr 1; ring
  have hw3 : walshCharFun μ x₃ = w := by
    rw [hw, s1 (by decide), s1 (by decide), s0 (by decide)]; congr 1; ring
  have hw4 : walshCharFun μ x₄ = u * v := by
    rw [hw, s0 (by decide), s0 (by decide), s1 (by decide),
      show a * (-1 - 1) + b * (-1 - 1) + c * (1 - 1) = -2 * a + -2 * b by ring, Real.exp_add]
  have hw5 : walshCharFun μ x₅ = u * w := by
    rw [hw, s0 (by decide), s1 (by decide), s0 (by decide),
      show a * (-1 - 1) + b * (1 - 1) + c * (-1 - 1) = -2 * a + -2 * c by ring, Real.exp_add]
  have hw6 : walshCharFun μ x₆ = v * w := by
    rw [hw, s1 (by decide), s0 (by decide), s0 (by decide),
      show a * (1 - 1) + b * (-1 - 1) + c * (-1 - 1) = -2 * b + -2 * c by ring, Real.exp_add]
  have hw7 : walshCharFun μ x₇ = u * v * w := by
    rw [hw, s0 (by decide), s0 (by decide), s0 (by decide),
      show a * (-1 - 1) + b * (-1 - 1) + c * (-1 - 1) = (-2 * a + -2 * b) + -2 * c by ring,
      Real.exp_add, Real.exp_add]
  have hev := walshCharFun_z2Cube_eval μ
  rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] at hev
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := hev
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

private lemma condII1_map_addEquiv (e : Z2Cube ≃+ Z2Cube) (μ : Measure Z2Cube)
    (h : CondII1 μ) : CondII1 (μ.map e) := by
  classical
  rw [condII1_iff] at h ⊢
  intro K' hK'; let K := K'.map e.symm.toAddMonoidHom
  have hK_map : K.map e.toAddMonoidHom = K' := by ext x; simp [K]
  have hK : K ∈ A2 := by
    have hcard : (subgroupCarrier K').card = 4 := (mem_A2_iff_card K').mp hK'
    rw [mem_A2_iff_card, show subgroupCarrier K = (subgroupCarrier K').image e.symm by
      ext z; simp [K, mem_subgroupCarrier_iff],
      Finset.card_image_of_injective _ e.symm.injective, hcard]
  have hreal_im : ∀ S : Finset Z2Cube,
      (μ.map e).real ((S.image e : Finset Z2Cube) : Set Z2Cube) = μ.real (S : Set Z2Cube) := by
    intro S; rw [Measure.real_def,
      Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete, Measure.real_def]
    congr 2; ext z; simp [e.injective.eq_iff]
  have hreal_pt : ∀ x : Z2Cube, (μ.map e).real {e x} = μ.real {x} := fun x ↦ by
    have hpre : (⇑e : Z2Cube → Z2Cube) ⁻¹' {e x} = {x} := by ext z; simp [e.injective.eq_iff]
    rw [Measure.real_def, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      hpre, Measure.real_def]
  have hS_K : subgroupCarrier K' = (subgroupCarrier K).image e := by
    ext z; simp [K, mem_subgroupCarrier_iff]
  have hS_C : cosetCompl K' = (cosetCompl K).image e := by
    ext z; simp only [mem_cosetCompl_iff, Finset.mem_image]; constructor
    · intro hz; refine ⟨e.symm z, fun hm ↦ hz ?_, e.apply_symm_apply z⟩
      have : z ∈ K.map e.toAddMonoidHom := ⟨e.symm z, hm, e.apply_symm_apply z⟩
      rwa [hK_map] at this
    · rintro ⟨w, hw, rfl⟩ hm; rw [← hK_map, AddSubgroup.mem_map] at hm
      rcases hm with ⟨u, hu, heu⟩; exact hw (e.injective heu ▸ hu)
  have hInU_im : ∀ S : Finset Z2Cube, InU (μ.map e) (S.image e) ↔ InU μ S := fun S ↦ by
    rw [inU_iff, inU_iff, hreal_im]
    by_cases hS : S.Nonempty
    · rw [setMaxMass_of_nonempty _ (hS.image e), setMaxMass_of_nonempty _ hS, Finset.sup'_image]
      simp only [Function.comp_def]; rw [Finset.sup'_congr hS rfl fun x _ ↦ hreal_pt x]
    · simp only [Finset.not_nonempty_iff_eq_empty] at hS; subst hS; simp [setMaxMass_def]
  have hInV_im : ∀ S : Finset Z2Cube, InV (μ.map e) (S.image e) ↔ InV μ S := fun S ↦ by
    rw [inV_iff, inV_iff, hreal_im]
    by_cases hS : S.Nonempty
    · rw [setMinMass_of_nonempty _ (hS.image e), setMinMass_of_nonempty _ hS, Finset.inf'_image]
      simp only [Function.comp_def]; rw [Finset.inf'_congr hS rfl fun x _ ↦ hreal_pt x]
    · simp only [Finset.not_nonempty_iff_eq_empty] at hS; subst hS; simp [setMinMass_def]
  rw [hS_K, hS_C, hInU_im, hInU_im, hInV_im, hInV_im]; exact h K hK

private lemma sum_finset4_real (μ : Measure Z2Cube) [IsFiniteMeasure μ]
    {S : Finset Z2Cube} {p q r s : Z2Cube} (hS : S = {p, q, r, s})
    (hne : p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s) :
    μ.real (S : Set Z2Cube) = μ.real {p} + μ.real {q} + μ.real {r} + μ.real {s} := by
  rw [← sum_measureReal_singleton, hS, Finset.sum_insert (by simp [hne.1, hne.2.1, hne.2.2.1]),
    Finset.sum_insert (by simp [hne.2.2.2.1, hne.2.2.2.2.1]), Finset.sum_pair hne.2.2.2.2.2]
  ring

private lemma theorem2_condII1_poly {u v w : ℝ} (hu0 : 0 < u) (hv0 : 0 < v) (hw0 : 0 < w)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hw1 : w ≤ 1) (h1 : 1 < u + v + u * v)
    (h2 : 1 < v + w + v * w) (h3 : 1 < u - v + w + u * v + v * w - w * u + u * v * w) :
    let m0 := (1 + u) * (1 + v) * (1 + w) / 8; let m1 := (1 - u) * (1 + v) * (1 + w) / 8
    let m2 := (1 + u) * (1 - v) * (1 + w) / 8; let m3 := (1 + u) * (1 + v) * (1 - w) / 8
    let m4 := (1 - u) * (1 - v) * (1 + w) / 8; let m5 := (1 - u) * (1 + v) * (1 - w) / 8
    let m6 := (1 + u) * (1 - v) * (1 - w) / 8; let m7 := (1 - u) * (1 - v) * (1 - w) / 8
    (m0 + m2 + m3 + m6 < 2 * m0 ∧ 1 / 2 + 2 * m6 < m0 + m2 + m3 + m6) ∧
    (m0 + m1 + m3 + m5 < 2 * m0 ∧ 1 / 2 + 2 * m5 < m0 + m1 + m3 + m5) ∧
    (m0 + m1 + m2 + m4 < 2 * m0 ∧ 1 / 2 + 2 * m4 < m0 + m1 + m2 + m4) ∧
    (m0 + m1 + m6 + m7 < 2 * m0 ∧ 1 / 2 + 2 * m7 < m0 + m1 + m6 + m7) ∧
    (m0 + m3 + m4 + m7 < 2 * m0 ∧ 1 / 2 + 2 * m7 < m0 + m3 + m4 + m7) ∧
    (m0 + m2 + m5 + m7 < 2 * m0 ∧ 1 / 2 + 2 * m7 < m0 + m2 + m5 + m7) ∧
    (m0 + m4 + m5 + m6 < 2 * m0 ∧ 1 / 2 + 2 * m5 < m0 + m4 + m5 + m6) := by
  have hwu : 1 < w + u + w * u := by
    have : (1 + v) * (w + u + w * u - 1) =
        (u - v + w + u * v + v * w - w * u + u * v * w - 1) + 2 * (w * u) := by ring
    nlinarith [mul_pos hw0 hu0]
  have huv_pos := mul_pos (by linarith : 0 < 1 + u) (by linarith : 0 < v + w + v * w - 1)
  have hvw_pos := mul_pos (by linarith : 0 < 1 + v) (by linarith : 0 < w + u + w * u - 1)
  have hwu_pos := mul_pos (by linarith : 0 < 1 + w) (by linarith : 0 < u + v + u * v - 1)
  have p1 := mul_nonneg hv0.le (by linarith : 0 ≤ 1 - w)
  have p2 := mul_nonneg hv0.le (by linarith : 0 ≤ 1 - u)
  have p3 := mul_nonneg hw0.le hu0.le
  have p4 := mul_nonneg p3 (by linarith : 0 ≤ 1 - v)
  have p5 := mul_nonneg hv0.le (by nlinarith : 0 ≤ 1 - u * w)
  have p6 := mul_nonneg p2 (by linarith : 0 ≤ 1 - w)
  exact ⟨⟨by nlinarith, by linarith⟩, ⟨by nlinarith, by linarith⟩,
    ⟨by nlinarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma exp_neg2_add (x y : ℝ) :
    Real.exp (-2 * (x + y)) = Real.exp (-2 * x) * Real.exp (-2 * y) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma theorem2_condII1_sys {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : Theorem2System a b c) : CondII1 (poisson3Gen x₁ x₂ x₃ a b c) := by
  classical
  set μ := poisson3Gen x₁ x₂ x₃ a b c
  have := isFiniteMeasure_poisson3GenSpec x₁ x₂ x₃ a b c
  have : IsProbabilityMeasure μ := generalizedPoisson_isProbabilityMeasure _
  set u := Real.exp (-2 * a); set v := Real.exp (-2 * b); set w := Real.exp (-2 * c)
  obtain ⟨h1, h2, h3⟩ := h
  simp only [exp_neg2_add] at h1 h2 h3
  have hp := theorem2_condII1_poly (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (by linarith : -2 * a ≤ 0))
    (Real.exp_le_one_iff.mpr (by linarith : -2 * b ≤ 0))
    (Real.exp_le_one_iff.mpr (by linarith : -2 * c ≤ 0)) h1 h2 h3
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7⟩ := poisson3Gen_masses ha hb hc
  simp only [mass_def, cubeElem_def] at m0 m1 m2 m3 m4 m5 m6 m7
  have hU : ∀ {K : AddSubgroup Z2Cube}, K ∈ A2 → x₀ ∈ K →
      μ.real (subgroupCarrier K : Set Z2Cube) < 2 * μ.real {x₀} →
      InU μ (subgroupCarrier K) := fun {K} hK hx0K hlt ↦ by
    rw [inU_iff, setMaxMass_of_nonempty μ (subgroupCarrier_A2_nonempty hK).1]
    exact hlt.trans_le (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun x ↦ μ.real {x})
      ((mem_subgroupCarrier_iff K x₀).mpr hx0K)) (by norm_num))
  have hV : ∀ {K : AddSubgroup Z2Cube} {z : Z2Cube}, K ∈ A2 → z ∈ K →
      1 / 2 + 2 * μ.real {z} < μ.real (subgroupCarrier K : Set Z2Cube) →
      InV μ (subgroupCarrier K) := fun {K z} hK hzK hlt ↦ by
    rw [inV_iff, setMinMass_of_nonempty μ (subgroupCarrier_A2_nonempty hK).1]
    exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left
      (Finset.inf'_le (fun x ↦ μ.real {x}) ((mem_subgroupCarrier_iff K z).mpr hzK))
      (by norm_num)) _) hlt
  rw [condII1_iff]
  intro K hK
  rcases (mem_A2_iff K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hs := sum_finset4_real μ subgroupCarrier_K₁
      (by simp only [x₀_def, x₂_def, x₃_def, x₆_def]; decide)
    exact ⟨Or.inl (hU hK (by simp) (by rw [hs, m0, m2, m3, m6]; exact hp.1.1)),
      Or.inl (hV hK (z := x₆) (by simp) (by rw [hs, m0, m2, m3, m6]; exact hp.1.2))⟩
  · have hs := sum_finset4_real μ subgroupCarrier_K₂
      (by simp only [x₀_def, x₁_def, x₃_def, x₅_def]; decide)
    exact ⟨Or.inl (hU hK (by simp) (by rw [hs, m0, m1, m3, m5]; exact hp.2.1.1)),
      Or.inl (hV hK (z := x₅) (by simp) (by rw [hs, m0, m1, m3, m5]; exact hp.2.1.2))⟩
  · have hs := sum_finset4_real μ subgroupCarrier_K₃
      (by simp only [x₀_def, x₁_def, x₂_def, x₄_def]; decide)
    exact ⟨Or.inl (hU hK (by simp) (by rw [hs, m0, m1, m2, m4]; exact hp.2.2.1.1)),
      Or.inl (hV hK (z := x₄) (by simp) (by rw [hs, m0, m1, m2, m4]; exact hp.2.2.1.2))⟩
  · have hs := sum_finset4_real μ subgroupCarrier_K₄
      (by simp only [x₀_def, x₁_def, x₆_def, x₇_def]; decide)
    exact ⟨Or.inl (hU hK (by simp) (by rw [hs, m0, m1, m6, m7]; exact hp.2.2.2.1.1)),
      Or.inl (hV hK (z := x₇) (by simp) (by rw [hs, m0, m1, m6, m7]; exact hp.2.2.2.1.2))⟩
  · have hs := sum_finset4_real μ subgroupCarrier_K₅
      (by simp only [x₀_def, x₃_def, x₄_def, x₇_def]; decide)
    exact ⟨Or.inl (hU hK (by simp) (by rw [hs, m0, m3, m4, m7]; exact hp.2.2.2.2.1.1)),
      Or.inl (hV hK (z := x₇) (by simp) (by rw [hs, m0, m3, m4, m7]; exact hp.2.2.2.2.1.2))⟩
  · have hs := sum_finset4_real μ subgroupCarrier_K₆
      (by simp only [x₀_def, x₂_def, x₅_def, x₇_def]; decide)
    exact ⟨Or.inl (hU hK (by simp) (by rw [hs, m0, m2, m5, m7]; exact hp.2.2.2.2.2.1.1)),
      Or.inl (hV hK (z := x₇) (by simp) (by rw [hs, m0, m2, m5, m7]; exact hp.2.2.2.2.2.1.2))⟩
  · have hs := sum_finset4_real μ subgroupCarrier_K₇
      (by simp only [x₀_def, x₄_def, x₅_def, x₆_def]; decide)
    exact ⟨Or.inl (hU hK (by simp) (by rw [hs, m0, m4, m5, m6]; exact hp.2.2.2.2.2.2.1)),
      Or.inl (hV hK (z := x₅) (by simp) (by rw [hs, m0, m4, m5, m6]; exact hp.2.2.2.2.2.2.2))⟩

private def cubeCycEquiv : Z2Cube ≃+ Z2Cube where
  toFun x i := match i with | 0 => x 2 | 1 => x 0 | 2 => x 1
  invFun x i := match i with | 0 => x 1 | 1 => x 2 | 2 => x 0
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl

private lemma cubeCycEquiv_gens :
    cubeCycEquiv x₁ = x₂ ∧ cubeCycEquiv x₂ = x₃ ∧ cubeCycEquiv x₃ = x₁ :=
  ⟨by ext i; fin_cases i <;> rfl, by ext i; fin_cases i <;> rfl,
   by ext i; fin_cases i <;> rfl⟩

/-- **Theorem 2 (Sufficiency via Condition II.1)** (`main.tex:126-138, 808`): whenever the
parameters $(a, b, c) \ge 0$ satisfy `Theorem2Condition a b c`, the 3-generator generalized
Poisson measure `poisson3Gen x₁ x₂ x₃ a b c` satisfies Condition II.1 of Theorem 4. -/
theorem theorem2_condII1 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : Theorem2Condition a b c) : CondII1 (poisson3Gen x₁ x₂ x₃ a b c) := by
  obtain ⟨hcyc1, hcyc2, hcyc3⟩ := cubeCycEquiv_gens
  rcases h with hsys | hsys | hsys
  · exact theorem2_condII1_sys ha hb hc hsys
  · have hII := condII1_map_addEquiv cubeCycEquiv _ (theorem2_condII1_sys hb hc ha hsys)
    rw [poisson3Gen_map_addEquiv cubeCycEquiv b c a hb hc ha, hcyc1, hcyc2, hcyc3] at hII
    have hspec : poisson3GenSpec x₂ x₃ x₁ b c a = poisson3GenSpec x₁ x₂ x₃ a b c := by
      simp only [poisson3GenSpec_def]; abel
    rwa [poisson3Gen_def, hspec, ← poisson3Gen_def] at hII
  · have hII := condII1_map_addEquiv cubeCycEquiv.symm _ (theorem2_condII1_sys hc ha hb hsys)
    rw [poisson3Gen_map_addEquiv cubeCycEquiv.symm c a b hc ha hb,
      cubeCycEquiv.symm_apply_eq.mpr hcyc3.symm, cubeCycEquiv.symm_apply_eq.mpr hcyc1.symm,
      cubeCycEquiv.symm_apply_eq.mpr hcyc2.symm] at hII
    have hspec : poisson3GenSpec x₃ x₁ x₂ c a b = poisson3GenSpec x₁ x₂ x₃ a b c := by
      simp only [poisson3GenSpec_def]; abel
    rwa [poisson3Gen_def, hspec, ← poisson3Gen_def] at hII

private lemma walshCharFun_coeffC (μ : Measure Z2Cube)
    {K : AddSubgroup Z2Cube} (hK : K ∈ A2) (y : Z2Cube) :
    ∑ x : Z2Cube, coeffC K (fun z ↦ μ.real {z}) x * z2Sign x y =
      (if y = 0 ∨ y = annihilatorElem K then 1 else -1) * walshCharFun μ y := by
  simp_rw [coeffC_def, sub_mul, div_mul_eq_mul_div, Finset.sum_sub_distrib, ← Finset.sum_div]
  have hdouble : ∑ x : Z2Cube, (∑ w ∈ subgroupCarrier K, μ.real {x + w}) * z2Sign x y =
      (∑ w ∈ subgroupCarrier K, z2Sign w y) * walshCharFun μ y := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hcomp : ∑ x : Z2Cube, μ.real {x + w} * z2Sign x y =
        ∑ u : Z2Cube, μ.real {u} * z2Sign (u + w) y :=
      (Finset.sum_congr rfl fun x _ ↦
        congrArg (fun z ↦ μ.real {x + w} * z2Sign z y) (z2Pow_add_cancel_right x w).symm).trans
        (Equiv.sum_comp (Equiv.addRight w) (fun u ↦ μ.real {u} * z2Sign (u + w) y))
    rw [hcomp, walshCharFun_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [z2Sign_add_left]; ring
  rw [hdouble, sum_subgroupCarrier_z2Sign hK y, ← walshCharFun_def]; split_ifs <;> ring

private lemma walshCharFun_coeffD (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    {K : AddSubgroup Z2Cube} (hK : K ∈ A2) (y : Z2Cube) :
    ∑ x : Z2Cube, coeffD K (fun z ↦ μ.real {z}) x * z2Sign x y =
      (if y = 0 then 1 else if y = annihilatorElem K then -1 else 1) * walshCharFun μ y := by
  simp_rw [coeffD_def, sub_mul, Finset.sum_sub_distrib, walshCharFun_coeffC μ hK y]
  have hconst : ∑ x : Z2Cube, (1 / 4 : ℝ) * z2Sign x y = if y = 0 then 2 else 0 := by
    rw [← Finset.mul_sum]; simp_rw [z2Sign_comm _ y, sum_z2Sign_eq]; split_ifs <;> norm_num
  have hμ0 : walshCharFun μ 0 = 1 := by
    rw [walshCharFun_def]
    simp_rw [z2Sign_zero_right, mul_one, sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  rw [hconst]
  by_cases hy0 : y = 0
  · subst hy0; simp [hμ0]; norm_num
  · by_cases hyK : y = annihilatorElem K
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hy0,
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hyK) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hyK h]; ring
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hy0,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hy0, hyK⟩),
        ite_eq_right_iff.mpr fun h ↦ absurd h hyK]; ring

private lemma z2Sign_eq_one_iff {x y : Z2Cube} :
    z2Sign x y = 1 ↔ ∑ i : Fin 3, x i * y i = 0 := by
  rw [z2Sign_def]; split_ifs with h <;> simp [h]; norm_num

private lemma annihilatorElem_eq_of_forall {K : AddSubgroup Z2Cube} (hK : K ∈ A2) {y : Z2Cube}
    (hiff : ∀ w : Z2Cube, w ∈ K ↔ z2Sign w y = 1) : annihilatorElem K = y := by
  have heq : ∀ w : Z2Cube, z2Sign w (annihilatorElem K) = z2Sign w y := fun w ↦ by
    have hk := (mem_iff_z2Sign_annihilatorElem hK w).symm.trans (hiff w)
    rcases z2Sign_eq_one_or_neg_one w (annihilatorElem K) with h1 | h1 <;>
      rcases z2Sign_eq_one_or_neg_one w y with h2 | h2
    · rw [h1, h2]
    · exact absurd ((hk.mp h1).symm.trans h2) (by norm_num)
    · exact absurd ((hk.mpr h2).symm.trans h1) (by norm_num)
    · rw [h1, h2]
  have hsum : ∑ w : Z2Cube, z2Sign (annihilatorElem K + y) w = 8 := by
    have hall : ∀ w : Z2Cube, z2Sign (annihilatorElem K + y) w = 1 := fun w ↦ by
      rw [z2Sign_add_left, z2Sign_comm _ w, z2Sign_comm _ w, ← heq w, z2Sign_self_mul]
    rw [Finset.sum_congr rfl fun w _ ↦ hall w, Finset.sum_const, Finset.card_univ,
      Fintype.card_congr cubeElemEquiv.symm, Fintype.card_fin]; norm_num
  rw [sum_z2Sign_eq] at hsum; split_ifs at hsum with h0
  · simpa using congrArg (fun w ↦ w + y) h0
  · norm_num at hsum

private lemma not_hasTrivial_of_signFlip (μ : Measure Z2Cube)
    (hpos : ∀ y : Z2Cube, 0 < walshCharFun μ y) (b ε : Z2Cube → ℝ)
    (hb0 : ∀ x : Z2Cube, 0 ≤ b x) (hsum : ∑ x : Z2Cube, b x = 1)
    (hε : ∀ y : Z2Cube, ε y = 1 ∨ ε y = -1)
    (hchar : ∀ y : Z2Cube, ∑ x : Z2Cube, b x * z2Sign x y = ε y * walshCharFun μ y)
    {p q : Z2Cube} (hflip : ε (p + q) ≠ ε p * ε q) : ¬ HasTrivialEquivalenceClass μ := by
  obtain ⟨ν, hν, hν_eq⟩ := exists_cube_measure_of_weights b hb0 hsum
  have hν_char : ∀ y : Z2Cube, walshCharFun ν y = ε y * walshCharFun μ y := fun y ↦ by
    rw [walshCharFun_def]; simp_rw [hν_eq]; exact hchar y
  have heq : ∀ y : Z2Cube, |walshCharFun ν y| = |walshCharFun μ y| := fun y ↦ by
    rw [hν_char y, abs_mul]; rcases hε y with h | h <;> rw [h] <;> simp
  intro htriv; rw [hasTrivialEquivalenceClass_z2Pow_iff] at htriv
  obtain ⟨g, hg⟩ := htriv.2 ν hν heq
  have hsign : ∀ y : Z2Cube, z2Sign g y = ε y := fun y ↦ by
    have h1 := congrArg (fun ρ ↦ walshCharFun ρ y) hg
    rw [walshCharFun_shiftMeasure, hν_char y] at h1
    exact (mul_right_cancel₀ (hpos y).ne' h1).symm
  apply hflip; rw [← hsign (p + q), ← hsign p, ← hsign q, z2Sign_add_right]

private lemma not_inU_of_four {μ : Measure Z2Cube} {S : Finset Z2Cube} {p q r s : Z2Cube}
    (hne : S.Nonempty) (hS : S = {p, q, r, s})
    (hp : 2 * μ.real {p} ≤ μ.real (S : Set Z2Cube))
    (hq : 2 * μ.real {q} ≤ μ.real (S : Set Z2Cube))
    (hr : 2 * μ.real {r} ≤ μ.real (S : Set Z2Cube))
    (hs : 2 * μ.real {s} ≤ μ.real (S : Set Z2Cube)) : ¬ InU μ S := by
  intro hU; rw [inU_iff, setMaxMass_of_nonempty μ hne] at hU
  have hle : S.sup' hne (fun x ↦ μ.real {x}) ≤ μ.real (S : Set Z2Cube) / 2 := by
    refine Finset.sup'_le hne _ fun x hx ↦ ?_; rw [hS] at hx
    rcases (by simpa using hx : x = p ∨ x = q ∨ x = r ∨ x = s) with rfl | rfl | rfl | rfl <;>
      linarith
  linarith

private lemma pair3_poly_bounds {u v w : ℝ} (hu0 : 0 < u) (hv0 : 0 < v) (hw0 : 0 < w)
    (hu1 : u ≤ 1) (_hv1 : v ≤ 1) (hw1 : w ≤ 1) (hle : u + v + u * v ≤ 1) :
    let m0 := (1 + u) * (1 + v) * (1 + w) / 8; let m1 := (1 - u) * (1 + v) * (1 + w) / 8
    let m2 := (1 + u) * (1 - v) * (1 + w) / 8; let m3 := (1 + u) * (1 + v) * (1 - w) / 8
    let m4 := (1 - u) * (1 - v) * (1 + w) / 8; let m5 := (1 - u) * (1 + v) * (1 - w) / 8
    let m6 := (1 + u) * (1 - v) * (1 - w) / 8; let m7 := (1 - u) * (1 - v) * (1 - w) / 8
    m1 ≤ m0 ∧ m2 ≤ m0 ∧ m4 ≤ m0 ∧ 2 * m0 ≤ m0 + m1 + m2 + m4 ∧
      m5 ≤ m3 ∧ m6 ≤ m3 ∧ m7 ≤ m3 ∧ 2 * m3 ≤ m3 + m5 + m6 + m7 := by
  have p1 := mul_nonneg (by linarith : 0 ≤ 1 + v) (by linarith : 0 ≤ 1 + w)
  have p2 := mul_nonneg (by linarith : 0 ≤ 1 + u) (by linarith : 0 ≤ 1 + w)
  have p3 := mul_nonneg (by linarith : 0 ≤ 1 + w) (by linarith : 0 ≤ 1 - u)
  have p4 := mul_nonneg (by linarith : 0 ≤ 1 + w) (by linarith : 0 ≤ 1 + v)
  have p5 := mul_nonneg (by linarith : 0 ≤ 1 + v) (by linarith : 0 ≤ 1 - w)
  have p6 := mul_nonneg (by linarith : 0 ≤ 1 + u) (by linarith : 0 ≤ 1 - w)
  have p7 := mul_nonneg (by linarith : 0 ≤ 1 - w) (by linarith : 0 ≤ u + v)
  have p8 := mul_nonneg (by linarith : 0 ≤ 1 + w) (by linarith : 0 ≤ 1 - (u + v + u * v))
  have p9 := mul_nonneg (by linarith : 0 ≤ 1 - w) (by linarith : 0 ≤ 1 - (u + v + u * v))
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma theorem2_necessity_pair3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hle : Real.exp (-2 * a) + Real.exp (-2 * b) + Real.exp (-2 * a) * Real.exp (-2 * b) ≤ 1) :
    ¬ HasTrivialEquivalenceClass (poisson3Gen x₁ x₂ x₃ a b c) := by
  set μ := poisson3Gen x₁ x₂ x₃ a b c
  have := isFiniteMeasure_poisson3GenSpec x₁ x₂ x₃ a b c
  have : IsProbabilityMeasure μ := generalizedPoisson_isProbabilityMeasure _
  have hpos : ∀ y : Z2Cube, 0 < walshCharFun μ y := fun y ↦ by
    rw [walshCharFun_poisson3Gen x₁ x₂ x₃ ha hb hc y]; exact Real.exp_pos _
  have hp := pair3_poly_bounds (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (by linarith : -2 * a ≤ 0))
    (Real.exp_le_one_iff.mpr (by linarith : -2 * b ≤ 0))
    (Real.exp_le_one_iff.mpr (by linarith : -2 * c ≤ 0)) hle
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7⟩ := poisson3Gen_masses ha hb hc
  simp only [mass_def, cubeElem_def] at m0 m1 m2 m3 m4 m5 m6 m7
  have hann3 : annihilatorElem K₃ = x₃ := annihilatorElem_eq_of_forall K₃_mem_A2 fun z ↦ by
    rw [mem_K₃_iff, z2Sign_eq_one_iff]
    fin_cases z <;> simp only [x₀_def, x₁_def, x₂_def, x₃_def, x₄_def] <;> decide
  have hsK : μ.real (subgroupCarrier K₃ : Set Z2Cube) =
      μ.real {x₀} + μ.real {x₁} + μ.real {x₂} + μ.real {x₄} :=
    sum_finset4_real μ subgroupCarrier_K₃ (by simp only [x₀_def, x₁_def, x₂_def, x₄_def]; decide)
  have hsC : μ.real (cosetCompl K₃ : Set Z2Cube) =
      μ.real {x₃} + μ.real {x₅} + μ.real {x₆} + μ.real {x₇} :=
    sum_finset4_real μ cosetCompl_K₃ (by simp only [x₃_def, x₅_def, x₆_def, x₇_def]; decide)
  have hnotU1 : ¬ InU μ (subgroupCarrier K₃) :=
    not_inU_of_four (subgroupCarrier_A2_nonempty K₃_mem_A2).1 subgroupCarrier_K₃
      (by rw [hsK, m0, m1, m2, m4]; exact hp.2.2.2.1)
      (by rw [hsK, m0, m1, m2, m4]; linarith [hp.1, hp.2.2.2.1])
      (by rw [hsK, m0, m1, m2, m4]; linarith [hp.2.1, hp.2.2.2.1])
      (by rw [hsK, m0, m1, m2, m4]; linarith [hp.2.2.1, hp.2.2.2.1])
  have hnotU2 : ¬ InU μ (cosetCompl K₃) :=
    not_inU_of_four (subgroupCarrier_A2_nonempty K₃_mem_A2).2 cosetCompl_K₃
      (by rw [hsC, m3, m5, m6, m7]; exact hp.2.2.2.2.2.2.2)
      (by rw [hsC, m3, m5, m6, m7]; linarith [hp.2.2.2.2.1, hp.2.2.2.2.2.2.2])
      (by rw [hsC, m3, m5, m6, m7]; linarith [hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.2])
      (by rw [hsC, m3, m5, m6, m7]; linarith [hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2])
  have hsum1 : ∑ x : Z2Cube, coeffC K₃ (fun z ↦ μ.real {z}) x = 1 := by
    have h0 := walshCharFun_coeffC μ K₃_mem_A2 0
    simp only [z2Sign_zero_right, mul_one, true_or, ↓reduceIte, one_mul] at h0
    rw [h0, walshCharFun_def]
    simp_rw [z2Sign_zero_right, mul_one, sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hx12 : x₁ + x₂ = x₄ := by simp only [x₁_def, x₂_def, x₄_def]; decide
  refine not_hasTrivial_of_signFlip μ hpos _ _
    (fun x ↦ by simpa using (familyC_nonneg_iff μ K₃_mem_A2 0).mpr ⟨hnotU1, hnotU2⟩ x)
    hsum1 (fun y ↦ by split_ifs <;> simp) (walshCharFun_coeffC μ K₃_mem_A2) (p := x₁) (q := x₂) ?_
  have hne : x₁ ≠ 0 ∧ x₁ ≠ x₃ ∧ x₂ ≠ 0 ∧ x₂ ≠ x₃ ∧ x₁ + x₂ ≠ 0 ∧ x₁ + x₂ ≠ x₃ := by
    rw [hx12]; simp only [x₁_def, x₂_def, x₃_def, x₄_def]; decide
  rw [hann3]; simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]
  norm_num

private lemma all_pairs_poly_bounds {u v w : ℝ} (hu0 : 0 < u) (hv0 : 0 < v) (hw0 : 0 < w)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) (hw1 : w ≤ 1)
    (hQa : u - v + w + u * v + v * w - w * u + u * v * w ≤ 1)
    (hQb : v - w + u + v * w + w * u - u * v + u * v * w ≤ 1)
    (hQc : w - u + v + w * u + u * v - v * w + u * v * w ≤ 1) :
    let m0 := (1 + u) * (1 + v) * (1 + w) / 8; let m4 := (1 - u) * (1 - v) * (1 + w) / 8
    let m5 := (1 - u) * (1 + v) * (1 - w) / 8; let m6 := (1 + u) * (1 - v) * (1 - w) / 8
    let s := m0 + m4 + m5 + m6
    s / 2 - 1 / 4 ≤ m0 ∧ s / 2 - 1 / 4 ≤ m4 ∧ s / 2 - 1 / 4 ≤ m5 ∧ s / 2 - 1 / 4 ≤ m6 ∧
      1 - s ≤ 1 / 2 := by
  have p_uvw : 0 < u * v * w := mul_pos (mul_pos hu0 hv0) hw0
  have p_uv : u * v ≤ 1 := by simpa using mul_le_mul hu1 hv1 hv0.le zero_le_one
  have p_uvw1 : u * v * w ≤ 1 := by simpa using mul_le_mul p_uv hw1 hw0.le zero_le_one
  have p_sum : 0 ≤ u * v + v * w + w * u := by positivity
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma theorem2_necessity_all_pairs {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (huv : 1 < Real.exp (-2 * a) + Real.exp (-2 * b) + Real.exp (-2 * a) * Real.exp (-2 * b))
    (hvw : 1 < Real.exp (-2 * b) + Real.exp (-2 * c) + Real.exp (-2 * b) * Real.exp (-2 * c))
    (hwu : 1 < Real.exp (-2 * c) + Real.exp (-2 * a) + Real.exp (-2 * c) * Real.exp (-2 * a))
    (hnot : ¬ Theorem2Condition a b c) :
    ¬ HasTrivialEquivalenceClass (poisson3Gen x₁ x₂ x₃ a b c) := by
  set μ := poisson3Gen x₁ x₂ x₃ a b c
  have := isFiniteMeasure_poisson3GenSpec x₁ x₂ x₃ a b c
  have : IsProbabilityMeasure μ := generalizedPoisson_isProbabilityMeasure _
  have hpos : ∀ y : Z2Cube, 0 < walshCharFun μ y := fun y ↦ by
    rw [walshCharFun_poisson3Gen x₁ x₂ x₃ ha hb hc y]; exact Real.exp_pos _
  set u := Real.exp (-2 * a); set v := Real.exp (-2 * b); set w := Real.exp (-2 * c)
  have he_abc : Real.exp (-2 * (a + b + c)) = u * v * w := by simp only [exp_neg2_add]; ring
  have hQa : u - v + w + u * v + v * w - w * u + u * v * w ≤ 1 := by
    by_contra hlt; apply hnot; left
    refine ⟨by rwa [exp_neg2_add], by rwa [exp_neg2_add], ?_⟩
    simp only [exp_neg2_add, he_abc]; linarith
  have hQb : v - w + u + v * w + w * u - u * v + u * v * w ≤ 1 := by
    by_contra hlt; apply hnot; right; left
    refine ⟨by rwa [exp_neg2_add], by rwa [exp_neg2_add], ?_⟩
    have h : Real.exp (-2 * (b + c + a)) = u * v * w := by
      rw [show b + c + a = a + b + c by ring]; exact he_abc
    simp only [exp_neg2_add, h]; linarith
  have hQc : w - u + v + w * u + u * v - v * w + u * v * w ≤ 1 := by
    by_contra hlt; apply hnot; right; right
    refine ⟨by rwa [exp_neg2_add], by rwa [exp_neg2_add], ?_⟩
    have h : Real.exp (-2 * (c + a + b)) = u * v * w := by
      rw [show c + a + b = a + b + c by ring]; exact he_abc
    simp only [exp_neg2_add, h]; linarith
  have hp := all_pairs_poly_bounds (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (by linarith : -2 * a ≤ 0))
    (Real.exp_le_one_iff.mpr (by linarith : -2 * b ≤ 0))
    (Real.exp_le_one_iff.mpr (by linarith : -2 * c ≤ 0)) hQa hQb hQc
  obtain ⟨m0, _, _, _, m4, m5, m6, _⟩ := poisson3Gen_masses ha hb hc
  simp only [mass_def, cubeElem_def] at m0 m4 m5 m6
  have hann7 : annihilatorElem K₇ = x₇ := annihilatorElem_eq_of_forall K₇_mem_A2 fun z ↦ by
    rw [mem_K₇_iff, z2Sign_eq_one_iff]
    fin_cases z <;> simp only [x₀_def, x₄_def, x₅_def, x₆_def, x₇_def] <;> decide
  have hs7 : μ.real (subgroupCarrier K₇ : Set Z2Cube) =
      μ.real {x₀} + μ.real {x₄} + μ.real {x₅} + μ.real {x₆} :=
    sum_finset4_real μ subgroupCarrier_K₇ (by simp only [x₀_def, x₄_def, x₅_def, x₆_def]; decide)
  have hnotV1 : ¬ InV μ (subgroupCarrier K₇) := by
    rw [inV_iff, setMinMass_of_nonempty μ (subgroupCarrier_A2_nonempty K₇_mem_A2).1, not_lt]
    have hle : μ.real (subgroupCarrier K₇ : Set Z2Cube) / 2 - 1 / 4 ≤
        (subgroupCarrier K₇).inf' (subgroupCarrier_A2_nonempty K₇_mem_A2).1
          (fun x ↦ μ.real {x}) := by
      refine Finset.le_inf' _ _ fun z hz ↦ ?_; rw [subgroupCarrier_K₇] at hz
      rcases (by simpa using hz : z = x₀ ∨ z = x₄ ∨ z = x₅ ∨ z = x₆) with
        rfl | rfl | rfl | rfl <;> rw [hs7, m0, m4, m5, m6] <;>
        first | exact hp.1 | exact hp.2.1 | exact hp.2.2.1 | exact hp.2.2.2.1
    linarith
  have hnotV2 : ¬ InV μ (cosetCompl K₇) := by
    rw [inV_iff, setMinMass_of_nonempty μ (subgroupCarrier_A2_nonempty K₇_mem_A2).2, not_lt]
    have hsum_tot := sum_subgroupCarrier_add_cosetCompl μ K₇
    have hmin0 : 0 ≤ (cosetCompl K₇).inf' (subgroupCarrier_A2_nonempty K₇_mem_A2).2
        (fun x ↦ μ.real {x}) := (Finset.le_inf'_iff _ _).mpr fun _ _ ↦ measureReal_nonneg
    rw [hs7, m0, m4, m5, m6] at hsum_tot; linarith [hp.2.2.2.2]
  have hsum1 : ∑ x : Z2Cube, coeffD K₇ (fun z ↦ μ.real {z}) x = 1 := by
    have h0 := walshCharFun_coeffD μ K₇_mem_A2 0
    simp only [z2Sign_zero_right, mul_one, ↓reduceIte, one_mul] at h0
    rw [h0, walshCharFun_def]
    simp_rw [z2Sign_zero_right, mul_one, sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have hx16 : x₁ + x₆ = x₇ := by simp only [x₁_def, x₆_def, x₇_def]; decide
  refine not_hasTrivial_of_signFlip μ hpos _ _
    (fun x ↦ by simpa using (familyD_nonneg_iff μ K₇_mem_A2 0).mpr ⟨hnotV1, hnotV2⟩ x)
    hsum1 (fun y ↦ by split_ifs <;> simp) (walshCharFun_coeffD μ K₇_mem_A2) (p := x₁) (q := x₆) ?_
  have h07 : annihilatorElem K₇ ≠ 0 := annihilatorElem_ne_zero K₇_mem_A2
  have hne : x₁ ≠ 0 ∧ x₁ ≠ x₇ ∧ x₆ ≠ 0 ∧ x₆ ≠ x₇ ∧ x₁ + x₆ = x₇ := by
    rw [hx16]; simp only [x₁_def, x₆_def, x₇_def]; decide
  rw [hann7]; simp [hann7 ▸ h07, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]; norm_num

/-- **Theorem 2 (Necessity)** (`main.tex:126-138`): if $v_1, v_2, v_3$ generate $\mathbb{Z}_2^3$
and $(a, b, c) \ge 0$ fail `Theorem2Condition a b c`, then `poisson3Gen v₁ v₂ v₃ a b c` does not
have a trivial equivalence class. -/
theorem theorem2_necessity {v₁ v₂ v₃ : Z2Cube}
    (hv : AddSubgroup.closure ({v₁, v₂, v₃} : Set Z2Cube) = ⊤)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hnot : ¬ Theorem2Condition a b c) :
    ¬ HasTrivialEquivalenceClass (poisson3Gen v₁ v₂ v₃ a b c) := by
  obtain ⟨e, he1, he2, he3⟩ := mkCubeAddEquiv_of_generators hv
  have hmap : (poisson3Gen x₁ x₂ x₃ a b c).map e = poisson3Gen v₁ v₂ v₃ a b c := by
    rw [poisson3Gen_map_addEquiv e a b c ha hb hc, he1, he2, he3]
  rw [← hmap, hasTrivialEquivalenceClass_map_addEquiv]
  obtain ⟨hcyc1, hcyc2, hcyc3⟩ := cubeCycEquiv_gens
  by_cases huv : 1 < Real.exp (-2 * a) + Real.exp (-2 * b) + Real.exp (-2 * a) * Real.exp (-2 * b)
  · by_cases hvw : 1 < Real.exp (-2 * b) + Real.exp (-2 * c) + Real.exp (-2 * b) * Real.exp (-2 * c)
    · by_cases hwu :
          1 < Real.exp (-2 * c) + Real.exp (-2 * a) + Real.exp (-2 * c) * Real.exp (-2 * a)
      · exact theorem2_necessity_all_pairs ha hb hc huv hvw hwu hnot
      · have hm : (poisson3Gen x₁ x₂ x₃ c a b).map cubeCycEquiv.symm =
            poisson3Gen x₁ x₂ x₃ a b c := by
          rw [poisson3Gen_map_addEquiv cubeCycEquiv.symm c a b hc ha hb,
            cubeCycEquiv.symm_apply_eq.mpr hcyc3.symm, cubeCycEquiv.symm_apply_eq.mpr hcyc1.symm,
            cubeCycEquiv.symm_apply_eq.mpr hcyc2.symm, poisson3Gen_def,
            show poisson3GenSpec x₃ x₁ x₂ c a b = poisson3GenSpec x₁ x₂ x₃ a b c by
              simp only [poisson3GenSpec_def]; abel, ← poisson3Gen_def]
        rw [← hm, hasTrivialEquivalenceClass_map_addEquiv]
        exact theorem2_necessity_pair3 hc ha hb (le_of_not_gt hwu)
    · have hm : (poisson3Gen x₁ x₂ x₃ b c a).map cubeCycEquiv = poisson3Gen x₁ x₂ x₃ a b c := by
        rw [poisson3Gen_map_addEquiv cubeCycEquiv b c a hb hc ha, hcyc1, hcyc2, hcyc3,
          poisson3Gen_def, show poisson3GenSpec x₂ x₃ x₁ b c a = poisson3GenSpec x₁ x₂ x₃ a b c by
            simp only [poisson3GenSpec_def]; abel, ← poisson3Gen_def]
      rw [← hm, hasTrivialEquivalenceClass_map_addEquiv]
      exact theorem2_necessity_pair3 hb hc ha (le_of_not_gt hvw)
  · exact theorem2_necessity_pair3 ha hb hc (le_of_not_gt huv)

end Theorem2

end Papers.arxiv_2212_05325
