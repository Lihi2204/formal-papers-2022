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
public import Papers.arxiv_2212_05325.PriorTheorems

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2212_05325.MainTheorem
import Papers.arxiv_2212_05325.MainTheoremNorm
import Papers.arxiv_2212_05325.Subgroups
import Papers.arxiv_2212_05325.SymmetryInvariance
import Papers.arxiv_2212_05325.WalshFourier

/-!
# Section 4 Derivations of Theorems 1–3 from Theorem 4

This module formalizes Section 4 of `arXiv:2212.05325`, deriving the sufficiency directions of
Theorem 1 (for $l = 3$), Theorem 2, and Theorem 3 directly from Theorem 4 (`theorem4`), and
completing the full characterization `theorem2`.

## Main declarations

* `theorem2_sufficiency_from_theorem4`: sufficiency in Theorem 2 derived from `theorem2_condII1`
  and `theorem4`.
* `theorem2`: full `↔` characterization of $TEC(\mathbb{Z}_2^3)$ for 3-generator generalized
  Poisson measures `poisson3Gen`.
* `theorem1_l3_sufficiency_from_theorem4`: sufficiency in Theorem 1 for $l = 3$
  ($0 < \lambda < \ln 3$) derived from item II.1 of `theorem4`.
* `theorem3_sufficiency_from_theorem4`: sufficiency in Theorem 3 ($TEC(\mathbb{Z}_2^2)$) derived
  from `theorem4` across all six Section 4 cases via the embedding
  $\mathbb{Z}_2^2 \hookrightarrow \mathbb{Z}_2^3$.

## Source correspondence

* `main.tex`, Section 1 (Theorem 2, lines 126–138) and Section 4
  (lines 796–881).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05325

open MeasureTheory
open scoped ENNReal

private lemma x₀_eq_zero : x₀ = 0 := by rw [x₀_def]; decide

private lemma isProbabilityMeasure_map_z2Pow {l m : ℕ} (μ : Measure (Z2Pow l))
    [IsProbabilityMeasure μ] (f : Z2Pow l → Z2Pow m) :
    IsProbabilityMeasure (μ.map f) where
  measure_univ := by
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]

private lemma exp_neg2_add (x y : ℝ) :
    Real.exp (-2 * (x + y)) = Real.exp (-2 * x) * Real.exp (-2 * y) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma maxMass_eq_zero_of_le (μ : Measure Z2Cube)
    (h : ∀ i : Fin 8, mass μ i ≤ mass μ 0) : maxMass μ = mass μ 0 := by
  rw [maxMass_def]
  exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ h i)
    (Finset.le_sup' (fun i : Fin 8 ↦ mass μ i) (Finset.mem_univ 0))

private lemma isFiniteMeasure_poisson3GenSpec (v₁ v₂ v₃ : Z2Cube) (a b c : ℝ) :
    IsFiniteMeasure (poisson3GenSpec v₁ v₂ v₃ a b c) :=
  ⟨by rw [poisson3GenSpec_def, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
    Measure.dirac_apply_of_mem (Set.mem_univ _)]; simp [ENNReal.add_lt_top]⟩

private lemma walshCharFun_poisson3Gen_std {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (y : Z2Cube) :
    walshCharFun (poisson3Gen x₁ x₂ x₃ a b c) y =
      Real.exp (a * (z2Sign x₁ y - 1) + b * (z2Sign x₂ y - 1) + c * (z2Sign x₃ y - 1)) := by
  have := isFiniteMeasure_poisson3GenSpec x₁ x₂ x₃ a b c
  rw [poisson3Gen_def, walshCharFun_generalizedPoisson]; congr 1
  have hdir (v x : Z2Cube) : (Measure.dirac v) {x} = if x = v then 1 else 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply]; simp [eq_comm]
  have hlt (v x : Z2Cube) (r : ℝ) : (ENNReal.ofReal r • Measure.dirac v) {x} ≠ ⊤ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hpt (x : Z2Cube) : (poisson3GenSpec x₁ x₂ x₃ a b c).real {x} =
      (if x = x₁ then a else 0) + (if x = x₂ then b else 0) + (if x = x₃ then c else 0) := by
    rw [poisson3GenSpec_def, Measure.real_def, add_apply, add_apply,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hlt x₁ x a, hlt x₂ x b⟩) (hlt x₃ x c),
      ENNReal.toReal_add (hlt x₁ x a) (hlt x₂ x b), smul_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hdir x₁ x, hdir x₂ x, hdir x₃ x]
    split_ifs <;> simp [ha, hb, hc]
  simp_rw [hpt, add_mul, Finset.sum_add_distrib]
  have hterm (v : Z2Cube) (r : ℝ) :
      ∑ x : Z2Cube, (if x = v then r else 0) * (z2Sign x y - 1) = r * (z2Sign v y - 1) := by
    rw [Finset.sum_eq_single v (fun _ _ h ↦ by simp [h]) (fun hv ↦ absurd (Finset.mem_univ v) hv)]
    simp
  rw [hterm x₁ a, hterm x₂ b, hterm x₃ c]

private lemma poisson3Gen_masses_std {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    let μ := poisson3Gen x₁ x₂ x₃ a b c
    let u := Real.exp (-2 * a); let v := Real.exp (-2 * b); let w := Real.exp (-2 * c)
    mass μ 0 = (1 + u) * (1 + v) * (1 + w) / 8 ∧
    mass μ 1 = (1 - u) * (1 + v) * (1 + w) / 8 ∧
    mass μ 2 = (1 + u) * (1 - v) * (1 + w) / 8 ∧
    mass μ 3 = (1 + u) * (1 + v) * (1 - w) / 8 ∧
    mass μ 4 = (1 - u) * (1 - v) * (1 + w) / 8 ∧
    mass μ 5 = (1 - u) * (1 + v) * (1 - w) / 8 ∧
    mass μ 6 = (1 + u) * (1 - v) * (1 - w) / 8 ∧
    mass μ 7 = (1 - u) * (1 - v) * (1 - w) / 8 := by
  intro μ u v w
  have hw := walshCharFun_poisson3Gen_std ha hb hc
  have s1 {x y : Z2Cube} (h : ∑ i : Fin 3, x i * y i = 0) : z2Sign x y = 1 := by
    rw [z2Sign_def, ite_eq_left_iff]; exact fun hn ↦ absurd h hn
  have s0 {x y : Z2Cube} (h : ∑ i : Fin 3, x i * y i ≠ 0) : z2Sign x y = -1 := by
    rw [z2Sign_def, ite_eq_right_iff]; exact fun he ↦ absurd he h
  have hw0 : walshCharFun μ x₀ = 1 := by
    rw [hw, s1 (by decide), s1 (by decide), s1 (by decide)]; norm_num
  have hw1 : walshCharFun μ x₁ = u := by
    rw [hw, s0 (by decide), s1 (by decide), s1 (by decide)]; congr 1; ring
  have hw2 : walshCharFun μ x₂ = v := by
    rw [hw, s1 (by decide), s0 (by decide), s1 (by decide)]; congr 1; ring
  have hw3 : walshCharFun μ x₃ = w := by
    rw [hw, s1 (by decide), s1 (by decide), s0 (by decide)]; congr 1; ring
  have hw4 : walshCharFun μ x₄ = u * v := by
    rw [hw, s0 (by decide), s0 (by decide), s1 (by decide), ← Real.exp_add]; congr 1; ring
  have hw5 : walshCharFun μ x₅ = u * w := by
    rw [hw, s0 (by decide), s1 (by decide), s0 (by decide), ← Real.exp_add]; congr 1; ring
  have hw6 : walshCharFun μ x₆ = v * w := by
    rw [hw, s1 (by decide), s0 (by decide), s0 (by decide), ← Real.exp_add]; congr 1; ring
  have hw7 : walshCharFun μ x₇ = u * v * w := by
    rw [hw, s0 (by decide), s0 (by decide), s0 (by decide), ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hev := walshCharFun_z2Cube_eval μ
  rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] at hev
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := hev
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

/-- **Theorem 2 (Sufficiency from Theorem 4)** (`main.tex:126-138, 808`): for any generators
$v_1, v_2, v_3$ of $\mathbb{Z}_2^3$ and parameters $a, b, c \ge 0$ satisfying
`Theorem2Condition a b c`, `poisson3Gen v₁ v₂ v₃ a b c` has a trivial equivalence class, derived
directly from Condition II.1 of `theorem4`. -/
theorem theorem2_sufficiency_from_theorem4 {v₁ v₂ v₃ : Z2Cube}
    (hv : AddSubgroup.closure ({v₁, v₂, v₃} : Set Z2Cube) = ⊤)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : Theorem2Condition a b c) :
    HasTrivialEquivalenceClass (poisson3Gen v₁ v₂ v₃ a b c) := by
  let μ₀ := poisson3Gen x₁ x₂ x₃ a b c
  have := isFiniteMeasure_poisson3GenSpec x₁ x₂ x₃ a b c
  have : IsProbabilityMeasure μ₀ := by
    rw [show μ₀ = generalizedPoisson (poisson3GenSpec x₁ x₂ x₃ a b c) from poisson3Gen_def ..]
    exact generalizedPoisson_isProbabilityMeasure _
  set u := Real.exp (-2 * a); set v := Real.exp (-2 * b); set w := Real.exp (-2 * c)
  have hu0 : 0 < u := Real.exp_pos _; have hv0 : 0 < v := Real.exp_pos _
  have hw0 : 0 < w := Real.exp_pos _
  have hu1 : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hv1 : v ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hw1 : w ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7⟩ := poisson3Gen_masses_std ha hb hc
  have hmax : maxMass μ₀ = mass μ₀ 0 := maxMass_eq_zero_of_le μ₀ fun i ↦ by
    fin_cases i <;> [rfl; (change mass μ₀ 1 ≤ _; rw [m0, m1]);
      (change mass μ₀ 2 ≤ _; rw [m0, m2]); (change mass μ₀ 3 ≤ _; rw [m0, m3]);
      (change mass μ₀ 4 ≤ _; rw [m0, m4]); (change mass μ₀ 5 ≤ _; rw [m0, m5]);
      (change mass μ₀ 6 ≤ _; rw [m0, m6]); (change mass μ₀ 7 ≤ _; rw [m0, m7])] <;>
      gcongr <;> linarith
  have hprod : 2 < (1 + u) * (1 + v) * (1 + w) := by
    rcases (theorem2Condition_iff a b c).mp h with hsys | hsys | hsys
    · obtain ⟨h1, _⟩ := (theorem2System_iff a b c).mp hsys; rw [exp_neg2_add] at h1
      exact (by linarith : 2 < (1 + u) * (1 + v)).trans_le
        (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 1 + w))
    · obtain ⟨h1, _⟩ := (theorem2System_iff b c a).mp hsys; rw [exp_neg2_add] at h1
      linarith [le_mul_of_one_le_left (by positivity : 0 ≤ (1 + v) * (1 + w))
        (by linarith : 1 ≤ 1 + u)]
    · obtain ⟨h1, _⟩ := (theorem2System_iff c a b).mp hsys; rw [exp_neg2_add] at h1
      linarith [le_mul_of_one_le_right (by positivity : 0 ≤ (1 + w) * (1 + u))
        (by linarith : 1 ≤ 1 + v)]
  have hgt : maxMass μ₀ > 1 / 4 := by rw [hmax, m0]; linarith
  have hS₀ : SatisfiesMainConditions μ₀ := by
    rw [satisfiesMainConditions_iff]
    exact ⟨H₁, H₁_mem_A1, K₁, K₁_mem_A2, disjoint_H1_K1,
      Or.inr ⟨hgt, Or.inl (theorem2_condII1 ha hb hc h)⟩⟩
  have hTEC₀ : HasTrivialEquivalenceClass μ₀ := (theorem4 μ₀ hmax).mpr hS₀
  obtain ⟨e, he1, he2, he3⟩ := mkCubeAddEquiv_of_generators hv
  have hmap : μ₀.map e = poisson3Gen v₁ v₂ v₃ a b c := by
    rw [poisson3Gen_map_addEquiv e a b c ha hb hc, he1, he2, he3]
  rwa [← hmap, hasTrivialEquivalenceClass_map_addEquiv]

/-- **Theorem 2** (`main.tex:126-138`): for any generators $v_1, v_2, v_3$ of $\mathbb{Z}_2^3$
and parameters $a, b, c \ge 0$, the 3-generator generalized Poisson distribution
`poisson3Gen v₁ v₂ v₃ a b c` has a trivial equivalence class if and only if
`Theorem2Condition a b c` holds. -/
theorem theorem2 {v₁ v₂ v₃ : Z2Cube}
    (hv : AddSubgroup.closure ({v₁, v₂, v₃} : Set Z2Cube) = ⊤)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    HasTrivialEquivalenceClass (poisson3Gen v₁ v₂ v₃ a b c) ↔ Theorem2Condition a b c :=
  ⟨fun hTEC ↦ by_contra fun hnot ↦ theorem2_necessity hv ha hb hc hnot hTEC,
    theorem2_sufficiency_from_theorem4 hv ha hb hc⟩

/-- **Theorem 1 ($l = 3$, Sufficiency from Theorem 4)** (`main.tex:801-806`): for
$0 < \lambda < \ln 3$, the generalized Poisson measure $\Pi_{\lambda m}$ on $\mathbb{Z}_2^3$
satisfies Condition II.1 of Theorem 4 and therefore belongs to $TEC(\mathbb{Z}_2^3)$. -/
theorem theorem1_l3_sufficiency_from_theorem4 {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : lam < Real.log 3) :
    HasTrivialEquivalenceClass (generalizedPoisson (ENNReal.ofReal lam • haarZ2Pow 3)) := by
  have := haarZ2Pow_isProbabilityMeasure 3
  let ρ := ENNReal.ofReal lam • haarZ2Pow 3
  have : IsFiniteMeasure ρ :=
    ⟨by rw [smul_apply, measure_univ, smul_eq_mul, mul_one]; exact ENNReal.ofReal_lt_top⟩
  let μ := generalizedPoisson ρ
  have : IsProbabilityMeasure μ := generalizedPoisson_isProbabilityMeasure ρ
  have hwalsh (y : Z2Cube) : walshCharFun μ y = if y = 0 then 1 else Real.exp (-lam) := by
    rw [walshCharFun_generalizedPoisson ρ y]
    have hρ (x : Z2Cube) : ρ.real {x} = lam / 8 := by
      rw [Measure.real_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hlam0.le, ← Measure.real_def, haarZ2Pow_real_singleton 3 x]; ring
    have hsum : ∑ x : Z2Cube, z2Sign x y = if y = 0 then (8 : ℝ) else 0 := by
      simp_rw [z2Sign_comm _ y]
      simpa [show (2 : ℝ) ^ 3 = 8 by norm_num] using sum_z2Sign_eq y
    have hexp : ∑ x : Z2Cube, ρ.real {x} * (z2Sign x y - 1) = if y = 0 then 0 else -lam := by
      simp_rw [hρ, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        show Fintype.card Z2Cube = 8 by decide, nsmul_eq_mul, mul_one, hsum]
      split_ifs <;> ring
    rw [hexp]; split_ifs <;> simp
  set e := Real.exp (-lam)
  have hwalsh0 : walshCharFun μ x₀ = 1 := by rw [hwalsh]; simp [x₀_eq_zero]
  have hwalsh_nz {x : Z2Cube} (hx : x ≠ 0) : walshCharFun μ x = e := by rw [hwalsh]; simp [hx]
  have hne : x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧ x₄ ≠ 0 ∧ x₅ ≠ 0 ∧ x₆ ≠ 0 ∧ x₇ ≠ 0 := by
    simp only [x₁_def, x₂_def, x₃_def, x₄_def, x₅_def, x₆_def, x₇_def]; decide
  have hev := walshCharFun_z2Cube_eval μ
  rw [hwalsh0, hwalsh_nz hne.1, hwalsh_nz hne.2.1, hwalsh_nz hne.2.2.1, hwalsh_nz hne.2.2.2.1,
    hwalsh_nz hne.2.2.2.2.1, hwalsh_nz hne.2.2.2.2.2.1, hwalsh_nz hne.2.2.2.2.2.2] at hev
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := hev
  have hm0 : mass μ 0 = (1 + 7 * e) / 8 := by linarith
  have hm_nz (i : Fin 8) (hi : i ≠ 0) : mass μ i = (1 - e) / 8 := by
    fin_cases i <;> [exact absurd rfl hi; (change mass μ 1 = _; linarith);
      (change mass μ 2 = _; linarith); (change mass μ 3 = _; linarith);
      (change mass μ 4 = _; linarith); (change mass μ 5 = _; linarith);
      (change mass μ 6 = _; linarith); (change mass μ 7 = _; linarith)]
  have hpt_nz (x : Z2Cube) (hx : x ≠ x₀) : μ.real {x} = (1 - e) / 8 := by
    have hidx : cubeIndex x ≠ 0 := fun h ↦ hx (by rw [← cubeElem_cubeIndex x, h, cubeElem_def])
    rw [← cubeElem_cubeIndex x, ← mass_def, hm_nz _ hidx]
  have he1 : e < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he3 : 1 / 3 < e := by
    have hlog : (1 / 3 : ℝ) = Real.exp (-Real.log 3) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [hlog]; exact Real.exp_lt_exp.mpr (by linarith)
  have hmax : maxMass μ = mass μ 0 := maxMass_eq_zero_of_le μ fun i ↦ by
    by_cases hi : i = 0 <;> [rw [hi]; (rw [hm0, hm_nz i hi]; linarith)]
  have hgt : maxMass μ > 1 / 4 := by rw [hmax, hm0]; linarith
  have hII1 : CondII1 μ := by
    rw [condII1_iff]
    intro K hK
    classical
    have hx₀K : x₀ ∈ subgroupCarrier K :=
      (mem_subgroupCarrier_iff K x₀).mpr (x₀_eq_zero ▸ K.zero_mem)
    have hcard : ((subgroupCarrier K).erase x₀).card = 3 := by
      rw [Finset.card_erase_of_mem hx₀K, (mem_A2_iff_card K).mp hK]
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((subgroupCarrier K).erase x₀).card)
    have hx0_val : μ.real {x₀} = (1 + 7 * e) / 8 := by
      rw [← (by rw [cubeElem_def] : cubeElem 0 = x₀), ← mass_def, hm0]
    have hμK : μ.real (subgroupCarrier K : Set Z2Cube) = (1 + e) / 2 := by
      rw [← sum_measureReal_singleton, ← Finset.add_sum_erase _ _ hx₀K,
        Finset.sum_congr rfl fun x hx ↦ hpt_nz x (Finset.mem_erase.mp hx).1,
        Finset.sum_const, hcard, nsmul_eq_mul, hx0_val]; ring
    have hz_val := hpt_nz z (Finset.mem_erase.mp hz).1
    exact ⟨Or.inl (inU_of_mem hx₀K (by linarith)),
      Or.inl (inV_of_mem (Finset.mem_erase.mp hz).2 (by linarith))⟩
  have hS : SatisfiesMainConditions μ := by
    rw [satisfiesMainConditions_iff]
    exact ⟨H₁, H₁_mem_A1, K₁, K₁_mem_A2, disjoint_H1_K1, Or.inr ⟨hgt, Or.inl hII1⟩⟩
  exact (theorem4 μ hmax).mpr hS

private def embed2To3 : Z2Pow 2 →+ Z2Cube where
  toFun x := ![x 0, 0, x 1]
  map_zero' := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl

private lemma embed2To3_injective : Function.Injective embed2To3 := fun _ _ h ↦ by
  ext i; fin_cases i <;> [exact congrFun h 0; exact congrFun h 2]

private lemma embed2To3_real_singleton (ρ : Measure (Z2Pow 2)) (z : Z2Cube) :
    (ρ.map embed2To3).real {z} = if z 1 = 0 then ρ.real {![z 0, z 2]} else 0 := by
  rw [Measure.real_def, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  by_cases hz : z 1 = 0
  · have hpre : (⇑embed2To3 : Z2Pow 2 → Z2Cube) ⁻¹' {z} = {![z 0, z 2]} := by
      ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, embed2To3]
      exact ⟨fun h ↦ by ext i; fin_cases i <;> [exact congrFun h 0; exact congrFun h 2],
        fun h ↦ by subst h; ext i; fin_cases i <;> simp [hz]⟩
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hz hc, hpre, Measure.real_def]
  · have hpre : (⇑embed2To3 : Z2Pow 2 → Z2Cube) ⁻¹' {z} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ hz (congrFun h 1).symm
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hz, hpre, measure_empty, ENNReal.toReal_zero]

private lemma embed2To3_real_singleton_self (ρ : Measure (Z2Pow 2)) (x : Z2Pow 2) :
    (ρ.map embed2To3).real {embed2To3 x} = ρ.real {x} := by
  have h1 : (embed2To3 x) 1 = 0 := rfl
  rw [embed2To3_real_singleton, ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
  congr 2; ext i; fin_cases i <;> rfl

private lemma walshCharFun_map_embed2To3 (ρ : Measure (Z2Pow 2)) (z : Z2Cube) :
    walshCharFun (ρ.map embed2To3) z = walshCharFun ρ ![z 0, z 2] := by
  classical
  rw [walshCharFun_def, walshCharFun_def]
  have himg : ∑ x : Z2Pow 2, ρ.real {x} * z2Sign x ![z 0, z 2] =
      ∑ w ∈ Finset.univ.image embed2To3, (ρ.map embed2To3).real {w} * z2Sign w z := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ embed2To3_injective h)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [embed2To3_real_singleton_self, z2Sign_def, z2Sign_def,
      show ∑ i : Fin 3, embed2To3 x i * z i = ∑ j : Fin 2, x j * (![z 0, z 2] : Z2Pow 2) j by
        simp [Fin.sum_univ_three, Fin.sum_univ_two, embed2To3]]
  rw [himg]
  refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_).symm
  have hw1 : w 1 ≠ 0 := fun h1 ↦ hw (Finset.mem_image.mpr
    ⟨![w 0, w 2], Finset.mem_univ _, by ext i; fin_cases i <;> simp [embed2To3, h1]⟩)
  rw [embed2To3_real_singleton, ite_eq_right_iff.mpr fun h ↦ absurd h hw1, zero_mul]

private lemma hasTrivialEquivalenceClass_of_map_embed2To3 (μ : Measure (Z2Pow 2))
    [IsProbabilityMeasure μ] (hTEC3 : HasTrivialEquivalenceClass (μ.map embed2To3)) :
    HasTrivialEquivalenceClass μ := by
  have : IsProbabilityMeasure (μ.map embed2To3) := isProbabilityMeasure_map_z2Pow μ embed2To3
  rw [hasTrivialEquivalenceClass_z2Pow_iff]
  refine ⟨inferInstance, fun ν hν heq ↦ ?_⟩
  have : IsProbabilityMeasure (ν.map embed2To3) := isProbabilityMeasure_map_z2Pow ν embed2To3
  obtain ⟨g, hg⟩ := ((hasTrivialEquivalenceClass_z2Pow_iff (μ.map embed2To3)).mp hTEC3).2
    (ν.map embed2To3) inferInstance fun z ↦ by
      rw [walshCharFun_map_embed2To3, walshCharFun_map_embed2To3]; exact heq ![z 0, z 2]
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Z2Pow 2, 0 < μ.real {u₀} := by
    by_contra hno; push Not at hno
    have htot : ∑ u : Z2Pow 2, μ.real {u} = 1 := by simp [sum_measureReal_singleton]
    linarith [Finset.sum_nonpos (s := Finset.univ) fun u _ ↦ hno u]
  have hpos_ν : 0 < (ν.map embed2To3).real {embed2To3 u₀ + g} := by
    rwa [hg, shiftMeasure_z2Pow_real_singleton, add_assoc, z2Pow_add_self, add_zero,
      embed2To3_real_singleton_self]
  have hg1 : g 1 = 0 := by
    by_contra hne
    have h0 : (embed2To3 u₀ + g) 1 ≠ 0 := by simpa [embed2To3] using hne
    rw [embed2To3_real_singleton, ite_eq_right_iff.mpr fun h ↦ absurd h h0] at hpos_ν
    exact lt_irrefl 0 hpos_ν
  let u₁ : Z2Pow 2 := ![(embed2To3 u₀ + g) 0, (embed2To3 u₀ + g) 2]
  have hgh : g = embed2To3 (u₀ + u₁) := by
    rw [map_add, show embed2To3 u₁ = embed2To3 u₀ + g by
      ext i; fin_cases i <;> simp [u₁, embed2To3, hg1], z2Pow_add_cancel_left]
  refine ⟨u₀ + u₁, Measure.ext_of_singleton fun u ↦ ?_⟩
  have hsing := congrArg (fun ρ : Measure Z2Cube ↦ ρ.real {embed2To3 u}) hg
  rw [hgh, shiftMeasure_z2Pow_real_singleton, ← map_add, embed2To3_real_singleton_self,
    embed2To3_real_singleton_self, ← shiftMeasure_z2Pow_real_singleton,
    Measure.real_def, Measure.real_def] at hsing
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hsing

private lemma map_equiv_z2Pow2_preserves (μ : Measure (Z2Pow 2)) [IsProbabilityMeasure μ]
    (f : Z2Pow 2 ≃ Z2Pow 2) :
    IsProbabilityMeasure (μ.map f) ∧ (support2 (μ.map f)).card = (support2 μ).card ∧
    maxMass2 (μ.map f) = maxMass2 μ ∧
    ((∃ E : Finset (Z2Pow 2), E.card = 2 ∧
        μ.real (E : Set (Z2Pow 2)) =
          μ.real ((Finset.univ \ E : Finset (Z2Pow 2)) : Set (Z2Pow 2))) →
      ∃ E : Finset (Z2Pow 2), E.card = 2 ∧
        (μ.map f).real (E : Set (Z2Pow 2)) =
          (μ.map f).real ((Finset.univ \ E : Finset (Z2Pow 2)) : Set (Z2Pow 2))) := by
  have hprob := isProbabilityMeasure_map_z2Pow μ f
  have hpt (x : Z2Pow 2) : (μ.map f).real {f x} = μ.real {x} := by
    rw [Measure.real_def, Measure.map_apply (measurable_of_countable _)
      (measurableSet_singleton _), show (⇑f ⁻¹' {f x}) = {x} by ext; simp, Measure.real_def]
  have hcard : (support2 (μ.map f)).card = (support2 μ).card :=
    Finset.card_bij (fun y _ ↦ f.symm y)
      (fun y hy ↦ by rw [mem_support2_iff] at hy ⊢; rwa [← hpt (f.symm y), f.apply_symm_apply])
      (fun _ _ _ _ h ↦ f.symm.injective h)
      (fun x hx ↦ ⟨f x, by rw [mem_support2_iff] at hx ⊢; rwa [hpt], f.symm_apply_apply x⟩)
  have hmax : maxMass2 (μ.map f) = maxMass2 μ := by
    rw [maxMass2_def, maxMass2_def]
    refine le_antisymm (Finset.sup'_le _ _ fun y _ ↦ ?_) (Finset.sup'_le _ _ fun x _ ↦ ?_)
    · rw [← f.apply_symm_apply y, hpt]
      exact Finset.le_sup' (fun x : Z2Pow 2 ↦ μ.real {x}) (Finset.mem_univ _)
    · rw [← hpt x]
      exact Finset.le_sup' (fun y : Z2Pow 2 ↦ (μ.map f).real {y}) (Finset.mem_univ _)
  refine ⟨hprob, hcard, hmax, ?_⟩
  rintro ⟨E, hEcard, hEeq⟩
  have himg (S : Finset (Z2Pow 2)) :
      (μ.map f).real ((S.map f.toEmbedding : Finset (Z2Pow 2)) : Set (Z2Pow 2)) =
        μ.real (S : Set (Z2Pow 2)) := by
    rw [← sum_measureReal_singleton, ← sum_measureReal_singleton, Finset.sum_map]
    exact Finset.sum_congr rfl fun x _ ↦ hpt x
  have hsdiff : Finset.univ \ E.map f.toEmbedding = (Finset.univ \ E).map f.toEmbedding := by
    ext y; simp [Finset.mem_sdiff]
  exact ⟨E.map f.toEmbedding, by rw [Finset.card_map, hEcard],
    by rw [himg E, hsdiff, himg (Finset.univ \ E), hEeq]⟩

private lemma z2Pow2_cases (x : Z2Pow 2) : x = 0 ∨ x = ![1, 0] ∨ x = ![0, 1] ∨ x = ![1, 1] := by
  have h2 (b : ZMod 2) : b = 0 ∨ b = 1 := by fin_cases b <;> [left; right] <;> rfl
  rcases h2 (x 0) with h0 | h0 <;> rcases h2 (x 1) with h1 | h1
  · left; funext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; funext i; fin_cases i <;> simp [h0, h1]
  · right; left; funext i; fin_cases i <;> simp [h0, h1]
  · right; right; right; funext i; fin_cases i <;> simp [h0, h1]

private noncomputable def mkZ2Pow2AddEquiv (p q : Z2Pow 2) (hp : p ≠ 0) (hq : q ≠ 0)
    (hpq : p ≠ q) : Z2Pow 2 ≃+ Z2Pow 2 := by
  let f : Z2Pow 2 →+ Z2Pow 2 :=
    { toFun := fun x i ↦ x 0 * p i + x 1 * q i
      map_zero' := by ext i; simp
      map_add' := fun a b ↦ by ext i; simp only [Pi.add_apply]; ring }
  have hf1 : f ![1, 0] = p := by ext i; fin_cases i <;> simp [f]
  have hf2 : f ![0, 1] = q := by ext i; fin_cases i <;> simp [f]
  have hf3 : f ![1, 1] = p + q := by ext i; fin_cases i <;> simp [f]
  have hker (z : Z2Pow 2) (hz : f z = 0) : z = 0 := by
    rcases z2Pow2_cases z with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd (hf1 ▸ hz) hp
    · exact absurd (hf2 ▸ hz) hq
    · rw [hf3] at hz
      exact absurd (by simpa [z2Pow_add_self] using congrArg (· + q) hz : p = q) hpq
  have hinj : Function.Injective f := fun a b hab ↦ by
    have h0 := hker (a + b) (by rw [f.map_add, hab, z2Pow_add_self])
    simpa [z2Pow_add_self] using congrArg (· + b) h0
  exact AddEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)

private lemma mkZ2Pow2AddEquiv_apply (p q : Z2Pow 2) (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≠ q) :
    mkZ2Pow2AddEquiv p q hp hq hpq ![1, 0] = p ∧
    mkZ2Pow2AddEquiv p q hp hq hpq ![0, 1] = q ∧
    mkZ2Pow2AddEquiv p q hp hq hpq ![1, 1] = p + q := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [mkZ2Pow2AddEquiv]

private lemma sort_three_z2Pow2 (m : Z2Pow 2 → ℝ) :
    ∃ (p q : Z2Pow 2), p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q ∧ m q ≤ m p ∧ m (p + q) ≤ m q := by
  have step (a b : Z2Pow 2) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hba : m b ≤ m a) :
      ∃ (p q : Z2Pow 2), p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q ∧ m q ≤ m p ∧ m (p + q) ≤ m q := by
    have hc : a + b ≠ 0 := fun h0 ↦ hab (by simpa using congrArg (fun w ↦ w + b) h0)
    have hac : a ≠ a + b := fun h0 ↦ hb (by simpa using congrArg (fun w ↦ a + w) h0.symm)
    rcases le_total (m (a + b)) (m b) with hcb | hbc
    · exact ⟨a, b, ha, hb, hab, hba, hcb⟩
    · rcases le_total (m (a + b)) (m a) with hca' | hac'
      · exact ⟨a, a + b, ha, hc, hac, hca', by rwa [z2Pow_add_cancel_left]⟩
      · exact ⟨a + b, a, hc, ha, hac.symm, hac',
          by rwa [add_comm (a + b) a, z2Pow_add_cancel_left]⟩
  rcases le_total (m ![0, 1]) (m ![1, 0]) with hvu | huv'
  · exact step ![1, 0] ![0, 1] (by decide) (by decide) (by decide) hvu
  · exact step ![0, 1] ![1, 0] (by decide) (by decide) (by decide) huv'

private lemma z2Pow2_sum_four (μ : Measure (Z2Pow 2)) [IsProbabilityMeasure μ] :
    μ.real {0} + μ.real {![1, 0]} + μ.real {![0, 1]} + μ.real {![1, 1]} = 1 := by
  have htot : μ.real ((Finset.univ : Finset (Z2Pow 2)) : Set (Z2Pow 2)) = 1 := by simp
  rw [show (Finset.univ : Finset (Z2Pow 2)) = {0, ![1, 0], ![0, 1], ![1, 1]} by decide,
    ← sum_measureReal_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at htot
  linarith

private lemma embed2To3_masses (μ : Measure (Z2Pow 2)) :
    let M := μ.map embed2To3
    M.real {x₀} = μ.real {0} ∧ M.real {x₁} = μ.real {![1, 0]} ∧ M.real {x₂} = 0 ∧
    M.real {x₃} = μ.real {![0, 1]} ∧ M.real {x₄} = 0 ∧ M.real {x₅} = μ.real {![1, 1]} ∧
    M.real {x₆} = 0 ∧ M.real {x₇} = 0 := by
  refine ⟨(by rw [x₀_def]; decide : embed2To3 0 = x₀) ▸ embed2To3_real_singleton_self μ 0,
    (by rw [x₁_def]; decide : embed2To3 ![1, 0] = x₁) ▸ embed2To3_real_singleton_self μ _, ?_,
    (by rw [x₃_def]; decide : embed2To3 ![0, 1] = x₃) ▸ embed2To3_real_singleton_self μ _, ?_,
    (by rw [x₅_def]; decide : embed2To3 ![1, 1] = x₅) ▸ embed2To3_real_singleton_self μ _,
    ?_, ?_⟩ <;>
    (rw [embed2To3_real_singleton, ite_eq_right_iff]; intro h; exfalso; revert h;
      simp only [x₂_def, x₄_def, x₆_def, x₇_def]; decide)

private lemma inU_of_four (M : Measure Z2Cube) [IsFiniteMeasure M] {K : AddSubgroup Z2Cube}
    {a b c : Z2Cube} (hK : subgroupCarrier K = {x₀, a, b, c})
    (hlt : M.real {x₀} + M.real {a} + M.real {b} + M.real {c} < 2 * M.real {x₀})
    (h0a : x₀ ≠ a := by decide) (h0b : x₀ ≠ b := by decide) (h0c : x₀ ≠ c := by decide)
    (hab : a ≠ b := by decide) (hac : a ≠ c := by decide) (hbc : b ≠ c := by decide) :
    InU M (subgroupCarrier K) ∨ InU M (cosetCompl K) :=
  Or.inl (inU_of_mem (y := x₀) (by rw [hK]; simp)
    (by rw [real_subgroupCarrier_four M hK h0a h0b h0c hab hac hbc]; exact hlt))

private lemma theorem3_case1 (M : Measure Z2Cube) [IsProbabilityMeasure M]
    (hmax : maxMass M = mass M 0) (ha0 : 1 / 2 < M.real {x₀})
    (h3 : M.real {x₃} ≤ M.real {x₁}) (h5 : M.real {x₅} ≤ M.real {x₃})
    (h2 : M.real {x₂} = 0) (h4 : M.real {x₄} = 0) (h6 : M.real {x₆} = 0) :
    HasTrivialEquivalenceClass M := by
  have htot := real_sum_eight M
  have hgt : maxMass M > 1 / 4 := by rw [hmax, mass_def, cubeElem_def]; linarith
  have hII1 : CondII1 M := by
    rw [condII1_iff]
    intro K hK
    have hx₀K : x₀ ∈ subgroupCarrier K :=
      (mem_subgroupCarrier_iff K x₀).mpr (x₀_eq_zero ▸ K.zero_mem)
    have hK_le1 : M.real (subgroupCarrier K : Set Z2Cube) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hx₀_leK : M.real {x₀} ≤ M.real (subgroupCarrier K : Set Z2Cube) :=
      measureReal_mono (Set.singleton_subset_iff.mpr hx₀K)
    refine ⟨Or.inl (inU_of_mem hx₀K (by linarith)), Or.inl ?_⟩
    have hK2 := real_subgroupCarrier_four M subgroupCarrier_K₂
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases (mem_A2_iff K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact inV_of_mem (y := x₂) (by rw [subgroupCarrier_K₁]; decide) (by linarith)
    · exact inV_of_mem (y := x₅) (by rw [subgroupCarrier_K₂]; decide) (by linarith)
    · exact inV_of_mem (y := x₂) (by rw [subgroupCarrier_K₃]; decide) (by linarith)
    · exact inV_of_mem (y := x₆) (by rw [subgroupCarrier_K₄]; decide) (by linarith)
    · exact inV_of_mem (y := x₄) (by rw [subgroupCarrier_K₅]; decide) (by linarith)
    · exact inV_of_mem (y := x₂) (by rw [subgroupCarrier_K₆]; decide) (by linarith)
    · exact inV_of_mem (y := x₄) (by rw [subgroupCarrier_K₇]; decide) (by linarith)
  have hS : SatisfiesMainConditions M := by
    rw [satisfiesMainConditions_iff]
    exact ⟨H₁, H₁_mem_A1, K₁, K₁_mem_A2, disjoint_H1_K1, Or.inr ⟨hgt, Or.inl hII1⟩⟩
  exact (theorem4 M hmax).mpr hS

private lemma theorem3_case2_or_4ii (M : Measure Z2Cube) [IsProbabilityMeasure M]
    (hmax : maxMass M = mass M 0) (hgt0 : 1 / 4 < M.real {x₀})
    (h01 : M.real {x₀} = M.real {x₁}) (h35 : M.real {x₃} = M.real {x₅})
    (h30 : M.real {x₃} < M.real {x₀})
    (h2 : M.real {x₂} = 0) (h4 : M.real {x₄} = 0) (h6 : M.real {x₆} = 0) (h7 : M.real {x₇} = 0) :
    HasTrivialEquivalenceClass M := by
  have hgt : maxMass M > 1 / 4 := by rw [hmax, mass_def, cubeElem_def]; exact hgt0
  have hW : InW M H₁ K₁ := by
    rw [inW_pair_four_iff M mem_H₁_iff (by decide) (by rw [mem_K₁_iff]; decide)
      subgroupCarrier_K₁, show x₁ + x₂ = x₄ by decide, show x₁ + x₃ = x₅ by decide,
      show x₁ + x₆ = x₇ by decide]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hn_le {K' : AddSubgroup Z2Cube} (h0' : x₀ ∈ K') (h1' : x₁ ∈ K') : H₁ ≤ K' := fun z hz ↦ by
    rcases (mem_H₁_iff z).mp hz with rfl | rfl <;> assumption
  have hII2 : CondII2 M H₁ := by
    rw [condII2_iff]
    refine ⟨⟨K₁, K₁_mem_A2, fun h ↦ absurd (h ((mem_H₁_iff x₁).mpr (Or.inr rfl)))
      (by rw [mem_K₁_iff]; decide), hW⟩, fun K hK hnle ↦ ?_⟩
    rcases (mem_A2_iff K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact inU_of_four M subgroupCarrier_K₁ (by linarith)
    · exact absurd (hn_le (by simp) (by simp)) hnle
    · exact absurd (hn_le (by simp) (by simp)) hnle
    · exact absurd (hn_le (by simp) (by simp)) hnle
    · exact inU_of_four M subgroupCarrier_K₅ (by linarith)
    · exact inU_of_four M subgroupCarrier_K₆ (by linarith)
    · exact inU_of_four M subgroupCarrier_K₇ (by linarith)
  have hS : SatisfiesMainConditions M := by
    rw [satisfiesMainConditions_iff]
    exact ⟨H₁, H₁_mem_A1, K₁, K₁_mem_A2, disjoint_H1_K1, Or.inr ⟨hgt, Or.inr (Or.inl hII2)⟩⟩
  exact (theorem4 M hmax).mpr hS

private lemma theorem3_case3_or_4iii (M : Measure Z2Cube) [IsProbabilityMeasure M]
    (hmax : maxMass M = mass M 0) (hgt0 : 1 / 4 < M.real {x₀})
    (h10 : M.real {x₁} < M.real {x₀}) (h31 : M.real {x₃} ≤ M.real {x₁})
    (hbal : M.real {x₀} + M.real {x₅} = M.real {x₁} + M.real {x₃})
    (h2 : M.real {x₂} = 0) (h4 : M.real {x₄} = 0) (h6 : M.real {x₆} = 0) (h7 : M.real {x₇} = 0) :
    HasTrivialEquivalenceClass M := by
  have hgt : maxMass M > 1 / 4 := by rw [hmax, mass_def, cubeElem_def]; exact hgt0
  have hd2 : Disjoint H₂ K₂ := disjoint_of_mem_iff_not_mem mem_H₂_iff (by rw [mem_K₂_iff]; decide)
  have hII3 : CondII3 M H₂ K₂ := by
    rw [condII3_iff]
    refine ⟨⟨{x₀, x₅}, fun x hx ↦ by rw [mem_K₂_iff]; revert x hx; decide,
      Finset.card_pair (by decide), fun g hg ↦ ?_⟩, fun K hK hne ↦ ?_⟩
    · rw [show subgroupCarrier K₂ \ {x₀, x₅} = {x₁, x₃} by rw [subgroupCarrier_K₂]; decide]
      rcases (mem_H₂_iff g).mp hg with rfl | rfl
      · rw [show ({x₀, x₅} : Finset Z2Cube).image (fun x ↦ x₀ + x) = {x₀, x₅} by decide,
          show ({x₁, x₃} : Finset Z2Cube).image (fun x ↦ x₀ + x) = {x₁, x₃} by decide,
          ← sum_measureReal_singleton, ← sum_measureReal_singleton,
          sum_finset_two _ (by decide), sum_finset_two _ (by decide), hbal]
      · rw [show ({x₀, x₅} : Finset Z2Cube).image (fun x ↦ x₂ + x) = {x₂, x₇} by decide,
          show ({x₁, x₃} : Finset Z2Cube).image (fun x ↦ x₂ + x) = {x₄, x₆} by decide,
          ← sum_measureReal_singleton, ← sum_measureReal_singleton,
          sum_finset_two _ (by decide), sum_finset_two _ (by decide), h2, h4, h6, h7]
    · rcases (mem_A2_iff K).mp hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact inU_of_four M subgroupCarrier_K₁ (by linarith)
      · exact absurd rfl hne
      · exact inU_of_four M subgroupCarrier_K₃ (by linarith)
      · exact inU_of_four M subgroupCarrier_K₄ (by linarith)
      · exact inU_of_four M subgroupCarrier_K₅ (by linarith)
      · exact inU_of_four M subgroupCarrier_K₆ (by linarith)
      · exact inU_of_four M subgroupCarrier_K₇ (by linarith)
  have hS : SatisfiesMainConditions M := by
    rw [satisfiesMainConditions_iff]
    exact ⟨H₂, H₂_mem_A1, K₂, K₂_mem_A2, hd2, Or.inr ⟨hgt, Or.inr (Or.inr (Or.inl hII3))⟩⟩
  exact (theorem4 M hmax).mpr hS

private lemma theorem3_case4i (M : Measure Z2Cube) [IsProbabilityMeasure M]
    (hmax : maxMass M = mass M 0)
    (h0 : M.real {x₀} = 1 / 4) (h1 : M.real {x₁} = 1 / 4) (h3 : M.real {x₃} = 1 / 4)
    (h5 : M.real {x₅} = 1 / 4) (h2 : M.real {x₂} = 0) (h4 : M.real {x₄} = 0)
    (h6 : M.real {x₆} = 0) (h7 : M.real {x₇} = 0) :
    HasTrivialEquivalenceClass M := by
  have hle : maxMass M ≤ 1 / 4 := by rw [hmax, mass_def, cubeElem_def, h0]
  have hd : Disjoint H₂ K₅ := disjoint_of_mem_iff_not_mem mem_H₂_iff (by rw [mem_K₅_iff]; decide)
  have hH2 : (H₂ : Set Z2Cube) = ({x₀, x₂} : Finset Z2Cube) := by ext z; simp [mem_H₂_iff]
  have hI1 : CondI1 M H₂ K₅ := by
    rw [condI1_iff]
    intro y hy
    rw [mem_K₅_iff] at hy; rw [hH2, ← Finset.coe_image]
    rcases hy with rfl | rfl | rfl | rfl
    · rw [show ({x₀, x₂} : Finset Z2Cube).image (fun x ↦ x₀ + x) = {x₀, x₂} by decide,
        ← sum_measureReal_singleton, sum_finset_two _ (by decide), h0, h2]; norm_num
    · rw [show ({x₀, x₂} : Finset Z2Cube).image (fun x ↦ x₃ + x) = {x₃, x₆} by decide,
        ← sum_measureReal_singleton, sum_finset_two _ (by decide), h3, h6]; norm_num
    · rw [show ({x₀, x₂} : Finset Z2Cube).image (fun x ↦ x₄ + x) = {x₄, x₁} by decide,
        ← sum_measureReal_singleton, sum_finset_two _ (by decide), h4, h1]; norm_num
    · rw [show ({x₀, x₂} : Finset Z2Cube).image (fun x ↦ x₇ + x) = {x₇, x₅} by decide,
        ← sum_measureReal_singleton, sum_finset_two _ (by decide), h7, h5]; norm_num
  have hProj : CondProjX1Haar M H₂ K₅ := by
    rw [condProjX1Haar_iff_half M H₂_mem_A1 K₅_mem_A2 hd, real_subgroupCarrier_four M
      subgroupCarrier_K₅ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h0, h3, h4, h7]; norm_num
  have hS : SatisfiesMainConditions M := by
    rw [satisfiesMainConditions_iff]
    exact ⟨H₂, H₂_mem_A1, K₅, K₅_mem_A2, hd, Or.inl ⟨hle, hI1, Or.inl hProj⟩⟩
  exact (theorem4 M hmax).mpr hS

private lemma balanced_pair_ordered_eq {μ' : Measure (Z2Pow 2)} [IsProbabilityMeasure μ']
    (h10 : μ'.real {![1, 0]} ≤ μ'.real {0}) (h31 : μ'.real {![0, 1]} ≤ μ'.real {![1, 0]})
    (h53 : μ'.real {![1, 1]} ≤ μ'.real {![0, 1]})
    (hE : ∃ E : Finset (Z2Pow 2), E.card = 2 ∧
      μ'.real (E : Set (Z2Pow 2)) =
        μ'.real ((Finset.univ \ E : Finset (Z2Pow 2)) : Set (Z2Pow 2))) :
    μ'.real {0} + μ'.real {![1, 1]} = 1 / 2 ∧
      μ'.real {![1, 0]} + μ'.real {![0, 1]} = 1 / 2 := by
  classical
  obtain ⟨E, hEcard, hEeq⟩ := hE
  have htot := Finset.sum_sdiff (Finset.subset_univ E) (f := fun x : Z2Pow 2 ↦ μ'.real {x})
  rw [sum_measureReal_singleton, sum_measureReal_singleton, sum_measureReal_singleton,
    Finset.coe_univ, probReal_univ] at htot
  have hEhalf : μ'.real (E : Set (Z2Pow 2)) = 1 / 2 := by linarith
  suffices h0 : ∀ F : Finset (Z2Pow 2), (0 : Z2Pow 2) ∈ F → F.card = 2 →
      μ'.real (F : Set (Z2Pow 2)) = 1 / 2 →
      μ'.real {0} + μ'.real {![1, 1]} = 1 / 2 ∧
        μ'.real {![1, 0]} + μ'.real {![0, 1]} = 1 / 2 by
    by_cases h0E : (0 : Z2Pow 2) ∈ E
    · exact h0 E h0E hEcard hEhalf
    · exact h0 (Finset.univ \ E) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0E⟩)
        (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          show Fintype.card (Z2Pow 2) = 4 by decide, hEcard]) (hEeq ▸ hEhalf)
  intro F h0F hFcard hFhalf
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem h0F, hFcard])
  have hz0 : z ≠ 0 := (Finset.mem_erase.mp (hz ▸ Finset.mem_singleton_self z)).1
  have hpair : F = {0, z} := by rw [← Finset.insert_erase h0F, hz, Finset.insert_eq]
  rw [hpair, ← sum_measureReal_singleton, Finset.sum_pair hz0.symm] at hFhalf
  have hsum4 := z2Pow2_sum_four μ'
  rcases z2Pow2_cases z with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hz0 | exact ⟨by linarith, by linarith⟩

/-- **Theorem 3 (Sufficiency from Theorem 4)** (`main.tex:810-881`): every probability measure
$\mu \in M^1(\mathbb{Z}_2^2)$ satisfying the condition of Theorem 3 embeds via
$\mathbb{Z}_2^2 \hookrightarrow \mathbb{Z}_2^3$ into one of the six Section 4 cases of Theorem 4
and hence belongs to $TEC(\mathbb{Z}_2^2)$. -/
theorem theorem3_sufficiency_from_theorem4 (μ : Measure (Z2Pow 2)) [IsProbabilityMeasure μ]
    (hcond : (support2 μ).card ≤ 2 ∨
      ((support2 μ).card = 3 ∧ 1 / 2 ≤ maxMass2 μ) ∨
      ((support2 μ).card = 4 ∧
        (1 / 2 < maxMass2 μ ∨
          (maxMass2 μ < 1 / 2 ∧
            ∃ E : Finset (Z2Pow 2), E.card = 2 ∧
              μ.real (E : Set (Z2Pow 2)) =
                μ.real ((Finset.univ \ E : Finset (Z2Pow 2)) : Set (Z2Pow 2)))))) :
    HasTrivialEquivalenceClass μ := by
  obtain ⟨x₀', _, hx₀'⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x : Z2Pow 2 ↦ μ.real {x})
  let μ₁ := μ.map (Equiv.subRight x₀')
  obtain ⟨hprob₁, hcard₁, hmax₁, hbal₁⟩ := map_equiv_z2Pow2_preserves μ (Equiv.subRight x₀')
  have hμ₁_eq : μ₁ = shiftMeasure μ x₀' := (shiftMeasure_def μ x₀').symm
  have hμ₁0 : μ₁.real {0} = maxMass2 μ₁ := by
    rw [hmax₁, maxMass2_def, hx₀', hμ₁_eq, shiftMeasure_z2Pow_real_singleton, zero_add]
  obtain ⟨p, q, hp0, hq0, hpq, hpq_le, hpq_sum_le⟩ :=
    sort_three_z2Pow2 (fun x : Z2Pow 2 ↦ μ₁.real {x})
  let e := mkZ2Pow2AddEquiv p q hp0 hq0 hpq
  obtain ⟨he1, he2, he3⟩ := mkZ2Pow2AddEquiv_apply p q hp0 hq0 hpq
  let μ' := μ₁.map e.symm.toEquiv
  obtain ⟨hprob', hcard', hmax', hbal'⟩ := map_equiv_z2Pow2_preserves μ₁ e.symm.toEquiv
  have hpt' (z : Z2Pow 2) : μ'.real {z} = μ₁.real {e z} := by
    rw [Measure.real_def, Measure.map_apply (measurable_of_countable _)
      (measurableSet_singleton _), show (⇑e.symm.toEquiv ⁻¹' {z}) = {e z} by
        ext w; simp [e.symm_apply_eq], Measure.real_def]
  have ha0_max : μ'.real {0} = maxMass2 μ' := by rw [hmax', ← hμ₁0, hpt', map_zero]
  have ha10 : μ'.real {![1, 0]} ≤ μ'.real {0} := by
    rw [ha0_max, maxMass2_def]
    exact Finset.le_sup' (fun x : Z2Pow 2 ↦ μ'.real {x}) (Finset.mem_univ _)
  have ha31 : μ'.real {![0, 1]} ≤ μ'.real {![1, 0]} := by rw [hpt', hpt', he1, he2]; exact hpq_le
  have ha53 : μ'.real {![1, 1]} ≤ μ'.real {![0, 1]} := by
    rw [hpt', hpt', he2, he3]; exact hpq_sum_le
  have hsum4 := z2Pow2_sum_four μ'
  have hcond' : (support2 μ').card ≤ 2 ∨
      ((support2 μ').card = 3 ∧ 1 / 2 ≤ μ'.real {0}) ∨
      ((support2 μ').card = 4 ∧ (1 / 2 < μ'.real {0} ∨ (μ'.real {0} < 1 / 2 ∧
        ∃ E : Finset (Z2Pow 2), E.card = 2 ∧
          μ'.real (E : Set (Z2Pow 2)) =
            μ'.real ((Finset.univ \ E : Finset (Z2Pow 2)) : Set (Z2Pow 2))))) := by
    rw [hcard', hcard₁, ha0_max, hmax', hmax₁]
    exact hcond.imp_right (Or.imp_right fun ⟨hc4, h⟩ ↦
      ⟨hc4, h.imp_right fun ⟨hm, hE⟩ ↦ ⟨hm, hbal' (hbal₁ hE)⟩⟩)
  let M := μ'.map embed2To3
  have : IsProbabilityMeasure M := isProbabilityMeasure_map_z2Pow μ' embed2To3
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7⟩ := embed2To3_masses μ'
  have hmaxM : maxMass M = mass M 0 := maxMass_eq_zero_of_le M fun i ↦ by
    rw [mass_def, mass_def, cubeElem_def 0]; fin_cases i <;> simp only [cubeElem_def] <;> linarith
  have hTEC_M : HasTrivialEquivalenceClass M := by
    by_cases hgt_half : 1 / 2 < μ'.real {0}
    · exact theorem3_case1 M hmaxM (by linarith) (by linarith) (by linarith) m2 m4 m6
    · rcases hcond' with hc2 | ⟨hc3, hm⟩ | ⟨hc4, hgt | ⟨_, hE⟩⟩
      · have ha30 : μ'.real {![0, 1]} = 0 := by_contra fun hne ↦ by
          have hsub : ({0, ![1, 0], ![0, 1]} : Finset (Z2Pow 2)) ⊆ support2 μ' := fun x hx ↦ by
            rw [mem_support2_iff]; rcases by simpa using hx with rfl | rfl | rfl <;>
              linarith [lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)]
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)] at hle
          omega
        exact theorem3_case2_or_4ii M hmaxM (by linarith) (by linarith) (by linarith)
          (by linarith) m2 m4 m6 m7
      · have ha50 : μ'.real {![1, 1]} = 0 := by_contra fun hne ↦ by
          have hsub : Finset.univ ⊆ support2 μ' := fun x _ ↦ by
            rw [mem_support2_iff]; rcases z2Pow2_cases x with rfl | rfl | rfl | rfl <;>
              linarith [lt_of_le_of_ne (measureReal_nonneg (μ := μ') (s := {![1, 1]}))
                (Ne.symm hne)]
          have hle := Finset.card_le_card hsub
          rw [Finset.card_univ, show Fintype.card (Z2Pow 2) = 4 by decide] at hle; omega
        have ha3_pos : 0 < μ'.real {![0, 1]} := by_contra fun hle0 ↦ by
          have ha3_eq : μ'.real {![0, 1]} = 0 :=
            by linarith [measureReal_nonneg (μ := μ') (s := {![0, 1]})]
          have hsub : support2 μ' ⊆ ({0, ![1, 0]} : Finset (Z2Pow 2)) := fun x hx ↦ by
            rw [mem_support2_iff] at hx
            rcases z2Pow2_cases x with rfl | rfl | rfl | rfl <;>
              first | (simp; done) | exact absurd ha3_eq hx | exact absurd ha50 hx
          have hle := Finset.card_le_card hsub; rw [Finset.card_pair (by decide)] at hle; omega
        exact theorem3_case3_or_4iii M hmaxM (by linarith) (by linarith) (by linarith)
          (by linarith) m2 m4 m6 m7
      · exact absurd hgt hgt_half
      · obtain ⟨hbal05, hbal13⟩ := balanced_pair_ordered_eq ha10 ha31 ha53 hE
        by_cases heq01 : μ'.real {0} = μ'.real {![1, 0]}
        · by_cases heq03 : μ'.real {0} = μ'.real {![0, 1]}
          · exact theorem3_case4i M hmaxM (by linarith) (by linarith) (by linarith)
              (by linarith) m2 m4 m6 m7
          · have h30 : μ'.real {![0, 1]} < μ'.real {0} :=
              lt_of_le_of_ne (by linarith) (Ne.symm heq03)
            exact theorem3_case2_or_4ii M hmaxM (by linarith) (by linarith) (by linarith)
              (by linarith) m2 m4 m6 m7
        · have h10 : μ'.real {![1, 0]} < μ'.real {0} := lt_of_le_of_ne ha10 (Ne.symm heq01)
          exact theorem3_case3_or_4iii M hmaxM (by linarith) (by linarith) (by linarith)
            (by linarith) m2 m4 m6 m7
  exact (hasTrivialEquivalenceClass_shiftMeasure μ x₀').mp
    (hμ₁_eq ▸ (hasTrivialEquivalenceClass_map_addEquiv e.symm μ₁).mp
      (hasTrivialEquivalenceClass_of_map_embed2To3 μ' hTEC_M))

end Papers.arxiv_2212_05325
