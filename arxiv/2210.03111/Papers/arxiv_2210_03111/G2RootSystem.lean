module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maali Alkadhem, Misha Feigin,
   "Commutativity equations and their trigonometric solutions", arXiv:2210.03111,
   https://arxiv.org/abs/2210.03111, DOI: https://doi.org/10.1098/rspa.2024.0168. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03111.F4IdentityAndWDVV

/-!
# Positive Root System $G_2^+$, Commutativity, and Identity Vector Field (Theorem 8.5, Cases 3–4)

This module formalizes the positive root system $G_2^+ \subset \mathbb{C}^2$, its commutativity
equations (`satisfiesCommutativityOn_g2Pos`), the Weyl-reflection cosine Fourier proof of identity
`\eqref{new identity for e}` (`g2Pos_universal_identity_sum_case3`,
`g2Pos_universal_identity_sum_case4`), **Theorem 8.5 Cases (3) and (4)**
(`isIdentityFieldAt_universal_g2Pos_case3`, `isIdentityFieldAt_universal_g2Pos_case4`), and the
general real-inner-product perturbation lemma into `TrigAnalyticDomain` of Maali Alkadhem and
Misha Feigin, *Commutativity equations and their trigonometric solutions* (`arXiv:2210.03111v2`),
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2210_03111

open Filter Topology
open scoped BigOperators Matrix

noncomputable section

/-! ### Cases (3) and (4): Positive Root System $G_2^+$ (`main.tex:2657-2666`) -/

section G2RootSystem

/-- Integer pair encoding $\frac{1}{2}(a \sqrt{3}\, e_1 + b\, e_2) \in \mathbb{C}^2$ for $G_2$. -/
abbrev IntPair : Type := ℤ × ℤ

/-- Componentwise negation on `IntPair`. -/
def pairNeg (t : IntPair) : IntPair := (-t.1, -t.2)
/-- Componentwise subtraction on `IntPair`. -/
def pairSub (a b : IntPair) : IntPair := (a.1 - b.1, a.2 - b.2)
/-- Integer scalar multiplication on `IntPair`. -/
def pairZsmul (m : ℤ) (b : IntPair) : IntPair := (m * b.1, m * b.2)

/-- Scaled integer inner product $3 a_1 b_1 + a_2 b_2 = 4 (u, v)$ on `IntPair`. -/
def g2Dot (a b : IntPair) : ℤ := 3 * a.1 * b.1 + a.2 * b.2

/-- Positive short roots of $G_2^+$ (`main.tex:2661`): $e_2$, $\frac{1}{2}(\sqrt{3}e_1 \pm e_2)$. -/
def g2ShortPosList : List IntPair := [(0, 2), (1, 1), (1, -1)]

/-- Positive long roots of $G_2^+$ (`main.tex:2661`): $\sqrt{3}e_1$,
$\frac{1}{2}(\sqrt{3}e_1 \pm 3e_2)$. -/
def g2LongPosList : List IntPair := [(2, 0), (1, 3), (1, -3)]

/-- Integer pairs of all six positive roots of $G_2^+$. -/
def g2PosList : List IntPair := g2ShortPosList ++ g2LongPosList
/-- Integer pairs of all six short roots of $G_2$. -/
def g2ShortFullList : List IntPair := g2ShortPosList ++ g2ShortPosList.map pairNeg
/-- Integer pairs of all six long roots of $G_2$. -/
def g2LongFullList : List IntPair := g2LongPosList ++ g2LongPosList.map pairNeg
/-- Integer pairs of all twelve roots of $G_2$. -/
def g2FullList : List IntPair := g2PosList ++ g2PosList.map pairNeg

/-- Vector $\frac{1}{2}(a \sqrt{3}\, e_1 + b\, e_2) \in \mathbb{C}^2$ represented by
`t : IntPair`. -/
@[expose]
def g2TupleVec (t : IntPair) : Fin 2 → ℂ :=
  ![(t.1 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) / 2, (t.2 : ℂ) / 2]

/-- The 6-root positive system $G_2^+ \subset \mathbb{C}^2$ (`main.tex:2657-2661`). -/
@[expose]
def g2PosConfig : Finset (Fin 2 → ℂ) :=
  by classical exact (g2PosList.map g2TupleVec).toFinset

/-- The full 12-root system $G_2 = G_2^+ \sqcup (-G_2^+) \subset \mathbb{C}^2$. -/
@[expose]
def g2Config : Finset (Fin 2 → ℂ) :=
  by classical exact (g2FullList.map g2TupleVec).toFinset

/-- Multiplicity function $c_\alpha$ on $G_2$ assigning $p$ to short roots and $q$ to long roots
(`main.tex:2661`). -/
@[expose]
def g2Multiplicity (p q : ℂ) (α : Fin 2 → ℂ) : ℂ :=
  by classical exact
    if α ∈ (g2ShortFullList.map g2TupleVec).toFinset then p
    else if α ∈ (g2LongFullList.map g2TupleVec).toFinset then q
    else 0

private lemma g2Lists_nodup_and_disjoint :
    g2PosList.Nodup ∧ g2FullList.Nodup ∧
      (∀ t ∈ g2ShortFullList, t ∉ g2LongFullList) ∧
      (∀ t ∈ g2FullList, t ≠ (0, 0)) ∧
      (∀ s ∈ g2PosList, ∀ t ∈ g2PosList, s ≠ pairNeg t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem g2TupleVec_injective : Function.Injective g2TupleVec := by
  intro s t h
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [g2TupleVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at h0 h1
  have hs0 : (s.1 : ℂ) = (t.1 : ℂ) :=
    mul_right_cancel₀ hsq3 (by linear_combination 2 * h0)
  have hs1 : (s.2 : ℂ) = (t.2 : ℂ) := by linear_combination 2 * h1
  exact Prod.ext (Int.cast_injective hs0) (Int.cast_injective hs1)

theorem mem_g2PosConfig_iff {α : Fin 2 → ℂ} :
    α ∈ g2PosConfig ↔ ∃ t ∈ g2PosList, g2TupleVec t = α := by
  classical simp [g2PosConfig]

theorem mem_g2Config_iff {α : Fin 2 → ℂ} :
    α ∈ g2Config ↔ ∃ t ∈ g2FullList, g2TupleVec t = α := by
  classical simp [g2Config]

theorem ne_zero_of_mem_g2PosConfig : ∀ α ∈ g2PosConfig, α ≠ 0 := by
  intro α hα h0
  rcases mem_g2PosConfig_iff.mp hα with ⟨t, ht, rfl⟩
  have hzero : g2TupleVec (0, 0) = 0 := by
    ext i; fin_cases i <;> simp [g2TupleVec]
  rw [← hzero] at h0
  exact g2Lists_nodup_and_disjoint.2.2.2.1 t (List.mem_append_left _ ht) (g2TupleVec_injective h0)

theorem sum_g2PosConfig {M : Type*} [AddCommMonoid M] (g : (Fin 2 → ℂ) → M) :
    ∑ α ∈ g2PosConfig, g α = (g2PosList.map (g ∘ g2TupleVec)).sum := by
  classical
  dsimp [g2PosConfig]
  rw [List.sum_toFinset _ (g2Lists_nodup_and_disjoint.1.map g2TupleVec_injective), List.map_map]

theorem sum_g2Config {M : Type*} [AddCommMonoid M] (g : (Fin 2 → ℂ) → M) :
    ∑ α ∈ g2Config, g α = (g2FullList.map (g ∘ g2TupleVec)).sum := by
  classical
  dsimp [g2Config]
  rw [List.sum_toFinset _ (g2Lists_nodup_and_disjoint.2.1.map g2TupleVec_injective), List.map_map]

theorem g2TupleVec_neg (t : IntPair) : g2TupleVec (pairNeg t) = -g2TupleVec t := by
  ext i; fin_cases i <;> (dsimp [g2TupleVec, pairNeg]; push_cast; ring)

theorem sum_g2Config_eq_sum_g2PosConfig {M : Type*} [AddCommMonoid M] (g : (Fin 2 → ℂ) → M) :
    ∑ α ∈ g2Config, g α = ∑ α ∈ g2PosConfig, (g α + g (-α)) := by
  rw [sum_g2Config, sum_g2PosConfig]
  dsimp only [g2FullList]
  rw [List.map_append, List.sum_append, List.map_map]
  have hneg : (g2PosList.map ((g ∘ g2TupleVec) ∘ pairNeg)) =
      g2PosList.map (fun t ↦ g (-g2TupleVec t)) :=
    List.map_congr_left fun t _ ↦ by simp [Function.comp_apply, g2TupleVec_neg]
  rw [hneg, ← List.sum_map_add]
  rfl

theorem stdComplexBilin_g2TupleVec (a b : IntPair) :
    stdComplexBilin 2 (g2TupleVec a) (g2TupleVec b) = (g2Dot a b : ℂ) / 4 := by
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  rw [stdComplexBilin_apply, Fin.sum_univ_two]
  dsimp [g2TupleVec, g2Dot]
  push_cast
  linear_combination ((a.1 : ℂ) * (b.1 : ℂ) / 4) * hsq3

theorem g2Multiplicity_short {t : IntPair} (ht : t ∈ g2ShortFullList) (p q : ℂ) :
    g2Multiplicity p q (g2TupleVec t) = p := by
  classical
  dsimp [g2Multiplicity]
  have hmem : g2TupleVec t ∈ (g2ShortFullList.map g2TupleVec).toFinset :=
    List.mem_toFinset.mpr (List.mem_map_of_mem ht)
  simp only [hmem, ↓reduceIte]

theorem g2Multiplicity_long {t : IntPair} (ht : t ∈ g2LongFullList) (p q : ℂ) :
    g2Multiplicity p q (g2TupleVec t) = q := by
  classical
  dsimp [g2Multiplicity]
  have hnot : g2TupleVec t ∉ (g2ShortFullList.map g2TupleVec).toFinset := by
    rw [List.mem_toFinset, List.mem_map]
    rintro ⟨s, hs, hst⟩
    exact g2Lists_nodup_and_disjoint.2.2.1 s hs (g2TupleVec_injective hst ▸ ht)
  have hmem : g2TupleVec t ∈ (g2LongFullList.map g2TupleVec).toFinset :=
    List.mem_toFinset.mpr (List.mem_map_of_mem ht)
  simp only [hnot, hmem, ↓reduceIte]

theorem g2Multiplicity_neg (p q : ℂ) {t : IntPair} (ht : t ∈ g2FullList) :
    g2Multiplicity p q (-g2TupleVec t) = g2Multiplicity p q (g2TupleVec t) := by
  rw [← g2TupleVec_neg]
  have hpart : (t ∈ g2ShortFullList ∧ pairNeg t ∈ g2ShortFullList) ∨
      (t ∈ g2LongFullList ∧ pairNeg t ∈ g2LongFullList) := by
    revert t
    decide
  rcases hpart with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [g2Multiplicity_short h2, g2Multiplicity_short h1]
  · rw [g2Multiplicity_long h2, g2Multiplicity_long h1]

private lemma sum_g2PosConfig_g2Multiplicity (p q : ℂ) (f : ℂ → (Fin 2 → ℂ) → ℂ) :
    ∑ α ∈ g2PosConfig, f (g2Multiplicity p q α) α =
      f p (g2TupleVec (0, 2)) + f p (g2TupleVec (1, 1)) + f p (g2TupleVec (1, -1)) +
      f q (g2TupleVec (2, 0)) + f q (g2TupleVec (1, 3)) + f q (g2TupleVec (1, -3)) := by
  rw [sum_g2PosConfig]
  simp only [g2PosList, g2ShortPosList, g2LongPosList, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp_apply]
  rw [g2Multiplicity_short (t := (0, 2)) (by decide),
    g2Multiplicity_short (t := (1, 1)) (by decide),
    g2Multiplicity_short (t := (1, -1)) (by decide),
    g2Multiplicity_long (t := (2, 0)) (by decide),
    g2Multiplicity_long (t := (1, 3)) (by decide),
    g2Multiplicity_long (t := (1, -3)) (by decide)]
  ring

theorem trigRegDomain_g2Config_eq :
    TrigRegDomain (stdComplexBilin 2) g2Config =
      TrigRegDomain (stdComplexBilin 2) g2PosConfig := by
  ext x
  simp only [mem_trigRegDomain]
  constructor
  · intro h α hα
    rcases mem_g2PosConfig_iff.mp hα with ⟨t, ht, rfl⟩
    exact h _ (mem_g2Config_iff.mpr ⟨t, List.mem_append_left _ ht, rfl⟩)
  · intro h α hα
    rcases mem_g2Config_iff.mp hα with ⟨t, ht, rfl⟩
    rcases List.mem_append.mp ht with hp | hn
    · exact h _ (mem_g2PosConfig_iff.mpr ⟨t, hp, rfl⟩)
    · rcases List.mem_map.mp hn with ⟨s, hs, rfl⟩
      rw [g2TupleVec_neg, map_neg, LinearMap.neg_apply, Complex.sin_neg, neg_ne_zero]
      exact h _ (mem_g2PosConfig_iff.mpr ⟨s, hs, rfl⟩)

/-- **Commutativity for $G_2^+$** (`main.tex:1098, 2657-2666`): when $p = -3q$ or $p = -9q$,
`coordTrigPrepotential g2PosConfig (g2Multiplicity p q)` satisfies the commutativity equations on
`TrigAnalyticDomain`. -/
theorem satisfiesCommutativityOn_g2Pos {p q : ℂ} (hpq : p = -3 * q ∨ p = -9 * q) :
    SatisfiesCommutativityOn
      (coordTrigPrepotential g2PosConfig (g2Multiplicity p q))
      (TrigAnalyticDomain (stdComplexBilin 2) g2PosConfig) := by
  let F := coordTrigPrepotential g2PosConfig (g2Multiplicity p q)
  refine (satisfiesCommutativityOn_iff _ _).mpr fun x hx ↦ ?_
  have hC3 : ContDiffAt ℂ 3 F x := contDiffAt_coordTrigPrepotential _ _ hx
  have hx_reg := trigAnalyticDomain_subset_trigRegDomain _ _ hx
  have hsym12 : ∀ a b k, thirdPartial F x a b k = thirdPartial F x b a k :=
    fun a b k ↦ thirdPartial_comm₁₂ hC3 a b k
  have hsym23 : ∀ a b k, thirdPartial F x a b k = thirdPartial F x a k b :=
    fun a b k ↦ thirdPartial_comm₂₃ hC3 a b k
  -- Reduce `[M_0, M_1] = 0` on `Fin 2` to the single off-diagonal polynomial identity:
  suffices hoff : thirdPartial F x 0 0 0 * thirdPartial F x 0 1 1 +
      thirdPartial F x 0 0 1 * thirdPartial F x 1 1 1 -
      thirdPartial F x 0 0 1 ^ 2 - thirdPartial F x 0 1 1 ^ 2 = 0 by
    dsimp only [F] at hsym12 hsym23 hoff
    rw [satisfiesCommutativityAt_iff]
    refine ⟨hC3, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · rfl
    · ext a b
      fin_cases a <;> fin_cases b <;> (
        simp only [Matrix.mul_apply, Fin.sum_univ_two, thirdDerivMatrix_apply,
          Fin.zero_eta, Fin.mk_one, Fin.isValue]
        try rw [hsym23 1 1 0]
        rw [hsym12 1 0 1]
        try rw [hsym12 1 0 0]
        rw [hsym23 0 1 0])
      · ring
      · linear_combination hoff
      · linear_combination -hoff
      · ring
    · ext a b
      fin_cases a <;> fin_cases b <;> (
        simp only [Matrix.mul_apply, Fin.sum_univ_two, thirdDerivMatrix_apply,
          Fin.zero_eta, Fin.mk_one, Fin.isValue]
        try rw [hsym23 1 1 0]
        rw [hsym12 1 0 1]
        try rw [hsym12 1 0 0]
        rw [hsym23 0 1 0])
      · ring
      · linear_combination -hoff
      · linear_combination hoff
      · ring
    · rfl
  let sq3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
  have hsq3 : sq3 ^ 2 = 3 := by
    dsimp [sq3]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  let A : ℂ := sq3 * x 0 / 2
  let B : ℂ := x 1 / 2
  let sA := Complex.sin A
  let cA := Complex.cos A
  let sB := Complex.sin B
  let cB := Complex.cos B
  have hsin_mem : ∀ t ∈ g2PosList, Complex.sin (stdComplexBilin 2 (g2TupleVec t) x) ≠ 0 :=
    fun t ht ↦ mem_trigRegDomain.mp hx_reg _ (mem_g2PosConfig_iff.mpr ⟨t, ht, rfl⟩)
  have harg02 : stdComplexBilin 2 (g2TupleVec (0, 2)) x = 2 * B := by
    rw [stdComplexBilin_apply, Fin.sum_univ_two]; dsimp [g2TupleVec, B]; ring
  have harg11 : stdComplexBilin 2 (g2TupleVec (1, 1)) x = A + B := by
    rw [stdComplexBilin_apply, Fin.sum_univ_two]; dsimp [g2TupleVec, A, B, sq3]; ring
  have harg1m1 : stdComplexBilin 2 (g2TupleVec (1, -1)) x = A - B := by
    rw [stdComplexBilin_apply, Fin.sum_univ_two]; dsimp [g2TupleVec, A, B, sq3]; ring
  have harg20 : stdComplexBilin 2 (g2TupleVec (2, 0)) x = 2 * A := by
    rw [stdComplexBilin_apply, Fin.sum_univ_two]; dsimp [g2TupleVec, A, sq3]; ring
  have harg13 : stdComplexBilin 2 (g2TupleVec (1, 3)) x = A + (2 * B + B) := by
    rw [stdComplexBilin_apply, Fin.sum_univ_two]; dsimp [g2TupleVec, A, B, sq3]; ring
  have harg1m3 : stdComplexBilin 2 (g2TupleVec (1, -3)) x = A - (2 * B + B) := by
    rw [stdComplexBilin_apply, Fin.sum_univ_two]; dsimp [g2TupleVec, A, B, sq3]; ring
  have hs02 : 2 * sB * cB ≠ 0 := by
    have h := hsin_mem (0, 2) (by decide); rwa [harg02, Complex.sin_two_mul] at h
  have hs11 : sA * cB + cA * sB ≠ 0 := by
    have h := hsin_mem (1, 1) (by decide); rwa [harg11, Complex.sin_add] at h
  have hs1m1 : sA * cB - cA * sB ≠ 0 := by
    have h := hsin_mem (1, -1) (by decide); rwa [harg1m1, Complex.sin_sub] at h
  have hs20 : 2 * sA * cA ≠ 0 := by
    have h := hsin_mem (2, 0) (by decide); rwa [harg20, Complex.sin_two_mul] at h
  have hsin3B : Complex.sin (2 * B + B) = 3 * sB * cB ^ 2 - sB ^ 3 := by
    rw [Complex.sin_add, Complex.sin_two_mul, Complex.cos_two_mul]
    dsimp only [sB, cB]
    linear_combination sB * Complex.sin_sq_add_cos_sq B
  have hcos3B : Complex.cos (2 * B + B) = cB ^ 3 - 3 * sB ^ 2 * cB := by
    rw [Complex.cos_add, Complex.sin_two_mul, Complex.cos_two_mul]
    dsimp only [sB, cB]
    linear_combination cB * Complex.sin_sq_add_cos_sq B
  have hs13 : sA * (cB ^ 3 - 3 * sB ^ 2 * cB) + cA * (3 * sB * cB ^ 2 - sB ^ 3) ≠ 0 := by
    have h := hsin_mem (1, 3) (by decide)
    rwa [harg13, Complex.sin_add, hsin3B, hcos3B] at h
  have hs1m3 : sA * (cB ^ 3 - 3 * sB ^ 2 * cB) - cA * (3 * sB * cB ^ 2 - sB ^ 3) ≠ 0 := by
    have h := hsin_mem (1, -3) (by decide)
    rwa [harg1m3, Complex.sin_sub, hsin3B, hcos3B] at h
  have hcot02 : Complex.cot (2 * B) = (cB ^ 2 - sB ^ 2) / (2 * sB * cB) := by
    rw [Complex.cot_eq_cos_div_sin, Complex.sin_two_mul, show 2 * B = B + B by ring,
      Complex.cos_add]
    dsimp [sB, cB]; ring
  have hcot11 : Complex.cot (A + B) = (cA * cB - sA * sB) / (sA * cB + cA * sB) := by
    rw [Complex.cot_eq_cos_div_sin, Complex.cos_add, Complex.sin_add]
  have hcot1m1 : Complex.cot (A - B) = (cA * cB + sA * sB) / (sA * cB - cA * sB) := by
    rw [Complex.cot_eq_cos_div_sin, Complex.cos_sub, Complex.sin_sub]
  have hcot20 : Complex.cot (2 * A) = (cA ^ 2 - sA ^ 2) / (2 * sA * cA) := by
    rw [Complex.cot_eq_cos_div_sin, Complex.sin_two_mul, show 2 * A = A + A by ring,
      Complex.cos_add]
    dsimp [sA, cA]; ring
  have hcot13 : Complex.cot (A + (2 * B + B)) =
      (cA * (cB ^ 3 - 3 * sB ^ 2 * cB) - sA * (3 * sB * cB ^ 2 - sB ^ 3)) /
        (sA * (cB ^ 3 - 3 * sB ^ 2 * cB) + cA * (3 * sB * cB ^ 2 - sB ^ 3)) := by
    rw [Complex.cot_eq_cos_div_sin, Complex.cos_add A (2 * B + B), Complex.sin_add A (2 * B + B),
      hsin3B, hcos3B]
  have hcot1m3 : Complex.cot (A - (2 * B + B)) =
      (cA * (cB ^ 3 - 3 * sB ^ 2 * cB) + sA * (3 * sB * cB ^ 2 - sB ^ 3)) /
        (sA * (cB ^ 3 - 3 * sB ^ 2 * cB) - cA * (3 * sB * cB ^ 2 - sB ^ 3)) := by
    rw [Complex.cot_eq_cos_div_sin, Complex.cos_sub A (2 * B + B), Complex.sin_sub A (2 * B + B),
      hsin3B, hcos3B]
  have htp : ∀ i j k : Fin 2, thirdPartial F x i j k =
      p * (g2TupleVec (0, 2) i * g2TupleVec (0, 2) j * g2TupleVec (0, 2) k * Complex.cot (2 * B) +
           g2TupleVec (1, 1) i * g2TupleVec (1, 1) j * g2TupleVec (1, 1) k * Complex.cot (A + B) +
           g2TupleVec (1, -1) i * g2TupleVec (1, -1) j * g2TupleVec (1, -1) k *
             Complex.cot (A - B)) +
      q * (g2TupleVec (2, 0) i * g2TupleVec (2, 0) j * g2TupleVec (2, 0) k * Complex.cot (2 * A) +
           g2TupleVec (1, 3) i * g2TupleVec (1, 3) j * g2TupleVec (1, 3) k *
             Complex.cot (A + (2 * B + B)) +
           g2TupleVec (1, -3) i * g2TupleVec (1, -3) j * g2TupleVec (1, -3) k *
             Complex.cot (A - (2 * B + B))) := by
    intro i j k
    dsimp only [F]
    rw [thirdPartial_coordTrigPrepotential _ _ hx,
      sum_g2PosConfig_g2Multiplicity p q
        (fun c α ↦ c * α i * α j * α k * Complex.cot (stdComplexBilin 2 α x)),
      harg02, harg11, harg1m1, harg20, harg13, harg1m3]
    ring
  rw [htp 0 0 0, htp 0 1 1, htp 0 0 1, htp 1 1 1]
  dsimp only [g2TupleVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  change _ = (0 : ℂ)
  simp only [show ((Real.sqrt 3 : ℝ) : ℂ) = sq3 from rfl]
  -- Eliminate even powers of `sq3` before `field_simp`:
  have h3_elim :
      (p * ((0 : ℂ) / 2 * (0 / 2) * (0 / 2) * Complex.cot (2 * B) +
          1 * sq3 / 2 * (1 * sq3 / 2) * (1 * sq3 / 2) * Complex.cot (A + B) +
          1 * sq3 / 2 * (1 * sq3 / 2) * (1 * sq3 / 2) * Complex.cot (A - B)) +
        q * (2 * sq3 / 2 * (2 * sq3 / 2) * (2 * sq3 / 2) * Complex.cot (2 * A) +
          1 * sq3 / 2 * (1 * sq3 / 2) * (1 * sq3 / 2) * Complex.cot (A + (2 * B + B)) +
          1 * sq3 / 2 * (1 * sq3 / 2) * (1 * sq3 / 2) * Complex.cot (A - (2 * B + B)))) *
      (p * (0 / 2 * (2 / 2) * (2 / 2) * Complex.cot (2 * B) +
          1 * sq3 / 2 * (1 / 2) * (1 / 2) * Complex.cot (A + B) +
          1 * sq3 / 2 * (-1 / 2) * (-1 / 2) * Complex.cot (A - B)) +
        q * (2 * sq3 / 2 * (0 / 2) * (0 / 2) * Complex.cot (2 * A) +
          1 * sq3 / 2 * (3 / 2) * (3 / 2) * Complex.cot (A + (2 * B + B)) +
          1 * sq3 / 2 * (-3 / 2) * (-3 / 2) * Complex.cot (A - (2 * B + B)))) =
      (9 / 64 : ℂ) *
        (p * (Complex.cot (A + B) + Complex.cot (A - B)) +
          q * (8 * Complex.cot (2 * A) + Complex.cot (A + (2 * B + B)) +
            Complex.cot (A - (2 * B + B)))) *
        (p * (Complex.cot (A + B) + Complex.cot (A - B)) +
          9 * q * (Complex.cot (A + (2 * B + B)) + Complex.cot (A - (2 * B + B)))) := by
    linear_combination
      (1 / 64 : ℂ) * (sq3 ^ 2 + 3) *
        (p * (Complex.cot (A + B) + Complex.cot (A - B)) +
          q * (8 * Complex.cot (2 * A) + Complex.cot (A + (2 * B + B)) +
            Complex.cot (A - (2 * B + B)))) *
        (p * (Complex.cot (A + B) + Complex.cot (A - B)) +
          9 * q * (Complex.cot (A + (2 * B + B)) + Complex.cot (A - (2 * B + B)))) * hsq3
  have h001_elim :
      p * ((0 : ℂ) * sq3 / 2 * (0 * sq3 / 2) * (2 / 2) * Complex.cot (2 * B) +
          1 * sq3 / 2 * (1 * sq3 / 2) * (1 / 2) * Complex.cot (A + B) +
          1 * sq3 / 2 * (1 * sq3 / 2) * (-1 / 2) * Complex.cot (A - B)) +
        q * (2 * sq3 / 2 * (2 * sq3 / 2) * (0 / 2) * Complex.cot (2 * A) +
          1 * sq3 / 2 * (1 * sq3 / 2) * (3 / 2) * Complex.cot (A + (2 * B + B)) +
          1 * sq3 / 2 * (1 * sq3 / 2) * (-3 / 2) * Complex.cot (A - (2 * B + B))) =
      (3 / 8 : ℂ) *
        (p * (Complex.cot (A + B) - Complex.cot (A - B)) +
          3 * q * (Complex.cot (A + (2 * B + B)) - Complex.cot (A - (2 * B + B)))) := by
    linear_combination
      (1 / 8 : ℂ) *
        (p * (Complex.cot (A + B) - Complex.cot (A - B)) +
          3 * q * (Complex.cot (A + (2 * B + B)) - Complex.cot (A - (2 * B + B)))) * hsq3
  have h011_sq :
      (p * ((0 : ℂ) * sq3 / 2 * (2 / 2) * (2 / 2) * Complex.cot (2 * B) +
          1 * sq3 / 2 * (1 / 2) * (1 / 2) * Complex.cot (A + B) +
          1 * sq3 / 2 * (-1 / 2) * (-1 / 2) * Complex.cot (A - B)) +
        q * (2 * sq3 / 2 * (0 / 2) * (0 / 2) * Complex.cot (2 * A) +
          1 * sq3 / 2 * (3 / 2) * (3 / 2) * Complex.cot (A + (2 * B + B)) +
          1 * sq3 / 2 * (-3 / 2) * (-3 / 2) * Complex.cot (A - (2 * B + B)))) ^ 2 =
      (3 / 64 : ℂ) *
        (p * (Complex.cot (A + B) + Complex.cot (A - B)) +
          9 * q * (Complex.cot (A + (2 * B + B)) + Complex.cot (A - (2 * B + B)))) ^ 2 := by
    linear_combination
      (1 / 64 : ℂ) *
        (p * (Complex.cot (A + B) + Complex.cot (A - B)) +
          9 * q * (Complex.cot (A + (2 * B + B)) + Complex.cot (A - (2 * B + B)))) ^ 2 * hsq3
  push_cast
  rw [show (0 : ℂ) * sq3 / 2 = 0 / 2 by ring] at h001_elim h011_sq ⊢
  rw [h3_elim, h001_elim, h011_sq]
  have hsB : sB ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hs02).1).2
  have hcB : cB ≠ 0 := (mul_ne_zero_iff.mp hs02).2
  have hsA : sA ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hs20).1).2
  have hcA : cA ≠ 0 := (mul_ne_zero_iff.mp hs20).2
  rw [hcot02, hcot11, hcot1m1, hcot20, hcot13, hcot1m3]
  generalize hd11 : sA * cB + cA * sB = d11 at hs11 ⊢
  generalize hd1m1 : sA * cB - cA * sB = d1m1 at hs1m1 ⊢
  generalize hd13 : sA * (cB ^ 3 - 3 * sB ^ 2 * cB) + cA * (3 * sB * cB ^ 2 - sB ^ 3) = d13
    at hs13 ⊢
  generalize hd1m3 : sA * (cB ^ 3 - 3 * sB ^ 2 * cB) - cA * (3 * sB * cB ^ 2 - sB ^ 3) = d1m3
    at hs1m3 ⊢
  rcases hpq with rfl | rfl
  · field_simp
    rw [← hd11, ← hd1m1, ← hd13, ← hd1m3]
    ring
  · field_simp
    rw [← hd11, ← hd1m1, ← hd13, ← hd1m3]
    ring

/-! #### Weyl-Reflection Cosine Fourier Proof of `\eqref{new identity for e}` for $G_2^+$ -/

/-- Linear form $2(\alpha, x) = a \sqrt{3} x_1 + b x_2$ on `IntPair`. -/
def pairEval (t : IntPair) (x : Fin 2 → ℂ) : ℂ :=
  (t.1 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * x 0 + (t.2 : ℂ) * x 1

theorem two_mul_stdComplexBilin_g2TupleVec (t : IntPair) (x : Fin 2 → ℂ) :
    2 * stdComplexBilin 2 (g2TupleVec t) x = pairEval t x := by
  rw [stdComplexBilin_apply, Fin.sum_univ_two]
  dsimp [g2TupleVec, pairEval]; ring

theorem pairEval_neg (t : IntPair) (x : Fin 2 → ℂ) :
    pairEval (pairNeg t) x = -pairEval t x := by
  dsimp [pairEval, pairNeg]; push_cast; ring

theorem pairEval_sub_zsmul (a b : IntPair) (m : ℤ) (x : Fin 2 → ℂ) :
    pairEval (pairSub a (pairZsmul m b)) x = pairEval a x - (m : ℂ) * pairEval b x := by
  dsimp [pairEval, pairSub, pairZsmul]; push_cast; ring

/-- Crystallographic reflection coefficient $\frac{2(b, a)}{(b, b)}$ on `IntPair` for $G_2$. -/
def g2ReflectCoeff (b a : IntPair) : ℤ := (2 * g2Dot b a) / g2Dot b b
/-- Weyl reflection $s_b(a) = a - \frac{2(b, a)}{(b, b)} b$ on `IntPair` for $G_2$. -/
def g2ReflectPair (b a : IntPair) : IntPair := pairSub a (pairZsmul (g2ReflectCoeff b a) b)

private lemma g2ReflectPair_props_bool :
    g2FullList.all (fun b ↦ g2FullList.all (fun a ↦
      decide (2 * g2Dot b a = g2ReflectCoeff b a * g2Dot b b) &&
      decide (g2ReflectCoeff b a ∈ ([-3, -2, -1, 0, 1, 2, 3] : List ℤ)) &&
      decide (g2ReflectPair b a ∈ g2FullList) &&
      decide (g2ReflectPair b (g2ReflectPair b a) = a) &&
      decide (g2Dot b (g2ReflectPair b a) = -g2Dot b a) &&
      ((decide (a ∈ g2ShortFullList) && decide (g2ReflectPair b a ∈ g2ShortFullList)) ||
       (decide (a ∈ g2LongFullList) && decide (g2ReflectPair b a ∈ g2LongFullList))))) = true := by
  decide

private lemma g2ReflectPair_props {b a : IntPair} (hb : b ∈ g2FullList) (ha : a ∈ g2FullList) :
    2 * g2Dot b a = g2ReflectCoeff b a * g2Dot b b ∧
    g2ReflectCoeff b a ∈ ([-3, -2, -1, 0, 1, 2, 3] : List ℤ) ∧
    g2ReflectPair b a ∈ g2FullList ∧
    g2ReflectPair b (g2ReflectPair b a) = a ∧
    g2Dot b (g2ReflectPair b a) = -g2Dot b a ∧
    ((a ∈ g2ShortFullList ∧ g2ReflectPair b a ∈ g2ShortFullList) ∨
      (a ∈ g2LongFullList ∧ g2ReflectPair b a ∈ g2LongFullList)) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp g2ReflectPair_props_bool b hb) a ha
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Canonical sign normalization on `IntPair` identifying $w$ and $-w$ for cosine wavevectors. -/
def canonPair (w : IntPair) : IntPair :=
  if w.1 < 0 then pairNeg w
  else if w.1 = 0 ∧ w.2 < 0 then pairNeg w
  else w

theorem cos_pairEval_canonPair (w : IntPair) (x : Fin 2 → ℂ) :
    Complex.cos (pairEval (canonPair w) x) = Complex.cos (pairEval w x) := by
  dsimp [canonPair]
  split_ifs <;> simp [pairEval_neg, Complex.cos_neg]

/-- Cosine expansion list of $(\sin(2A) - \sin(2A - m \cdot 2B)) \cot B$ for
$m \in \{-3, \dots, 3\}$. -/
def g2ReflectCosTerms (a b : IntPair) (m : ℤ) : List (ℤ × IntPair) :=
  if m = 0 then []
  else if m = 1 then [(1, a), (1, pairSub a b)]
  else if m = -1 then [(-1, a), (-1, pairSub a (pairZsmul (-1) b))]
  else if m = 2 then [(1, a), (2, pairSub a b), (1, pairSub a (pairZsmul 2 b))]
  else if m = -2 then [(-1, a), (-2, pairSub a (pairZsmul (-1) b)),
    (-1, pairSub a (pairZsmul (-2) b))]
  else if m = 3 then [(1, a), (2, pairSub a b), (2, pairSub a (pairZsmul 2 b)),
    (1, pairSub a (pairZsmul 3 b))]
  else if m = -3 then [(-1, a), (-2, pairSub a (pairZsmul (-1) b)),
    (-2, pairSub a (pairZsmul (-2) b)), (-1, pairSub a (pairZsmul (-3) b))]
  else []

private lemma sin_diff_mul_cot_eq_g2ReflectCosTerms {a b : IntPair}
    (ha : a ∈ g2FullList) (hb : b ∈ g2FullList) {x : Fin 2 → ℂ}
    (hsinB : Complex.sin (stdComplexBilin 2 (g2TupleVec b) x) ≠ 0) :
    (Complex.sin (pairEval a x) - Complex.sin (pairEval (g2ReflectPair b a) x)) *
        Complex.cot (stdComplexBilin 2 (g2TupleVec b) x) =
      ((g2ReflectCosTerms a b (g2ReflectCoeff b a)).map
        fun p ↦ (p.1 : ℂ) * Complex.cos (pairEval p.2 x)).sum := by
  let m := g2ReflectCoeff b a
  set U := pairEval a x with hU_def
  set B := stdComplexBilin 2 (g2TupleVec b) x
  have h2B : 2 * B = pairEval b x := two_mul_stdComplexBilin_g2TupleVec b x
  have href_eval : pairEval (g2ReflectPair b a) x = U - (m : ℂ) * (2 * B) := by
    dsimp only [g2ReflectPair]
    rw [pairEval_sub_zsmul, ← hU_def, h2B]
  have hm_mem := (g2ReflectPair_props hb ha).2.1
  change m ∈ _ at hm_mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem
  rw [href_eval]
  change (Complex.sin U - Complex.sin (U - (m : ℂ) * (2 * B))) * Complex.cot B =
    ((g2ReflectCosTerms a b m).map fun p ↦ (p.1 : ℂ) * Complex.cos (pairEval p.2 x)).sum
  have hsub1 : pairEval (pairSub a b) x = U - 2 * B := by
    have h := pairEval_sub_zsmul a b 1 x
    simp only [pairZsmul, one_mul] at h
    rw [h, ← hU_def, ← h2B]; ring
  rcases hm_mem with hm | hm | hm | hm | hm | hm | hm
  · rw [hm]; dsimp [g2ReflectCosTerms]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have ha1 : pairEval (pairSub a (pairZsmul (-1) b)) x = U + 2 * B := by
      rw [pairEval_sub_zsmul, ← hU_def, ← h2B]; push_cast; ring
    have ha2 : pairEval (pairSub a (pairZsmul (-2) b)) x = U + 4 * B := by
      rw [pairEval_sub_zsmul, ← hU_def, ← h2B]; push_cast; ring
    have ha3 : pairEval (pairSub a (pairZsmul (-3) b)) x = U + 6 * B := by
      rw [pairEval_sub_zsmul, ← hU_def, ← h2B]; push_cast; ring
    have hlhs : U - ((-3 : ℤ) : ℂ) * (2 * B) = U + 6 * B := by push_cast; ring
    rw [hlhs, ha1, ha2, ha3, ← hU_def]
    have h1 := sin_sub_sin_two_mul_cot (U := U + 2 * B) hsinB
    have h2 := sin_sub_sin_two_mul_cot (U := U + 4 * B) hsinB
    have h3 := sin_sub_sin_two_mul_cot (U := U + 6 * B) hsinB
    rw [show U + 2 * B - 2 * B = U by ring] at h1
    rw [show U + 4 * B - 2 * B = U + 2 * B by ring] at h2
    rw [show U + 6 * B - 2 * B = U + 4 * B by ring] at h3
    push_cast; linear_combination -h1 - h2 - h3
  · rw [hm]; dsimp [g2ReflectCosTerms]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have ha1 : pairEval (pairSub a (pairZsmul (-1) b)) x = U + 2 * B := by
      rw [pairEval_sub_zsmul, ← hU_def, ← h2B]; push_cast; ring
    have ha2 : pairEval (pairSub a (pairZsmul (-2) b)) x = U + 4 * B := by
      rw [pairEval_sub_zsmul, ← hU_def, ← h2B]; push_cast; ring
    have hlhs : U - ((-2 : ℤ) : ℂ) * (2 * B) = U + 4 * B := by push_cast; ring
    rw [hlhs, ha1, ha2, ← hU_def]
    have h1 := sin_sub_sin_two_mul_cot (U := U + 2 * B) hsinB
    have h2 := sin_sub_sin_two_mul_cot (U := U + 4 * B) hsinB
    rw [show U + 2 * B - 2 * B = U by ring] at h1
    rw [show U + 4 * B - 2 * B = U + 2 * B by ring] at h2
    push_cast; linear_combination -h1 - h2
  · rw [hm]; dsimp [g2ReflectCosTerms]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have ha1 : pairEval (pairSub a (pairZsmul (-1) b)) x = U + 2 * B := by
      rw [pairEval_sub_zsmul, ← hU_def, ← h2B]; push_cast; ring
    have hlhs : U - ((-1 : ℤ) : ℂ) * (2 * B) = U + 2 * B := by push_cast; ring
    rw [hlhs, ha1, ← hU_def]
    have h1 := sin_sub_sin_two_mul_cot (U := U + 2 * B) hsinB
    rw [show U + 2 * B - 2 * B = U by ring] at h1
    push_cast; linear_combination -h1
  · rw [hm]; dsimp [g2ReflectCosTerms]; simp
  · rw [hm]; dsimp [g2ReflectCosTerms]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hlhs : U - ((1 : ℤ) : ℂ) * (2 * B) = U - 2 * B := by push_cast; ring
    rw [hlhs, hsub1, ← hU_def]
    have h1 := sin_sub_sin_two_mul_cot (U := U) hsinB
    push_cast; linear_combination h1
  · rw [hm]; dsimp [g2ReflectCosTerms]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hsub2 : pairEval (pairSub a (pairZsmul 2 b)) x = U - 4 * B := by
      rw [pairEval_sub_zsmul, ← hU_def, ← h2B]; push_cast; ring
    have hlhs : U - ((2 : ℤ) : ℂ) * (2 * B) = U - 4 * B := by push_cast; ring
    rw [hlhs, hsub1, hsub2, ← hU_def]
    have h1 := sin_sub_sin_two_mul_cot (U := U) hsinB
    have h2 := sin_sub_sin_two_mul_cot (U := U - 2 * B) hsinB
    rw [show U - 2 * B - 2 * B = U - 4 * B by ring] at h2
    push_cast; linear_combination h1 + h2
  · rw [hm]; dsimp [g2ReflectCosTerms]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hsub2 : pairEval (pairSub a (pairZsmul 2 b)) x = U - 4 * B := by
      rw [pairEval_sub_zsmul, ← hU_def, ← h2B]; push_cast; ring
    have hsub3 : pairEval (pairSub a (pairZsmul 3 b)) x = U - 6 * B := by
      rw [pairEval_sub_zsmul, ← hU_def, ← h2B]; push_cast; ring
    have hlhs : U - ((3 : ℤ) : ℂ) * (2 * B) = U - 6 * B := by push_cast; ring
    rw [hlhs, hsub1, hsub2, hsub3, ← hU_def]
    have h1 := sin_sub_sin_two_mul_cot (U := U) hsinB
    have h2 := sin_sub_sin_two_mul_cot (U := U - 2 * B) hsinB
    have h3 := sin_sub_sin_two_mul_cot (U := U - 4 * B) hsinB
    rw [show U - 2 * B - 2 * B = U - 4 * B by ring] at h2
    rw [show U - 4 * B - 2 * B = U - 6 * B by ring] at h3
    push_cast; linear_combination h1 + h2 + h3

/-- Canonical cosine wavevector list `(0, 0) :: g2PosList` for $G_2^+$. -/
def g2WaveList : List IntPair :=
  (0, 0) :: g2PosList

private lemma g2WaveList_nodup : g2WaveList.Nodup := by decide

/-- Accumulated integer Fourier coefficient of a canonical wavevector `w` in `terms`. -/
def g2WaveCoeff (terms : List (ℤ × IntPair)) (w : IntPair) : ℤ :=
  (terms.map fun p ↦ if canonPair p.2 == w then p.1 else 0).sum

private lemma list_sum_ite_eq_of_nodup_pair {W : List IntPair}
    (hW : W.Nodup) {u : IntPair} (hu : u ∈ W) (val : ℂ) :
    (W.map fun w ↦ if u = w then val else 0).sum = val := by
  induction W with
  | nil => cases hu
  | cons hd tl ih =>
    rcases List.nodup_cons.mp hW with ⟨hnot, htl⟩
    rcases List.mem_cons.mp hu with rfl | hmem
    · simp only [List.map_cons, List.sum_cons, ↓reduceIte]
      have hz : (tl.map fun w ↦ if u = w then val else 0) = tl.map fun _ ↦ (0 : ℂ) :=
        List.map_congr_left fun w hw ↦ by
          have hne : u ≠ w := fun heq ↦ hnot (heq ▸ hw)
          simp only [hne, ↓reduceIte]
      rw [hz]; simp
    · have hne : u ≠ hd := fun heq ↦ hnot (heq ▸ hmem)
      simp only [List.map_cons, List.sum_cons, hne, ↓reduceIte, zero_add]
      exact ih htl hmem

private lemma sum_cos_pairEval_eq_waveList {W : List IntPair} (hW : W.Nodup)
    (terms : List (ℤ × IntPair)) (hmem : ∀ p ∈ terms, canonPair p.2 ∈ W) (x : Fin 2 → ℂ) :
    (terms.map fun p ↦ (p.1 : ℂ) * Complex.cos (pairEval p.2 x)).sum =
      (W.map fun w ↦ (g2WaveCoeff terms w : ℂ) * Complex.cos (pairEval w x)).sum := by
  induction terms with
  | nil =>
    have hz : (W.map fun w ↦ (g2WaveCoeff [] w : ℂ) * Complex.cos (pairEval w x)) =
        W.map fun _ ↦ (0 : ℂ) :=
      List.map_congr_left fun _ _ ↦ by dsimp [g2WaveCoeff]; simp
    simp [hz]
  | cons hd tl ih =>
    have hhd_mem : canonPair hd.2 ∈ W := hmem hd List.mem_cons_self
    have htl_mem : ∀ p ∈ tl, canonPair p.2 ∈ W :=
      fun p hp ↦ hmem p (List.mem_cons_of_mem _ hp)
    simp only [List.map_cons, List.sum_cons, ih htl_mem, ← cos_pairEval_canonPair hd.2 x]
    have hsplit : (W.map fun w ↦ (g2WaveCoeff (hd :: tl) w : ℂ) * Complex.cos (pairEval w x)) =
        W.map fun w ↦
          (if canonPair hd.2 = w then (hd.1 : ℂ) * Complex.cos (pairEval w x) else 0) +
            (g2WaveCoeff tl w : ℂ) * Complex.cos (pairEval w x) := by
      refine List.map_congr_left fun w _ ↦ ?_
      dsimp only [g2WaveCoeff]
      simp only [List.map_cons, List.sum_cons, beq_iff_eq, Int.cast_add, Int.cast_ite,
        Int.cast_zero, add_mul, ite_mul, zero_mul]
    rw [hsplit, List.sum_map_add]
    congr 1
    have hite : (W.map fun w ↦
        if canonPair hd.2 = w then (hd.1 : ℂ) * Complex.cos (pairEval w x) else 0) =
        W.map fun w ↦
          if canonPair hd.2 = w then
            (hd.1 : ℂ) * Complex.cos (pairEval (canonPair hd.2) x)
          else 0 :=
      List.map_congr_left fun w _ ↦ by split_ifs with h <;> [rw [h]; rfl]
    rw [hite, list_sum_ite_eq_of_nodup_pair hW hhd_mem]

/-- Scaled integer basis product $4 (\beta, e_i)(\beta, e_j) / \mathrm{factor}_{ij}$ for $G_2$. -/
def g2BasisQuadInt (b : IntPair) (i j : Fin 2) : ℤ :=
  if i == 0 && j == 0 then 3 * b.1 * b.1
  else if i == 1 && j == 1 then b.2 * b.2
  else b.1 * b.2

/-- Irrationality prefactor (`1` on diagonal, $\sqrt{3}$ off diagonal) for $G_2$ basis products. -/
def g2BasisFactor (i j : Fin 2) : ℂ :=
  if i == j then 1 else ((Real.sqrt 3 : ℝ) : ℂ)

private lemma stdComplexBilin_g2TupleVec_basis_prod (b : IntPair) (i j : Fin 2) :
    stdComplexBilin 2 (g2TupleVec b) (stdBasisVec i) *
      stdComplexBilin 2 (g2TupleVec b) (stdBasisVec j) =
      g2BasisFactor i j * ((g2BasisQuadInt b i j : ℂ) / 4) := by
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  fin_cases i <;> fin_cases j <;> (
    simp only [stdComplexBilin_apply, Fin.sum_univ_two, stdBasisVec_apply,
      Fin.zero_eta, Fin.mk_one, Fin.isValue]
    dsimp [g2TupleVec, g2BasisFactor, g2BasisQuadInt]
    push_cast)
  · linear_combination ((b.1 : ℂ) ^ 2 / 4) * hsq3
  · ring
  · ring
  · ring

/-- Cosine Fourier expansion list of the left-hand side of `(8.5)` on $G_2^+$. -/
def g2LHSTerms (wBar wC : IntPair → ℤ) (i j : Fin 2) : List (ℤ × IntPair) :=
  g2FullList.flatMap fun b ↦
    g2FullList.flatMap fun a ↦
      let scale : ℤ := wBar a * wC b * g2Dot a b * g2BasisQuadInt b i j
      (g2ReflectCosTerms a b (g2ReflectCoeff b a)).map fun p ↦ (scale * p.1, p.2)

/-- Scaled integer root weight $c_\alpha / q$ in Case (3) (`p = -3q`) on $G_2$. -/
def g2WeightCase3 (t : IntPair) : ℤ := if g2Dot t t == 4 then -3 else 1
/-- Scaled integer root weight $c_\beta / q$ in Case (4) (`p = -9q`) on $G_2$. -/
def g2WeightCCase4 (t : IntPair) : ℤ := if g2Dot t t == 4 then -9 else 1
/-- Scaled integer auxiliary weight $\bar{c}_\alpha / q$ in Case (4) (`p = -9q`) on $G_2$. -/
def g2WeightBarCase4 (t : IntPair) : ℤ := if g2Dot t t == 4 then -9 else 0

/-- Target cosine Fourier terms for the right-hand side of `(8.5)` on $G_2^+$ in Case (3). -/
def g2RHSTermsCase3 (i j : Fin 2) : List (ℤ × IntPair) :=
  if i == j then
    g2PosList.flatMap fun a ↦ [(-576 * g2WeightCase3 a, (0, 0)), (576 * g2WeightCase3 a, a)]
  else []

/-- Target cosine Fourier terms for the right-hand side of `(8.5)` on $G_2^+$ in Case (4). -/
def g2RHSTermsCase4 (i j : Fin 2) : List (ℤ × IntPair) :=
  if i == j then
    (31104, (0, 0)) ::
      (g2PosList.flatMap fun a ↦
        [(576 * g2WeightBarCase4 a, (0, 0)), (-576 * g2WeightBarCase4 a, a)])
  else []

private lemma g2CosTerms_mem_waveList :
    ∀ b ∈ g2FullList, ∀ a ∈ g2FullList,
      ∀ p ∈ g2ReflectCosTerms a b (g2ReflectCoeff b a), canonPair p.2 ∈ g2WaveList := by
  decide

private lemma g2LHSTerms_mem_waveList (wBar wC : IntPair → ℤ) (i j : Fin 2) :
    ∀ p ∈ g2LHSTerms wBar wC i j, canonPair p.2 ∈ g2WaveList := by
  intro p hp
  dsimp [g2LHSTerms] at hp
  rcases List.mem_flatMap.mp hp with ⟨b, hb, hp₁⟩
  rcases List.mem_flatMap.mp hp₁ with ⟨a, ha, hp₂⟩
  rcases List.mem_map.mp hp₂ with ⟨q, hq, rfl⟩
  exact g2CosTerms_mem_waveList b hb a ha q hq

private lemma g2WaveCoeff_flatMap {α : Type*} (L : List α) (F : α → List (ℤ × IntPair))
    (w : IntPair) :
    g2WaveCoeff (L.flatMap F) w = (L.map fun x ↦ g2WaveCoeff (F x) w).sum := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    dsimp only [g2WaveCoeff] at ih ⊢
    simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

/-- Nested-sum integer Fourier coefficient accumulator over `g2FullList` for $G_2^+$. -/
def g2NestedWaveCoeff (wBar wC : IntPair → ℤ) (i j : Fin 2) (w : IntPair) : ℤ :=
  (g2FullList.map fun b ↦
    (g2FullList.map fun a ↦
      let scale : ℤ := wBar a * wC b * g2Dot a b * g2BasisQuadInt b i j
      g2WaveCoeff ((g2ReflectCosTerms a b (g2ReflectCoeff b a)).map fun p ↦
        (scale * p.1, p.2)) w).sum).sum

private lemma g2WaveCoeff_lhs_eq (wBar wC : IntPair → ℤ) (i j : Fin 2) (w : IntPair) :
    g2WaveCoeff (g2LHSTerms wBar wC i j) w = g2NestedWaveCoeff wBar wC i j w := by
  dsimp only [g2LHSTerms, g2NestedWaveCoeff]
  rw [g2WaveCoeff_flatMap]
  exact congrArg List.sum (List.map_congr_left fun b _ ↦ g2WaveCoeff_flatMap _ _ w)

private lemma g2RHSTerms_and_coeffs_decide :
    (∀ i j : Fin 2, ∀ p ∈ g2RHSTermsCase3 i j, canonPair p.2 ∈ g2WaveList) ∧
    (∀ i j : Fin 2, ∀ p ∈ g2RHSTermsCase4 i j, canonPair p.2 ∈ g2WaveList) ∧
    (∀ i j : Fin 2, ∀ w ∈ g2WaveList,
      g2NestedWaveCoeff g2WeightCase3 g2WeightCase3 i j w =
        g2WaveCoeff (g2RHSTermsCase3 i j) w) ∧
    (∀ i j : Fin 2, ∀ w ∈ g2WaveList,
      g2NestedWaveCoeff g2WeightBarCase4 g2WeightCCase4 i j w =
        g2WaveCoeff (g2RHSTermsCase4 i j) w) := by
  refine ⟨by decide, by decide, ?_, ?_⟩ <;> (intro i j; fin_cases i <;> fin_cases j <;> decide)

private lemma g2FullList_norm_partition {t : IntPair} (ht : t ∈ g2FullList) :
    (t ∈ g2ShortFullList ∧ (g2Dot t t == 4) = true) ∨
      (t ∈ g2LongFullList ∧ (g2Dot t t == 4) = false) := by
  revert t; decide

private lemma g2Weight_specs {t : IntPair} (ht : t ∈ g2FullList) (q : ℂ) :
    g2Multiplicity (-3 * q) q (g2TupleVec t) = (g2WeightCase3 t : ℂ) * q ∧
    g2Multiplicity (-9 * q) q (g2TupleVec t) = (g2WeightCCase4 t : ℂ) * q ∧
    g2Multiplicity (-9 * q) 0 (g2TupleVec t) = (g2WeightBarCase4 t : ℂ) * q := by
  rcases g2FullList_norm_partition ht with ⟨hs, hd⟩ | ⟨hl, hd⟩
  · simp [g2Multiplicity_short hs, g2WeightCase3, g2WeightCCase4, g2WeightBarCase4, hd]
  · simp [g2Multiplicity_long hl, g2WeightCase3, g2WeightCCase4, g2WeightBarCase4, hd]

private lemma g2Pos_basis_cot_sin_sum_eq_lhsTerms {pBar qBar p q q₀ : ℂ}
    {wBar wC : IntPair → ℤ}
    (hwBar : ∀ t ∈ g2FullList, g2Multiplicity pBar qBar (g2TupleVec t) = (wBar t : ℂ) * q₀)
    (hwC : ∀ t ∈ g2FullList, g2Multiplicity p q (g2TupleVec t) = (wC t : ℂ) * q₀)
    {x : Fin 2 → ℂ} (hx : x ∈ TrigRegDomain (stdComplexBilin 2) g2PosConfig)
    (i j : Fin 2) :
    (∑ α ∈ g2PosConfig, ∑ β ∈ g2PosConfig,
      g2Multiplicity pBar qBar α * g2Multiplicity p q β *
        stdComplexBilin 2 α β * stdComplexBilin 2 β (stdBasisVec i) *
          stdComplexBilin 2 β (stdBasisVec j) *
        Complex.sin (2 * stdComplexBilin 2 α x) * Complex.cot (stdComplexBilin 2 β x)) =
      g2BasisFactor i j * (q₀ ^ 2 / 128) *
        ((g2LHSTerms wBar wC i j).map fun p ↦ (p.1 : ℂ) * Complex.cos (pairEval p.2 x)).sum := by
  have hx_full : x ∈ TrigRegDomain (stdComplexBilin 2) g2Config :=
    trigRegDomain_g2Config_eq.symm ▸ hx
  have hfull_eq : (∑ α ∈ g2Config, ∑ β ∈ g2Config,
      g2Multiplicity pBar qBar α * g2Multiplicity p q β *
        stdComplexBilin 2 α β * stdComplexBilin 2 β (stdBasisVec i) *
          stdComplexBilin 2 β (stdBasisVec j) *
        Complex.sin (2 * stdComplexBilin 2 α x) * Complex.cot (stdComplexBilin 2 β x)) =
      4 * ∑ α ∈ g2PosConfig, ∑ β ∈ g2PosConfig,
        g2Multiplicity pBar qBar α * g2Multiplicity p q β *
          stdComplexBilin 2 α β * stdComplexBilin 2 β (stdBasisVec i) *
            stdComplexBilin 2 β (stdBasisVec j) *
          Complex.sin (2 * stdComplexBilin 2 α x) * Complex.cot (stdComplexBilin 2 β x) := by
    rw [sum_g2Config_eq_sum_g2PosConfig, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rcases mem_g2PosConfig_iff.mp hα with ⟨ta, hta, rfl⟩
    rw [sum_g2Config_eq_sum_g2PosConfig, sum_g2Config_eq_sum_g2PosConfig,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rcases mem_g2PosConfig_iff.mp hβ with ⟨tb, htb, rfl⟩
    rw [g2Multiplicity_neg _ _ (List.mem_append_left _ hta),
      g2Multiplicity_neg _ _ (List.mem_append_left _ htb)]
    simp only [map_neg, LinearMap.neg_apply, mul_neg, Complex.sin_neg, cot_neg, neg_neg]
    ring
  have hreflect_b : ∀ b ∈ g2FullList,
      (∑ α ∈ g2Config,
        g2Multiplicity pBar qBar α * g2Multiplicity p q (g2TupleVec b) *
          stdComplexBilin 2 α (g2TupleVec b) *
          stdComplexBilin 2 (g2TupleVec b) (stdBasisVec i) *
          stdComplexBilin 2 (g2TupleVec b) (stdBasisVec j) *
          Complex.sin (2 * stdComplexBilin 2 α x) *
          Complex.cot (stdComplexBilin 2 (g2TupleVec b) x)) =
      (g2BasisFactor i j * (q₀ ^ 2 / 32)) *
        ((g2FullList.flatMap fun a ↦
          let scale : ℤ := wBar a * wC b * g2Dot a b * g2BasisQuadInt b i j
          (g2ReflectCosTerms a b (g2ReflectCoeff b a)).map fun p ↦ (scale * p.1, p.2)).map
            fun p ↦ (p.1 : ℂ) * Complex.cos (pairEval p.2 x)).sum := by
    intro b hb
    have hsin_b : Complex.sin (stdComplexBilin 2 (g2TupleVec b) x) ≠ 0 :=
      mem_trigRegDomain.mp hx_full _ (mem_g2Config_iff.mpr ⟨b, hb, rfl⟩)
    let g : IntPair → ℂ := fun a ↦
      g2Multiplicity pBar qBar (g2TupleVec a) * g2Multiplicity p q (g2TupleVec b) *
        stdComplexBilin 2 (g2TupleVec a) (g2TupleVec b) *
        stdComplexBilin 2 (g2TupleVec b) (stdBasisVec i) *
        stdComplexBilin 2 (g2TupleVec b) (stdBasisVec j) *
        Complex.sin (2 * stdComplexBilin 2 (g2TupleVec a) x) *
        Complex.cot (stdComplexBilin 2 (g2TupleVec b) x)
    have hbij_list : (g2FullList.map g).sum =
        (g2FullList.map fun a ↦ g (g2ReflectPair b a)).sum := by
      classical
      rw [← List.sum_toFinset _ g2Lists_nodup_and_disjoint.2.1]
      have hbij : ∑ a ∈ g2FullList.toFinset, g a =
          ∑ a ∈ g2FullList.toFinset, g (g2ReflectPair b a) :=
        Finset.sum_bij (fun a _ ↦ g2ReflectPair b a)
          (fun a ha ↦ List.mem_toFinset.mpr
            (g2ReflectPair_props hb (List.mem_toFinset.mp ha)).2.2.1)
          (fun a₁ h₁ a₂ h₂ heq ↦ by
            have p₁ := g2ReflectPair_props hb (List.mem_toFinset.mp h₁)
            have p₂ := g2ReflectPair_props hb (List.mem_toFinset.mp h₂)
            rw [← p₁.2.2.2.1, heq, p₂.2.2.2.1])
          (fun a ha ↦
            let p_a := g2ReflectPair_props hb (List.mem_toFinset.mp ha)
            ⟨g2ReflectPair b a, List.mem_toFinset.mpr p_a.2.2.1, p_a.2.2.2.1⟩)
          (fun a ha ↦ by rw [(g2ReflectPair_props hb (List.mem_toFinset.mp ha)).2.2.2.1])
      rw [hbij, List.sum_toFinset _ g2Lists_nodup_and_disjoint.2.1]
    have hg_avg : (g2FullList.map g).sum =
        (1 / 2 : ℂ) * (g2FullList.map fun a ↦ g a + g (g2ReflectPair b a)).sum := by
      rw [List.sum_map_add, ← hbij_list]; ring
    rw [sum_g2Config]
    change (g2FullList.map g).sum = _
    rw [hg_avg]
    have hflat_map_sum : ∀ (L : List IntPair) (F : IntPair → List (ℤ × IntPair)),
        ((L.flatMap F).map fun p ↦ (p.1 : ℂ) * Complex.cos (pairEval p.2 x)).sum =
          (L.map fun a ↦ ((F a).map fun p ↦ (p.1 : ℂ) * Complex.cos (pairEval p.2 x)).sum).sum := by
      intro L F; induction L with
      | nil => simp
      | cons hd tl ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
    rw [hflat_map_sum, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun a ha ↦ ?_
    have hp := g2ReflectPair_props hb ha
    have hwBar_ref : g2Multiplicity pBar qBar (g2TupleVec (g2ReflectPair b a)) =
        (wBar a : ℂ) * q₀ := by
      rcases hp.2.2.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [g2Multiplicity_short h2, ← g2Multiplicity_short h1 pBar qBar, hwBar a ha]
      · rw [g2Multiplicity_long h2, ← g2Multiplicity_long h1 pBar qBar, hwBar a ha]
    have hdot_ref : stdComplexBilin 2 (g2TupleVec (g2ReflectPair b a)) (g2TupleVec b) =
        -stdComplexBilin 2 (g2TupleVec a) (g2TupleVec b) := by
      rw [(stdComplexBilin_isSymm 2).eq _ (g2TupleVec b),
        (stdComplexBilin_isSymm 2).eq _ (g2TupleVec b),
        stdComplexBilin_g2TupleVec, stdComplexBilin_g2TupleVec, hp.2.2.2.2.1]
      push_cast; ring
    dsimp only [g]
    have hprod_b := stdComplexBilin_g2TupleVec_basis_prod b i j
    rw [hwBar a ha, hwBar_ref, hwC b hb, hdot_ref,
      (stdComplexBilin_isSymm 2).eq (g2TupleVec a) (g2TupleVec b),
      stdComplexBilin_g2TupleVec b a,
      two_mul_stdComplexBilin_g2TupleVec a x,
      two_mul_stdComplexBilin_g2TupleVec (g2ReflectPair b a) x]
    have hcomb : (1 / 2 : ℂ) *
        ((wBar a : ℂ) * q₀ * ((wC b : ℂ) * q₀) * ((g2Dot b a : ℂ) / 4) *
            stdComplexBilin 2 (g2TupleVec b) (stdBasisVec i) *
            stdComplexBilin 2 (g2TupleVec b) (stdBasisVec j) *
            Complex.sin (pairEval a x) * Complex.cot (stdComplexBilin 2 (g2TupleVec b) x) +
          (wBar a : ℂ) * q₀ * ((wC b : ℂ) * q₀) * -((g2Dot b a : ℂ) / 4) *
            stdComplexBilin 2 (g2TupleVec b) (stdBasisVec i) *
            stdComplexBilin 2 (g2TupleVec b) (stdBasisVec j) *
            Complex.sin (pairEval (g2ReflectPair b a) x) *
            Complex.cot (stdComplexBilin 2 (g2TupleVec b) x)) =
        (g2BasisFactor i j * (q₀ ^ 2 / 32)) *
          (((wBar a * wC b * g2Dot b a * g2BasisQuadInt b i j : ℤ) : ℂ) *
            ((Complex.sin (pairEval a x) - Complex.sin (pairEval (g2ReflectPair b a) x)) *
              Complex.cot (stdComplexBilin 2 (g2TupleVec b) x))) := by
      push_cast
      linear_combination
        (wBar a : ℂ) * (wC b : ℂ) * q₀ ^ 2 * ((g2Dot b a : ℂ) / 8) *
          (Complex.sin (pairEval a x) - Complex.sin (pairEval (g2ReflectPair b a) x)) *
          Complex.cot (stdComplexBilin 2 (g2TupleVec b) x) * hprod_b
    have hdot_comm : g2Dot b a = g2Dot a b := by dsimp [g2Dot]; ring
    rw [hcomb, hdot_comm, sin_diff_mul_cot_eq_g2ReflectCosTerms ha hb hsin_b,
      ← List.sum_map_mul_left, List.map_map]
    congr 2
    exact List.map_congr_left fun p _ ↦ by dsimp; push_cast; ring
  have hswap_full : (∑ α ∈ g2Config, ∑ β ∈ g2Config,
      g2Multiplicity pBar qBar α * g2Multiplicity p q β *
        stdComplexBilin 2 α β * stdComplexBilin 2 β (stdBasisVec i) *
          stdComplexBilin 2 β (stdBasisVec j) *
        Complex.sin (2 * stdComplexBilin 2 α x) * Complex.cot (stdComplexBilin 2 β x)) =
      (g2BasisFactor i j * (q₀ ^ 2 / 32)) *
        ((g2LHSTerms wBar wC i j).map fun p ↦ (p.1 : ℂ) * Complex.cos (pairEval p.2 x)).sum := by
    rw [Finset.sum_comm, sum_g2Config]
    have hflat_outer : ∀ (L : List IntPair) (F : IntPair → List (ℤ × IntPair)),
        ((L.flatMap F).map fun p ↦ (p.1 : ℂ) * Complex.cos (pairEval p.2 x)).sum =
          (L.map fun b ↦ ((F b).map fun p ↦ (p.1 : ℂ) * Complex.cos (pairEval p.2 x)).sum).sum := by
      intro L F; induction L with
      | nil => simp
      | cons hd tl ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
    dsimp only [g2LHSTerms]
    rw [hflat_outer, ← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun b hb ↦ hreflect_b b hb
  linear_combination (1 / 4 : ℂ) * (hswap_full.symm.trans hfull_eq).symm

private lemma bilinear_cot_sin_sum_of_basis_2 (cBar c : (Fin 2 → ℂ) → ℂ) (K : ℂ) (x : Fin 2 → ℂ)
    (hbasis : ∀ i j : Fin 2,
      (∑ α ∈ g2PosConfig, ∑ β ∈ g2PosConfig,
        cBar α * c β * stdComplexBilin 2 α β * stdComplexBilin 2 β (stdBasisVec i) *
          stdComplexBilin 2 β (stdBasisVec j) *
          Complex.sin (2 * stdComplexBilin 2 α x) * Complex.cot (stdComplexBilin 2 β x)) =
        K * stdComplexBilin 2 (stdBasisVec i) (stdBasisVec j))
    (u v : Fin 2 → ℂ) :
    (∑ α ∈ g2PosConfig, ∑ β ∈ g2PosConfig,
      cBar α * c β * stdComplexBilin 2 α β * stdComplexBilin 2 β u * stdComplexBilin 2 β v *
        Complex.sin (2 * stdComplexBilin 2 α x) * Complex.cot (stdComplexBilin 2 β x)) =
      K * stdComplexBilin 2 u v := by
  have hu : u = ∑ i : Fin 2, u i • stdBasisVec i := by ext m; simp [stdBasisVec_apply]
  have hv : v = ∑ j : Fin 2, v j • stdBasisVec j := by ext m; simp [stdBasisVec_apply]
  have hexp : ∀ α β : Fin 2 → ℂ,
      cBar α * c β * stdComplexBilin 2 α β * stdComplexBilin 2 β u * stdComplexBilin 2 β v *
        Complex.sin (2 * stdComplexBilin 2 α x) * Complex.cot (stdComplexBilin 2 β x) =
      ∑ i : Fin 2, ∑ j : Fin 2, u i * v j *
        (cBar α * c β * stdComplexBilin 2 α β * stdComplexBilin 2 β (stdBasisVec i) *
          stdComplexBilin 2 β (stdBasisVec j) *
          Complex.sin (2 * stdComplexBilin 2 α x) * Complex.cot (stdComplexBilin 2 β x)) := by
    intro α β
    have hbu : stdComplexBilin 2 β u = ∑ i : Fin 2, u i * stdComplexBilin 2 β (stdBasisVec i) := by
      conv_lhs => rw [hu]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    have hbv : stdComplexBilin 2 β v = ∑ j : Fin 2, v j * stdComplexBilin 2 β (stdBasisVec j) := by
      conv_lhs => rw [hv]
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
    rw [hbu, hbv]
    have hprod : cBar α * c β * stdComplexBilin 2 α β *
        (∑ i : Fin 2, u i * stdComplexBilin 2 β (stdBasisVec i)) *
        (∑ j : Fin 2, v j * stdComplexBilin 2 β (stdBasisVec j)) *
        Complex.sin (2 * stdComplexBilin 2 α x) * Complex.cot (stdComplexBilin 2 β x) =
        (∑ i : Fin 2, u i * stdComplexBilin 2 β (stdBasisVec i)) *
          ((∑ j : Fin 2, v j * stdComplexBilin 2 β (stdBasisVec j)) *
            (cBar α * c β * stdComplexBilin 2 α β *
              Complex.sin (2 * stdComplexBilin 2 α x) * Complex.cot (stdComplexBilin 2 β x))) := by
      ring
    rw [hprod, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]
  have hswap_outer : (∑ α ∈ g2PosConfig, ∑ β ∈ g2PosConfig, ∑ i : Fin 2, ∑ j : Fin 2,
      u i * v j *
        (cBar α * c β * stdComplexBilin 2 α β * stdComplexBilin 2 β (stdBasisVec i) *
          stdComplexBilin 2 β (stdBasisVec j) *
          Complex.sin (2 * stdComplexBilin 2 α x) * Complex.cot (stdComplexBilin 2 β x))) =
      ∑ i : Fin 2, ∑ j : Fin 2, u i * v j *
        (∑ α ∈ g2PosConfig, ∑ β ∈ g2PosConfig,
          cBar α * c β * stdComplexBilin 2 α β * stdComplexBilin 2 β (stdBasisVec i) *
            stdComplexBilin 2 β (stdBasisVec j) *
            Complex.sin (2 * stdComplexBilin 2 α x) * Complex.cot (stdComplexBilin 2 β x)) := by
    have h1 : ∀ α ∈ g2PosConfig,
        (∑ β ∈ g2PosConfig, ∑ i : Fin 2, ∑ j : Fin 2,
          u i * v j *
            (cBar α * c β * stdComplexBilin 2 α β * stdComplexBilin 2 β (stdBasisVec i) *
              stdComplexBilin 2 β (stdBasisVec j) *
              Complex.sin (2 * stdComplexBilin 2 α x) * Complex.cot (stdComplexBilin 2 β x))) =
        ∑ i : Fin 2, ∑ j : Fin 2, u i * v j *
          (∑ β ∈ g2PosConfig,
            cBar α * c β * stdComplexBilin 2 α β * stdComplexBilin 2 β (stdBasisVec i) *
              stdComplexBilin 2 β (stdBasisVec j) *
              Complex.sin (2 * stdComplexBilin 2 α x) * Complex.cot (stdComplexBilin 2 β x)) := by
      intro α _; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap_outer]
  simp_rw [hbasis]
  have hij : ∀ i j : Fin 2,
      stdComplexBilin 2 (stdBasisVec i) (stdBasisVec j) = if i = j then 1 else 0 := by
    intro i j; simp [stdComplexBilin_apply, stdBasisVec_apply, eq_comm]
  simp only [hij, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    stdComplexBilin_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Identity `\eqref{new identity for e}` for $G_2^+$ in Case (3) (`p = -3q`)**
(`main.tex:2659-2661, 2685`). -/
theorem g2Pos_universal_identity_sum_case3 (q : ℂ) {x : Fin 2 → ℂ}
    (hx : x ∈ TrigRegDomain (stdComplexBilin 2) g2PosConfig) (u v : Fin 2 → ℂ) :
    (∑ α ∈ g2PosConfig, ∑ β ∈ g2PosConfig,
      g2Multiplicity (-3 * q) q α * g2Multiplicity (-3 * q) q β *
        stdComplexBilin 2 α β * stdComplexBilin 2 β u * stdComplexBilin 2 β v *
        Complex.sin (2 * stdComplexBilin 2 α x) * Complex.cot (stdComplexBilin 2 β x)) =
      (-9 * q * universalDenominator 0 (g2Multiplicity (-3 * q) q) g2PosConfig x) *
        stdComplexBilin 2 u v := by
  refine bilinear_cot_sin_sum_of_basis_2 _ _ _ x (fun i j ↦ ?_) u v
  have hdec := g2RHSTerms_and_coeffs_decide
  rw [g2Pos_basis_cot_sin_sum_eq_lhsTerms (fun t ht ↦ (g2Weight_specs ht q).1)
    (fun t ht ↦ (g2Weight_specs ht q).1) hx i j,
    sum_cos_pairEval_eq_waveList g2WaveList_nodup _ (g2LHSTerms_mem_waveList _ _ i j)]
  have heq_w : (g2WaveList.map fun w ↦
      (g2WaveCoeff (g2LHSTerms g2WeightCase3 g2WeightCase3 i j) w : ℂ) *
        Complex.cos (pairEval w x)).sum =
      ((g2RHSTermsCase3 i j).map fun p ↦ (p.1 : ℂ) * Complex.cos (pairEval p.2 x)).sum := by
    rw [sum_cos_pairEval_eq_waveList g2WaveList_nodup _ (hdec.1 i j)]
    exact congrArg List.sum (List.map_congr_left fun w hw ↦ by
      rw [g2WaveCoeff_lhs_eq, hdec.2.2.1 i j w hw])
  rw [heq_w]
  have hij : stdComplexBilin 2 (stdBasisVec i) (stdBasisVec j) = if i = j then 1 else 0 := by
    simp [stdComplexBilin_apply, stdBasisVec_apply, eq_comm]
  rw [hij]
  by_cases h : i = j
  · subst h
    have hbf : g2BasisFactor i i = 1 := by simp [g2BasisFactor]
    rw [hbf, one_mul]
    dsimp [g2RHSTermsCase3]
    simp only [beq_self_eq_true, ↓reduceIte, universalDenominator_apply, zero_add,
      sum_g2PosConfig, mul_one]
    have hflat : ∀ L : List IntPair,
        ((L.flatMap fun a ↦ [(-576 * g2WeightCase3 a, (0, 0)),
          (576 * g2WeightCase3 a, a)]).map
            fun p ↦ (p.1 : ℂ) * Complex.cos (pairEval p.2 x)).sum =
          (L.map fun a ↦ (-576 * (g2WeightCase3 a : ℂ)) * 1 +
            (576 * (g2WeightCase3 a : ℂ)) * Complex.cos (pairEval a x)).sum := by
      intro L; induction L with
      | nil => simp
      | cons hd tl ih =>
        have hp0 : pairEval (0, 0) x = 0 := by dsimp [pairEval]; ring
        simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.map_append,
          List.sum_cons, List.sum_nil, List.sum_append, ih, hp0, Complex.cos_zero]
        push_cast; ring
    rw [hflat, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun a ha ↦ ?_
    dsimp only [Function.comp_apply]
    rw [(g2Weight_specs (List.mem_append_left _ ha) q).1]
    have hsin2 : Complex.sin (stdComplexBilin 2 (g2TupleVec a) x) ^ 2 =
        (1 - Complex.cos (pairEval a x)) / 2 := by
      have h2 := two_mul_sin_sq_eq_one_sub_cos_two_mul (stdComplexBilin 2 (g2TupleVec a) x)
      rw [two_mul_stdComplexBilin_g2TupleVec] at h2
      linear_combination (1 / 2 : ℂ) * h2
    rw [hsin2]; ring
  · have hbf : (i == j) = false := beq_false_of_ne h
    simp [g2RHSTermsCase3, h, hbf]

/-- **Identity `\eqref{new identity for e}` for $G_2^+$ in Case (4) (`p = -9q`)**
(`main.tex:2663-2666, 2685`). -/
theorem g2Pos_universal_identity_sum_case4 (q : ℂ) {x : Fin 2 → ℂ}
    (hx : x ∈ TrigRegDomain (stdComplexBilin 2) g2PosConfig) (u v : Fin 2 → ℂ) :
    (∑ α ∈ g2PosConfig, ∑ β ∈ g2PosConfig,
      g2Multiplicity (-9 * q) 0 α * g2Multiplicity (-9 * q) q β *
        stdComplexBilin 2 α β * stdComplexBilin 2 β u * stdComplexBilin 2 β v *
        Complex.sin (2 * stdComplexBilin 2 α x) * Complex.cot (stdComplexBilin 2 β x)) =
      (9 * q * universalDenominator (27 * q) (g2Multiplicity (-9 * q) 0) g2PosConfig x) *
        stdComplexBilin 2 u v := by
  refine bilinear_cot_sin_sum_of_basis_2 _ _ _ x (fun i j ↦ ?_) u v
  have hdec := g2RHSTerms_and_coeffs_decide
  rw [g2Pos_basis_cot_sin_sum_eq_lhsTerms (fun t ht ↦ (g2Weight_specs ht q).2.2)
    (fun t ht ↦ (g2Weight_specs ht q).2.1) hx i j,
    sum_cos_pairEval_eq_waveList g2WaveList_nodup _ (g2LHSTerms_mem_waveList _ _ i j)]
  have heq_w : (g2WaveList.map fun w ↦
      (g2WaveCoeff (g2LHSTerms g2WeightBarCase4 g2WeightCCase4 i j) w : ℂ) *
        Complex.cos (pairEval w x)).sum =
      ((g2RHSTermsCase4 i j).map fun p ↦ (p.1 : ℂ) * Complex.cos (pairEval p.2 x)).sum := by
    rw [sum_cos_pairEval_eq_waveList g2WaveList_nodup _ (hdec.2.1 i j)]
    exact congrArg List.sum (List.map_congr_left fun w hw ↦ by
      rw [g2WaveCoeff_lhs_eq, hdec.2.2.2 i j w hw])
  rw [heq_w]
  have hij : stdComplexBilin 2 (stdBasisVec i) (stdBasisVec j) = if i = j then 1 else 0 := by
    simp [stdComplexBilin_apply, stdBasisVec_apply, eq_comm]
  rw [hij]
  by_cases h : i = j
  · subst h
    have hbf : g2BasisFactor i i = 1 := by simp [g2BasisFactor]
    rw [hbf, one_mul]
    have hp0 : pairEval (0, 0) x = 0 := by dsimp [pairEval]; ring
    dsimp [g2RHSTermsCase4]
    simp only [beq_self_eq_true, ↓reduceIte, universalDenominator_apply, sum_g2PosConfig,
      List.map_cons, List.sum_cons, hp0, Complex.cos_zero, mul_one, Int.cast_ofNat]
    have hflat : ∀ L : List IntPair,
        ((L.flatMap fun a ↦ [(576 * g2WeightBarCase4 a, (0, 0)),
          (-576 * g2WeightBarCase4 a, a)]).map
            fun p ↦ (p.1 : ℂ) * Complex.cos (pairEval p.2 x)).sum =
          (L.map fun a ↦ (576 * (g2WeightBarCase4 a : ℂ)) * 1 +
            (-576 * (g2WeightBarCase4 a : ℂ)) * Complex.cos (pairEval a x)).sum := by
      intro L; induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.map_append,
          List.sum_cons, List.sum_nil, List.sum_append, ih, hp0, Complex.cos_zero]
        push_cast; ring
    rw [hflat, mul_add, ← List.sum_map_mul_left, mul_add, ← List.sum_map_mul_left]
    have h31104 : q ^ 2 / 128 * (31104 : ℂ) = 9 * q * (27 * q) := by ring
    rw [h31104]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun a ha ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [(g2Weight_specs (List.mem_append_left _ ha) q).2.2]
    have hsin2 : Complex.sin (stdComplexBilin 2 (g2TupleVec a) x) ^ 2 =
        (1 - Complex.cos (pairEval a x)) / 2 := by
      have h2 := two_mul_sin_sq_eq_one_sub_cos_two_mul (stdComplexBilin 2 (g2TupleVec a) x)
      rw [two_mul_stdComplexBilin_g2TupleVec] at h2
      linear_combination (1 / 2 : ℂ) * h2
    rw [hsin2]; ring
  · have hbf : (i == j) = false := beq_false_of_ne h
    simp [g2RHSTermsCase4, h, hbf]

private lemma universalDenominator_g2PosConfig_zero_pi (H₀ p' q' : ℂ) :
    universalDenominator H₀ (g2Multiplicity p' q') g2PosConfig ![0, ((Real.pi : ℝ) : ℂ)] =
      H₀ + 2 * p' + 2 * q' := by
  let xStar : Fin 2 → ℂ := ![0, ((Real.pi : ℝ) : ℂ)]
  change universalDenominator H₀ (g2Multiplicity p' q') g2PosConfig xStar = H₀ + 2 * p' + 2 * q'
  rw [universalDenominator_apply,
    sum_g2PosConfig_g2Multiplicity p' q'
      (fun c α ↦ c * Complex.sin (stdComplexBilin 2 α xStar) ^ 2)]
  simp only [stdComplexBilin_apply, Fin.sum_univ_two, g2TupleVec, xStar, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add,
    Int.cast_ofNat, Int.cast_one, Int.cast_zero, Int.cast_neg]
  have h1 : (2 : ℂ) / 2 * (Real.pi : ℂ) = (Real.pi : ℂ) := by ring
  have h2 : (1 : ℂ) / 2 * (Real.pi : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
  have h3 : (-1 : ℂ) / 2 * (Real.pi : ℂ) = -((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
  have h4 : (0 : ℂ) / 2 * (Real.pi : ℂ) = 0 := by ring
  have h5 : (3 : ℂ) / 2 * (Real.pi : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) + (Real.pi : ℂ) := by
    push_cast; ring
  have h6 : (-3 : ℂ) / 2 * (Real.pi : ℂ) = -(((Real.pi / 2 : ℝ) : ℂ) + (Real.pi : ℂ)) := by
    push_cast; ring
  have hs_pi : Complex.sin (Real.pi : ℂ) = 0 := by rw [← Complex.ofReal_sin, Real.sin_pi]; rfl
  have hs_pi2 : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_two]; rfl
  have hs_3pi2 : Complex.sin (((Real.pi / 2 : ℝ) : ℂ) + (Real.pi : ℂ)) = -1 := by
    rw [Complex.sin_add_pi, hs_pi2]
  rw [h1, h2, h3, h4, h5, h6]
  simp only [Complex.sin_neg, hs_pi, hs_pi2, hs_3pi2, Complex.sin_zero]
  ring

/-- **Theorem 8.5, Case (3)** (`\label{universal e}`, `main.tex:2657-2661`): for $\mathcal{A} =
G_2^+$ with $p = -3q \neq 0$, $c_0 = -1/(9q)$, $H_0 = 0$, and $\bar{c}_\alpha = c_\alpha$,
`universalIdentityField` satisfies $e(F_{ij}) = \delta_{ij}$ and induces `SatisfiesMetricWDVVAt`
on the non-empty regular locus where $H(x) \neq 0$. -/
theorem isIdentityFieldAt_universal_g2Pos_case3 {p q : ℂ} (hp : p = -3 * q) (hq : q ≠ 0) :
    let c₀ : ℂ := -1 / (9 * q)
    (∀ x ∈ TrigAnalyticDomain (stdComplexBilin 2) g2PosConfig,
      universalDenominator 0 (g2Multiplicity p q) g2PosConfig x ≠ 0 →
        IsIdentityFieldAt (coordTrigPrepotential g2PosConfig (g2Multiplicity p q))
          (universalIdentityField c₀ 0 (g2Multiplicity p q) g2PosConfig) x ∧
        (Matrix.of fun i j ↦
          directionalSecondPartial (coordTrigPrepotential g2PosConfig (g2Multiplicity p q))
            (universalIdentityField c₀ 0 (g2Multiplicity p q) g2PosConfig) x i j) = 1 ∧
        SatisfiesMetricWDVVAt (coordTrigPrepotential g2PosConfig (g2Multiplicity p q)) 1 x) ∧
    (∃ x ∈ TrigAnalyticDomain (stdComplexBilin 2) g2PosConfig,
      universalDenominator 0 (g2Multiplicity p q) g2PosConfig x ≠ 0) := by
  subst hp
  intro c₀
  have hc₀ : c₀ ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hq)
  refine ⟨?_, ?_⟩
  · intro x hx hH
    have hid := isIdentityFieldAt_universalIdentityField_of_sum_identity hx hc₀ hH fun u v ↦ by
      rw [g2Pos_universal_identity_sum_case3 q (trigAnalyticDomain_subset_trigRegDomain _ _ hx) u v]
      congr 1; dsimp [c₀]; field_simp [hq]
    have hC3 := contDiffAt_coordTrigPrepotential g2PosConfig (g2Multiplicity (-3 * q) q) hx
    have hcomm := (satisfiesCommutativityOn_iff _ _).mp
      (satisfiesCommutativityOn_g2Pos (p := -3 * q) (q := q) (Or.inl rfl)) x hx
    exact ⟨hid, (directionalSecondPartial_eq_one_iff_isIdentityFieldAt hC3).mpr hid,
      (satisfiesMetricWDVVAt_one_of_commutativity_and_identityField hcomm hid).1⟩
  · let xStar : Fin 2 → ℂ := ![0, ((Real.pi : ℝ) : ℂ)]
    have hH_star : universalDenominator 0 (g2Multiplicity (-3 * q) q) g2PosConfig xStar ≠ 0 := by
      rw [universalDenominator_g2PosConfig_zero_pi]
      intro h0; apply hq; linear_combination (-1 / 4 : ℂ) * h0
    refine exists_mem_trigAnalyticDomain_and_ne_zero_of_im_eq_zero ne_zero_of_mem_g2PosConfig
      (continuous_universalDenominator _ _ _).continuousAt hH_star fun α hα ↦ ?_
    rcases mem_g2PosConfig_iff.mp hα with ⟨t, _, rfl⟩
    simp [stdComplexBilin_apply, Fin.sum_univ_two, g2TupleVec, xStar]

/-- **Theorem 8.5, Case (4)** (`\label{universal e}`, `main.tex:2663-2666`): for $\mathcal{A} =
G_2^+$ with $p = -9q \neq 0$, $c_0 = 1/(9q)$, $H_0 = 27q$, and $\bar{c}_\alpha = c_\alpha|_{q=0}$,
`universalIdentityField` satisfies $e(F_{ij}) = \delta_{ij}$ and induces `SatisfiesMetricWDVVAt`
on the non-empty regular locus where $H(x) \neq 0$. -/
theorem isIdentityFieldAt_universal_g2Pos_case4 {p q : ℂ} (hp : p = -9 * q) (hq : q ≠ 0) :
    let c₀ : ℂ := 1 / (9 * q)
    let H₀ : ℂ := 27 * q
    (∀ x ∈ TrigAnalyticDomain (stdComplexBilin 2) g2PosConfig,
      universalDenominator H₀ (g2Multiplicity p 0) g2PosConfig x ≠ 0 →
        IsIdentityFieldAt (coordTrigPrepotential g2PosConfig (g2Multiplicity p q))
          (universalIdentityField c₀ H₀ (g2Multiplicity p 0) g2PosConfig) x ∧
        (Matrix.of fun i j ↦
          directionalSecondPartial (coordTrigPrepotential g2PosConfig (g2Multiplicity p q))
            (universalIdentityField c₀ H₀ (g2Multiplicity p 0) g2PosConfig) x i j) = 1 ∧
        SatisfiesMetricWDVVAt (coordTrigPrepotential g2PosConfig (g2Multiplicity p q)) 1 x) ∧
    (∃ x ∈ TrigAnalyticDomain (stdComplexBilin 2) g2PosConfig,
      universalDenominator H₀ (g2Multiplicity p 0) g2PosConfig x ≠ 0) := by
  subst hp
  intro c₀ H₀
  have hc₀ : c₀ ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) hq)
  refine ⟨?_, ?_⟩
  · intro x hx hH
    have hid := isIdentityFieldAt_universalIdentityField_of_sum_identity hx hc₀ hH fun u v ↦ by
      rw [g2Pos_universal_identity_sum_case4 q (trigAnalyticDomain_subset_trigRegDomain _ _ hx) u v]
      congr 1; dsimp [c₀, H₀]; field_simp [hq]
    have hC3 := contDiffAt_coordTrigPrepotential g2PosConfig (g2Multiplicity (-9 * q) q) hx
    have hcomm := (satisfiesCommutativityOn_iff _ _).mp
      (satisfiesCommutativityOn_g2Pos (p := -9 * q) (q := q) (Or.inr rfl)) x hx
    exact ⟨hid, (directionalSecondPartial_eq_one_iff_isIdentityFieldAt hC3).mpr hid,
      (satisfiesMetricWDVVAt_one_of_commutativity_and_identityField hcomm hid).1⟩
  · let xStar : Fin 2 → ℂ := ![0, ((Real.pi : ℝ) : ℂ)]
    have hH_star : universalDenominator H₀ (g2Multiplicity (-9 * q) 0) g2PosConfig xStar ≠ 0 := by
      rw [universalDenominator_g2PosConfig_zero_pi]
      dsimp only [H₀]
      intro h0; apply hq; linear_combination (1 / 9 : ℂ) * h0
    refine exists_mem_trigAnalyticDomain_and_ne_zero_of_im_eq_zero ne_zero_of_mem_g2PosConfig
      (continuous_universalDenominator _ _ _).continuousAt hH_star fun α hα ↦ ?_
    rcases mem_g2PosConfig_iff.mp hα with ⟨t, _, rfl⟩
    simp [stdComplexBilin_apply, Fin.sum_univ_two, g2TupleVec, xStar]

end G2RootSystem


end

end Papers.arxiv_2210_03111
