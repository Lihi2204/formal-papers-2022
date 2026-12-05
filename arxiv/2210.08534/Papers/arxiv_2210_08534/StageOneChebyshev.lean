module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolson Bell, Alan Frieze, "Rainbow powers
   of a Hamilton cycle in G n,p", arXiv:2210.08534v2, https://arxiv.org/abs/2210.08534v2, DOI:
   https://doi.org/10.1002/jgt.23054. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2210_08534.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Stage 1 Rainbow Concentration and Well-Behaved Hypergraph Filtering

Stage 1 moment calculations, Chebyshev concentration of $\mathcal{H}^*(c)$, and Markov
concentration for $\mathcal{H}^{**}(c)$, formalizing `\eqref{spreadf}`, Section 2.1
(`\eqref{esy}`, `\eqref{fsum}`, `\eqref{cA}`), and `\eqref{expf}`–`\eqref{expfbig}` of Bell and
Frieze (`arXiv:2210.08534`), proved under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2210.08534».overlapCount_le_two_pow_div_pow_of_isRSpread`
- `Papers.«arxiv-2210.08534».card_ge_pow_of_isRSpread`
- `Papers.«arxiv-2210.08534».integral_card_rainbowEdges_sq_le`
- `Papers.«arxiv-2210.08534».variance_card_rainbowEdges_le`
- `Papers.«arxiv-2210.08534».stageOne_chebyshev_concentration`
- `Papers.«arxiv-2210.08534».wellBehavedRainbowEdges`
- `Papers.«arxiv-2210.08534».coloringMeasure_real_card_wellBehaved_ge`

## Source correspondence
Section 1.2 (`\eqref{spreadf}`, lines 274–277), Section 2.1 (`The size of \cH^*`, `\eqref{esy}`,
`\eqref{fsum}`, `\eqref{cA}`, lines 294–319), and Section 2.2 (`\eqref{expf}`–`\eqref{expfbig}`,
lines 321–333) of `main.tex` (`arXiv:2210.08534v2`).
-/

public section

namespace Papers.arxiv_2210_08534

open Finset MeasureTheory ProbabilityTheory

/-- Edge-transitivity implies `overlapCount ℋ A t = overlapCount ℋ B t` for all `A, B ∈ ℋ`. -/
theorem overlapCount_eq_of_isEdgeTransitive {X : Type*} [DecidableEq X] {ℋ : Finset (Finset X)}
    (htrans : IsEdgeTransitive ℋ) {A B : Finset X} (hA : A ∈ ℋ) (hB : B ∈ ℋ) (t : ℕ) :
    overlapCount ℋ A t = overlapCount ℋ B t := by
  obtain ⟨σ, hσ, hmap⟩ := isEdgeTransitive_iff.mp htrans B hB A hA
  rw [← hmap, overlapCount_map_perm hσ]

/-- In an `r`-uniform hypergraph `ℋ`, every edge `A ∈ ℋ` has `overlapCount ℋ A r = 1`. -/
theorem overlapCount_self_of_sized {X : Type*} [DecidableEq X] {ℋ : Finset (Finset X)} {r : ℕ}
    (hsz : (ℋ : Set (Finset X)).Sized r) {A : Finset X} (hA : A ∈ ℋ) :
    overlapCount ℋ A r = 1 := by
  rw [overlapCount_def, show ℋ.filter (fun B ↦ (B ∩ A).card = r) = {A} from ?_, card_singleton]
  ext B; simp only [mem_filter, mem_singleton]
  refine ⟨fun ⟨hB, _⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨hA, by simpa using hsz hA⟩⟩
  have heq : B ∩ A = B := eq_of_subset_of_card_le inter_subset_left (by have := hsz hB; omega)
  exact eq_of_subset_of_card_le (heq ▸ inter_subset_right)
    (by have := hsz hB; have := hsz hA; omega)

/-- Binomial overlap bound `f_{t, A} ≤ (r.choose t / κ ^ t) * |ℋ|` from `κ`-spreadness. -/
theorem overlapCount_le_choose_div_pow_of_isRSpread {X : Type*} [DecidableEq X]
    {ℋ : Finset (Finset X)} {r : ℕ} {κ : ℝ} (hspread : ℋ.IsRSpread κ)
    (hsz : (ℋ : Set (Finset X)).Sized r) {A : Finset X} (hA : A ∈ ℋ) (t : ℕ) :
    (overlapCount ℋ A t : ℝ) ≤ (r.choose t : ℝ) / κ ^ t * (ℋ.card : ℝ) := by
  obtain ⟨_, -, hstar⟩ := Finset.isRSpread_iff.mp hspread
  have hsub : ℋ.filter (fun B ↦ (B ∩ A).card = t) ⊆
      (A.powersetCard t).biUnion (fun S ↦ ℋ.starAt S) := fun B hB ↦ by
    obtain ⟨hBℋ, hBA⟩ := mem_filter.mp hB
    exact mem_biUnion.mpr ⟨B ∩ A, mem_powersetCard.mpr ⟨inter_subset_right, hBA⟩,
      mem_starAt.mpr ⟨hBℋ, inter_subset_left⟩⟩
  have hreal : (overlapCount ℋ A t : ℝ) ≤ ∑ S ∈ A.powersetCard t, ((ℋ.starAt S).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  refine hreal.trans ((sum_le_sum fun S hS ↦ by
    simpa [(mem_powersetCard.mp hS).2] using hstar S).trans (le_of_eq ?_))
  rw [sum_const, nsmul_eq_mul, card_powersetCard, hsz hA, div_eq_mul_inv]; ring

/-- Power-of-two overlap bound `f_{t, A} ≤ (2 ^ r / κ ^ t) * |ℋ|` for `r`-uniform `κ`-spread
hypergraphs. -/
theorem overlapCount_le_two_pow_div_pow_of_isRSpread {X : Type*} [DecidableEq X]
    {ℋ : Finset (Finset X)} {r : ℕ} {κ : ℝ} (hspread : ℋ.IsRSpread κ)
    (hsz : (ℋ : Set (Finset X)).Sized r) {A : Finset X} (hA : A ∈ ℋ) (t : ℕ) :
    (overlapCount ℋ A t : ℝ) ≤ (2 : ℝ) ^ r / κ ^ t * (ℋ.card : ℝ) := by
  obtain ⟨hκ, -, -⟩ := Finset.isRSpread_iff.mp hspread
  exact (overlapCount_le_choose_div_pow_of_isRSpread hspread hsz hA t).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.choose_le_two_pow r t) (pow_nonneg hκ.le t)) (Nat.cast_nonneg _))

/-- Any `r`-uniform, `κ`-spread hypergraph `ℋ` has cardinality at least `κ ^ r`. -/
theorem card_ge_pow_of_isRSpread {X : Type*} [DecidableEq X] {ℋ : Finset (Finset X)} {r : ℕ}
    {κ : ℝ} (hspread : ℋ.IsRSpread κ) (hsz : (ℋ : Set (Finset X)).Sized r) :
    κ ^ r ≤ (ℋ.card : ℝ) := by
  obtain ⟨hκ, ⟨A, hA⟩, hstar⟩ := Finset.isRSpread_iff.mp hspread
  have hone : (1 : ℝ) ≤ ((ℋ.starAt A).card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨A, mem_starAt.mpr ⟨hA, Subset.rfl⟩⟩
  have hle : (1 : ℝ) ≤ κ⁻¹ ^ r * (ℋ.card : ℝ) := hone.trans (by simpa [hsz hA] using hstar A)
  calc κ ^ r = κ ^ r * 1 := (mul_one _).symm
    _ ≤ κ ^ r * (κ⁻¹ ^ r * (ℋ.card : ℝ)) := mul_le_mul_of_nonneg_left hle (pow_nonneg hκ.le r)
    _ = (ℋ.card : ℝ) := by rw [← mul_assoc, ← mul_pow]; simp [hκ.ne']

/-- For an `r`-uniform, `κ`-spread hypergraph `ℋ` on finite `X` with `1 ≤ r`, `κ ≤ |X|`. -/
theorem le_card_of_isRSpread_sized {X : Type*} [Fintype X] [DecidableEq X]
    {ℋ : Finset (Finset X)} {r : ℕ} {κ : ℝ} (hspread : ℋ.IsRSpread κ)
    (hsz : (ℋ : Set (Finset X)).Sized r) (hr : 1 ≤ r) : κ ≤ (Fintype.card X : ℝ) := by
  obtain ⟨hκ, -, -⟩ := Finset.isRSpread_iff.mp hspread
  have hsub : ℋ ⊆ (univ : Finset X).powersetCard r := fun A hA ↦
    mem_powersetCard.mpr ⟨subset_univ A, hsz hA⟩
  have hch : ℋ.card ≤ (Fintype.card X).choose r := by
    simpa [card_powersetCard] using card_le_card hsub
  have hle : ℋ.card ≤ (Fintype.card X) ^ r := hch.trans ((Nat.le_mul_of_pos_right _
    (Nat.factorial_pos r)).trans (by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow _ r))
  exact (pow_le_pow_iff_left₀ hκ.le (Nat.cast_nonneg _) (by omega)).mp
    ((card_ge_pow_of_isRSpread hspread hsz).trans (by exact_mod_cast hle))
private lemma overlapCount_le_piecewise {X : Type*} [DecidableEq X] {ℋ : Finset (Finset X)}
    {r t : ℕ} {κ α K₀ : ℝ} (hspread : ℋ.IsRSpread κ) (hsz : (ℋ : Set (Finset X)).Sized r)
    (hp1 : ConditionP1 ℋ r κ α K₀) {B : Finset X} (hB : B ∈ ℋ) (ht : 1 ≤ t) :
    (overlapCount ℋ B t : ℝ) ≤
      (if (t : ℝ) ≤ α * (r : ℝ) then (K₀ / κ) ^ t else (2 : ℝ) ^ r / κ ^ t) * (ℋ.card : ℝ) := by
  split_ifs with hαt
  · exact conditionP1_iff.mp hp1 B hB t ht hαt
  · exact overlapCount_le_two_pow_div_pow_of_isRSpread hspread hsz hB t
private lemma descFactorial_add_eq (q a b : ℕ) :
    q.descFactorial (a + b) = q.descFactorial a * (q - a).descFactorial b := by
  rw [Nat.descFactorial_eq_prod_range, prod_range_add, Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_prod_range]
  exact congrArg _ (prod_congr rfl fun _ _ ↦ by omega)

/-- Lower bound `(q)_r / q^r ≥ exp(-r)` valid for all `r ≤ q`. -/
theorem descFactorial_div_pow_ge_exp_neg {q r : ℕ} (hrq : r ≤ q) :
    Real.exp (-(r : ℝ)) ≤ (q.descFactorial r : ℝ) / (q : ℝ) ^ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have hq : 0 < q := lt_of_lt_of_le hr hrq
    have hnat : r.factorial * q ^ r ≤ q.descFactorial r * r ^ r := by
      rw [← Nat.descFactorial_self r, Nat.descFactorial_eq_prod_range,
        Nat.descFactorial_eq_prod_range, pow_eq_prod_const q r, pow_eq_prod_const r r,
        ← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_le_prod fun i _ ↦ ?_
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm q r]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left i hrq) (r * q)
    have hterm : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp (r : ℝ) :=
      (single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg r) i) (Nat.cast_nonneg _))
        (mem_range.mpr (Nat.lt_succ_self r))).trans
        (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg r) (r + 1))
    have hrpow : (0 : ℝ) < (r : ℝ) ^ r := pow_pos (Nat.cast_pos.mpr hr) r
    have hstep1 : Real.exp (-(r : ℝ)) ≤ (r.factorial : ℝ) / (r : ℝ) ^ r := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hrpow, one_mul, mul_comm]
      exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos r))).mp hterm
    exact hstep1.trans
      ((div_le_div_iff₀ hrpow (pow_pos (Nat.cast_pos.mpr hq) r)).mpr (by exact_mod_cast hnat))

/-- Upper bound `q^t / (q)_t ≤ exp(t)` valid for all `t ≤ q`. -/
theorem pow_div_descFactorial_le_exp {q t : ℕ} (htq : t ≤ q) :
    (q : ℝ) ^ t / (q.descFactorial t : ℝ) ≤ Real.exp (t : ℝ) := by
  rcases Nat.eq_zero_or_pos t with rfl | _
  · simp
  · simpa [inv_div, Real.exp_neg] using
      inv_anti₀ (Real.exp_pos (-(t : ℝ))) (descFactorial_div_pow_ge_exp_neg htq)

/-- Relative bound `((q - t)_{r - t} / q^{r - t}) ≤ exp(t) * ((q)_r / q^r)` for `t ≤ r ≤ q`. -/
theorem descFactorial_sub_div_pow_le_exp_mul {q r t : ℕ} (htr : t ≤ r) (hrq : r ≤ q) :
    ((q - t).descFactorial (r - t) : ℝ) / (q : ℝ) ^ (r - t) ≤
      Real.exp (t : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · obtain ⟨rfl, rfl⟩ : r = 0 ∧ t = 0 := ⟨by omega, by omega⟩; simp
  · have htq : t ≤ q := htr.trans hrq
    have hdesc : (q.descFactorial r : ℝ) =
        (q.descFactorial t : ℝ) * ((q - t).descFactorial (r - t) : ℝ) := by
      have h := descFactorial_add_eq q t (r - t); rw [Nat.add_sub_of_le htr] at h; exact_mod_cast h
    have h1 : (q.descFactorial t : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr htq)).ne'
    have h2 : (q : ℝ) ^ t ≠ 0 := (pow_pos (Nat.cast_pos.mpr hq) t).ne'
    rw [show ((q - t).descFactorial (r - t) : ℝ) / (q : ℝ) ^ (r - t) =
      ((q : ℝ) ^ t / (q.descFactorial t : ℝ)) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r) by
        rw [hdesc, show (q : ℝ) ^ r = (q : ℝ) ^ t * (q : ℝ) ^ (r - t) by
          rw [← pow_add, Nat.add_sub_of_le htr]]; field_simp]
    exact mul_le_mul_of_nonneg_right (pow_div_descFactorial_le_exp htq)
      (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
private lemma coloringMeasure_eq_uniformOn_univ (X : Type*) [Fintype X] [DecidableEq X] (q : ℕ) :
    coloringMeasure X q = uniformOn (Set.univ : Set (X → Fin q)) := by
  rw [coloringMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset]; simp
private lemma coloringMeasure_real_eq_card_div {X : Type*} [Fintype X] [DecidableEq X]
    (q : ℕ) (P : (X → Fin q) → Prop) [DecidablePred P] : (coloringMeasure X q).real {c | P c} =
      (((univ : Finset (X → Fin q)).filter P).card : ℝ) / (q : ℝ) ^ Fintype.card X := by
  rw [coloringMeasure_eq_uniformOn_univ, show {c : X → Fin q | P c} =
    (((univ : Finset (X → Fin q)).filter P : Finset (X → Fin q)) : Set (X → Fin q)) by
      ext c; simp, Finset.uniformOn_univ_real_finset]; simp
private lemma integral_coloringMeasure_sum {X ι : Type*} [Fintype X] [DecidableEq X]
    (q : ℕ) (s : Finset ι) (f : ι → (X → Fin q) → ℝ) :
    ∫ c, (∑ i ∈ s, f i c) ∂(coloringMeasure X q) = ∑ i ∈ s, ∫ c, f i c ∂(coloringMeasure X q) := by
  simp_rw [coloringMeasure_eq_uniformOn_univ, TauCeti.Probability.integral_uniformOn_univ,
    smul_eq_mul, mul_sum]; rw [sum_comm]
private lemma integral_coloringMeasure_indicator {X : Type*} [Fintype X] [DecidableEq X]
    (q : ℕ) (P : (X → Fin q) → Prop) [DecidablePred P] :
    ∫ c, (if P c then (1 : ℝ) else 0) ∂(coloringMeasure X q) =
      (coloringMeasure X q).real {c | P c} := by
  rw [coloringMeasure_real_eq_card_div, coloringMeasure_eq_uniformOn_univ,
    TauCeti.Probability.integral_uniformOn_univ]; simp [sum_boole, div_eq_inv_mul]
private lemma card_inj_avoiding {D : Type*} [Fintype D] [DecidableEq D] {q : ℕ}
    (F : Finset (Fin q)) :
    ((univ : Finset (D → Fin q)).filter (fun f ↦ Function.Injective f ∧ ∀ y : D, f y ∉ F)).card =
      (q - F.card).descFactorial (Fintype.card D) := by
  let complF : Finset (Fin q) := (univ : Finset (Fin q)) \ F
  rw [← Fintype.card_coe, Fintype.card_congr
    (α := {f : D → Fin q // f ∈ (univ : Finset (D → Fin q)).filter
      (fun f ↦ Function.Injective f ∧ ∀ y : D, f y ∉ F)}) (β := D ↪ complF)
    { toFun := fun ⟨f, hf⟩ ↦ ⟨fun y ↦ ⟨f y, mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hf).2.2 y⟩⟩,
        fun _ _ h ↦ (mem_filter.mp hf).2.1 (congrArg Subtype.val h)⟩
      invFun := fun e ↦ ⟨fun y ↦ (e y).1, mem_filter.mpr ⟨mem_univ _,
        ⟨fun _ _ h ↦ e.injective (Subtype.ext h), fun y ↦ (mem_sdiff.mp (e y).2).2⟩⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ by ext; rfl },
    Fintype.card_embedding_eq, Fintype.card_coe]
  rw [show complF.card = q - F.card by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]]
private lemma coloringMeasure_real_and_isRainbow_union {X : Type*} [Fintype X] [DecidableEq X]
    {q : ℕ} (hq : 0 < q) {S D : Finset X} (hSD : Disjoint S D) {Q : (X → Fin q) → Prop}
    (hQ_indep : ∀ c₁ c₂ : X → Fin q, (∀ x ∉ D, c₁ x = c₂ x) → (Q c₁ ↔ Q c₂))
    (hQ_rain : ∀ c : X → Fin q, Q c → IsRainbow c S) :
    (coloringMeasure X q).real {c | Q c ∧ IsRainbow c (S ∪ D)} =
      (coloringMeasure X q).real {c | Q c} *
        (((q - S.card).descFactorial D.card : ℝ) / (q : ℝ) ^ D.card) := by
  classical
  rw [coloringMeasure_real_eq_card_div, coloringMeasure_real_eq_card_div]
  let e : (X → Fin q) ≃ (D → Fin q) × ({x : X // x ∉ D} → Fin q) :=
    Equiv.piEquivPiSubtypeProd (fun x : X ↦ x ∈ D) (fun _ ↦ Fin q)
  let f₀ : D → Fin q := fun _ ↦ ⟨0, hq⟩
  let G : Finset ({x : X // x ∉ D} → Fin q) := univ.filter (fun g ↦ Q (e.symm (f₀, g)))
  have he_not : ∀ f g x (hx : x ∉ D), e.symm (f, g) x = g ⟨x, hx⟩ := fun f g x hx ↦
    congrFun (congrArg Prod.snd (e.apply_symm_apply (f, g))) ⟨x, hx⟩
  have he_mem : ∀ f g x (hx : x ∈ D), e.symm (f, g) x = f ⟨x, hx⟩ := fun f g x hx ↦
    congrFun (congrArg Prod.fst (e.apply_symm_apply (f, g))) ⟨x, hx⟩
  have hQ_iff : ∀ f g, Q (e.symm (f, g)) ↔ g ∈ G := fun f g ↦ by
    simp only [G, mem_filter, mem_univ, true_and]
    exact hQ_indep _ _ fun x hx ↦ by rw [he_not _ _ _ hx, he_not _ _ _ hx]
  have hcard_Q : ((univ : Finset (X → Fin q)).filter Q).card = q ^ D.card * G.card := by
    rw [card_bij (s := (univ : Finset (X → Fin q)).filter Q) (t := (univ : Finset (D → Fin q)) ×ˢ G)
      (fun c _ ↦ e c) (fun c hc ↦ mem_product.mpr ⟨mem_univ _,
        (hQ_iff (e c).1 (e c).2).mp (by simpa using (mem_filter.mp hc).2)⟩)
      (fun _ _ _ _ h ↦ e.injective h) (fun ⟨f, g⟩ hfg ↦ ⟨e.symm (f, g), mem_filter.mpr
        ⟨mem_univ _, (hQ_iff f g).mpr (mem_product.mp hfg).2⟩, e.apply_symm_apply (f, g)⟩),
      card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  let imgS (g : {x : X // x ∉ D} → Fin q) : Finset (Fin q) :=
    S.attach.image (fun x ↦ g ⟨x.1, disjoint_left.mp hSD x.2⟩)
  let validF (g : {x : X // x ∉ D} → Fin q) : Finset (D → Fin q) :=
    univ.filter (fun f : D → Fin q ↦ Function.Injective f ∧ ∀ y : D, f y ∉ imgS g)
  have hcard_both : ((univ : Finset (X → Fin q)).filter
      (fun c ↦ Q c ∧ IsRainbow c (S ∪ D))).card = G.card * (q - S.card).descFactorial D.card := by
    have hbij : ((univ : Finset (X → Fin q)).filter (fun c ↦ Q c ∧ IsRainbow c (S ∪ D))).card =
        (G.sigma validF).card := by
      refine card_bij (fun c _ ↦ ⟨(e c).2, (e c).1⟩) ?_ ?_ ?_
      · intro c hc; obtain ⟨hQc, hRain⟩ := (mem_filter.mp hc).2
        refine mem_sigma.mpr ⟨(hQ_iff (e c).1 (e c).2).mp (by simpa using hQc),
          mem_filter.mpr ⟨mem_univ _, ⟨fun y₁ y₂ hy ↦ ?_, fun y hm ↦ ?_⟩⟩⟩
        · have h1 : c y₁.1 = (e c).1 y₁ := by simpa using he_mem (e c).1 (e c).2 y₁.1 y₁.2
          have h2 : c y₂.1 = (e c).1 y₂ := by simpa using he_mem (e c).1 (e c).2 y₂.1 y₂.2
          exact Subtype.ext (isRainbow_iff.mp hRain (mem_union_right S y₁.2)
            (mem_union_right S y₂.2) (h1.trans (hy.trans h2.symm)))
        · obtain ⟨⟨x, hxS⟩, -, hgx⟩ := mem_image.mp hm
          have hxD : x ∉ D := disjoint_left.mp hSD hxS
          have hcx : c x = (e c).2 ⟨x, hxD⟩ := by simpa using he_not (e c).1 (e c).2 x hxD
          have hcy : c y.1 = (e c).1 y := by simpa using he_mem (e c).1 (e c).2 y.1 y.2
          exact hxD (isRainbow_iff.mp hRain (mem_union_left D hxS) (mem_union_right S y.2)
            (hcx.trans (hgx.trans hcy.symm)) ▸ y.2)
      · intro c₁ _ c₂ _ h; obtain ⟨hg, hf⟩ := Sigma.mk.inj_iff.mp h
        exact e.injective (Prod.ext (eq_of_heq hf) hg)
      · intro ⟨g, f⟩ hfg; obtain ⟨hgG, hfV⟩ := mem_sigma.mp hfg
        obtain ⟨hf_inj, hf_av⟩ := (mem_filter.mp hfV).2
        have hQfg : Q (e.symm (f, g)) := (hQ_iff f g).mpr hgG
        refine ⟨e.symm (f, g), mem_filter.mpr ⟨mem_univ _, ⟨hQfg, ?_⟩⟩, ?_⟩
        · rw [isRainbow_iff]; intro x hx y hy hxy
          rcases mem_union.mp hx with hxS | hxD <;> rcases mem_union.mp hy with hyS | hyD
          · exact isRainbow_iff.mp (hQ_rain _ hQfg) hxS hyS hxy
          · rw [he_not f g x (disjoint_left.mp hSD hxS), he_mem f g y hyD] at hxy
            exact absurd (mem_image.mpr ⟨⟨x, hxS⟩, mem_attach _ _, hxy⟩) (hf_av ⟨y, hyD⟩)
          · rw [he_mem f g x hxD, he_not f g y (disjoint_left.mp hSD hyS)] at hxy
            exact absurd (mem_image.mpr ⟨⟨y, hyS⟩, mem_attach _ _, hxy.symm⟩) (hf_av ⟨x, hxD⟩)
          · rw [he_mem f g x hxD, he_mem f g y hyD] at hxy; exact congrArg Subtype.val (hf_inj hxy)
        · simp [e.apply_symm_apply]
    have hterm : ∀ g ∈ G, (validF g).card = (q - S.card).descFactorial D.card := fun g hgG ↦ by
      rw [card_inj_avoiding (imgS g), Fintype.card_coe, show (imgS g).card = S.card by
        dsimp only [imgS]; rw [card_image_of_injective, card_attach]
        intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hgx
        exact Subtype.ext (isRainbow_iff.mp (hQ_rain _ (mem_filter.mp hgG).2) hx₁ hx₂
          (by rw [he_not f₀ g x₁ (disjoint_left.mp hSD hx₁),
                he_not f₀ g x₂ (disjoint_left.mp hSD hx₂)]; exact hgx))]
    rw [hbij, card_sigma, sum_congr rfl hterm, sum_const, smul_eq_mul]
  rw [hcard_both, hcard_Q]
  have hqpow_ne : (q : ℝ) ^ D.card ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne')
  have hrew : ∀ (a b c d : ℝ), d ≠ 0 → a * b / c = (d * a / c) * (b / d) := fun _ _ _ _ _ ↦ by
    field_simp
  push_cast; exact hrew _ _ _ _ hqpow_ne

/-- Exact probability that `A ⊆ X` is rainbow under a uniform `q`-coloring (`0 < q`). -/
theorem coloringMeasure_real_isRainbow {X : Type*} [Fintype X] [DecidableEq X] {q : ℕ}
    (hq : 0 < q) {A : Finset X} :
    (coloringMeasure X q).real {c | IsRainbow c A} =
      (q.descFactorial A.card : ℝ) / (q : ℝ) ^ A.card := by
  have := isProbabilityMeasure_coloringMeasure X hq
  simpa [show {c : X → Fin q | True} = Set.univ from rfl, probReal_univ] using
    coloringMeasure_real_and_isRainbow_union (X := X) hq (disjoint_empty_left A)
      (Q := fun _ ↦ True) (fun _ _ _ ↦ Iff.rfl) (fun c _ ↦ isRainbow_empty c)
private lemma prob_isRainbow_inter_factor {X : Type*} [Fintype X] [DecidableEq X] {q r t : ℕ}
    (hq : 0 < q) {A B : Finset X} (hA : A.card = r) (hB : B.card = r) (ht : (B ∩ A).card = t) :
    (coloringMeasure X q).real {c | IsRainbow c A ∧ IsRainbow c B} =
      ((q.descFactorial r : ℝ) / (q : ℝ) ^ r) *
        (((q - t).descFactorial (r - t) : ℝ) / (q : ℝ) ^ (r - t)) := by
  have hdisj : Disjoint (B ∩ A) (B \ A) :=
    disjoint_left.mpr fun _ hxI hxD ↦ (mem_sdiff.mp hxD).2 (mem_inter.mp hxI).2
  have hindep : ∀ c₁ c₂ : X → Fin q, (∀ x ∉ B \ A, c₁ x = c₂ x) →
      (IsRainbow c₁ A ↔ IsRainbow c₂ A) := fun c₁ c₂ h ↦ by
    have hAon : ∀ x ∈ A, c₁ x = c₂ x := fun x hxA ↦ h x fun hxD ↦ (mem_sdiff.mp hxD).2 hxA
    simp only [isRainbow_iff, Set.InjOn, mem_coe]
    exact ⟨fun h1 x hx y hy hxy ↦ h1 hx hy (by rw [hAon x hx, hAon y hy, hxy]),
      fun h2 x hx y hy hxy ↦ h2 hx hy (by rw [← hAon x hx, ← hAon y hy, hxy])⟩
  have hDcard : (B \ A).card = r - t := by
    have hs := card_sdiff_add_card_inter B A; rw [ht, hB] at hs; omega
  have hstep := coloringMeasure_real_and_isRainbow_union hq hdisj hindep
    (fun _ hc ↦ hc.subset inter_subset_right)
  rwa [show (B ∩ A) ∪ (B \ A) = B by ext x; simp, coloringMeasure_real_isRainbow hq, hA, ht,
    hDcard] at hstep

/-- Exact joint rainbow probability of two `r`-subsets `A, B ⊆ X` meeting in `t` elements. -/
theorem coloringMeasure_real_isRainbow_inter {X : Type*} [Fintype X] [DecidableEq X] {q r t : ℕ}
    (hq : 0 < q) {A B : Finset X} (hA : A.card = r) (hB : B.card = r) (ht : (B ∩ A).card = t) :
    (coloringMeasure X q).real {c | IsRainbow c A ∧ IsRainbow c B} =
      (q.descFactorial t : ℝ) * ((q - t).descFactorial (r - t) : ℝ) ^ 2 /
        (q : ℝ) ^ (2 * r - t) := by
  rw [prob_isRainbow_inter_factor hq hA hB ht]
  have htr : t ≤ r := ht ▸ hA ▸ card_le_card inter_subset_right
  have hdesc : (q.descFactorial r : ℝ) =
      (q.descFactorial t : ℝ) * ((q - t).descFactorial (r - t) : ℝ) := by
    have h := descFactorial_add_eq q t (r - t); rw [Nat.add_sub_of_le htr] at h; exact_mod_cast h
  rw [hdesc, show (q : ℝ) ^ (2 * r - t) = (q : ℝ) ^ r * (q : ℝ) ^ (r - t) by
    rw [← pow_add]; congr 1; omega, sq]; ring

/-- First moment of `|ℋ*(c)|` under `coloringMeasure X q` (`0 < q`). -/
theorem integral_card_rainbowEdges {X : Type*} [Fintype X] [DecidableEq X] {q r : ℕ} (hq : 0 < q)
    {ℋ : Finset (Finset X)} (hsz : (ℋ : Set (Finset X)).Sized r) :
    ∫ c, ((rainbowEdges ℋ c).card : ℝ) ∂(coloringMeasure X q) =
      (ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r) := by
  have hfun : (fun c : X → Fin q ↦ ((rainbowEdges ℋ c).card : ℝ)) =
      fun c ↦ ∑ A ∈ ℋ, (if IsRainbow c A then (1 : ℝ) else 0) := by
    ext c; simp [rainbowEdges_def, sum_boole]
  have hA_eq : ∀ A ∈ ℋ, ∫ c, (if IsRainbow c A then (1 : ℝ) else 0) ∂(coloringMeasure X q) =
      (q.descFactorial r : ℝ) / (q : ℝ) ^ r := fun A hA ↦ by
    rw [integral_coloringMeasure_indicator, coloringMeasure_real_isRainbow hq, hsz hA]
  rw [hfun, integral_coloringMeasure_sum, sum_congr rfl hA_eq, sum_const, nsmul_eq_mul]

/-- Expected colored overlap `∫ 1_{B ∈ ℋ*(c)} * f*_{t, B}(c)` for a fixed edge `B ∈ ℋ`. -/
theorem integral_indicator_overlapCountRainbow {X : Type*} [Fintype X] [DecidableEq X] {q r : ℕ}
    (hq : 0 < q) {ℋ : Finset (Finset X)} (hsz : (ℋ : Set (Finset X)).Sized r)
    {B : Finset X} (hB : B ∈ ℋ) (t : ℕ) :
    ∫ c, (if IsRainbow c B then (overlapCountRainbow ℋ c B t : ℝ) else 0) ∂(coloringMeasure X q) =
      (overlapCount ℋ B t : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r) *
        (((q - t).descFactorial (r - t) : ℝ) / (q : ℝ) ^ (r - t)) := by
  have hfun : (fun c : X → Fin q ↦ if IsRainbow c B then (overlapCountRainbow ℋ c B t : ℝ) else 0) =
      fun c ↦ ∑ A ∈ ℋ.filter (fun A ↦ (A ∩ B).card = t),
        (if IsRainbow c A ∧ IsRainbow c B then (1 : ℝ) else 0) := by
    ext c; by_cases hBc : IsRainbow c B
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hBc h), overlapCountRainbow_eq_card_filter,
        show (rainbowEdges ℋ c).filter (fun A ↦ (A ∩ B).card = t) =
          (ℋ.filter (fun A ↦ (A ∩ B).card = t)).filter (fun A ↦ IsRainbow c A ∧ IsRainbow c B) by
          ext A; simp only [mem_filter, mem_rainbowEdges_iff]; tauto, sum_boole]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hBc)]; symm
      exact sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ absurd h hBc
  have hA_eq : ∀ A ∈ ℋ.filter (fun A ↦ (A ∩ B).card = t),
      ∫ c, (if IsRainbow c A ∧ IsRainbow c B then (1 : ℝ) else 0) ∂(coloringMeasure X q) =
      ((q.descFactorial r : ℝ) / (q : ℝ) ^ r) *
        (((q - t).descFactorial (r - t) : ℝ) / (q : ℝ) ^ (r - t)) := fun A hA ↦ by
    obtain ⟨hAℋ, hAB⟩ := mem_filter.mp hA
    rw [integral_coloringMeasure_indicator, prob_isRainbow_inter_factor hq (hsz hAℋ) (hsz hB)
      (by simpa [inter_comm] using hAB)]
  rw [hfun, integral_coloringMeasure_sum, sum_congr rfl hA_eq, sum_const, nsmul_eq_mul,
    ← overlapCount_def]; ring

/-- Stage 1 second-moment upper bound on the number of rainbow edges `|ℋ*(c)|`. -/
theorem integral_card_rainbowEdges_sq_le {X : Type*} [Fintype X] [DecidableEq X]
    {q r : ℕ} {κ α K₀ : ℝ} (hq : 0 < q) {ℋ : Finset (Finset X)} (htrans : IsEdgeTransitive ℋ)
    (hsz : (ℋ : Set (Finset X)).Sized r) (hspread : ℋ.IsRSpread κ) (hp1 : ConditionP1 ℋ r κ α K₀) :
    ∫ c, ((rainbowEdges ℋ c).card : ℝ) ^ 2 ∂(coloringMeasure X q) ≤
      ((ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)) *
        (1 + (ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r) +
          (ℋ.card : ℝ) * ∑ t ∈ Ico 1 r,
            (if (t : ℝ) ≤ α * (r : ℝ) then (K₀ / κ) ^ t else (r.choose t : ℝ) / κ ^ t) *
              (((q - t).descFactorial (r - t) : ℝ) / (q : ℝ) ^ (r - t))) := by
  let pR : ℝ := (q.descFactorial r : ℝ) / (q : ℝ) ^ r
  have hpR_nn : 0 ≤ pR := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  have hsq : (fun c : X → Fin q ↦ ((rainbowEdges ℋ c).card : ℝ) ^ 2) = fun c ↦ ∑ B ∈ ℋ,
      ∑ t ∈ range (r + 1), (if IsRainbow c B then (overlapCountRainbow ℋ c B t : ℝ) else 0) := by
    ext c
    have hpart : ∀ B ∈ ℋ, ((rainbowEdges ℋ c).card : ℝ) =
        ∑ t ∈ range (r + 1), (overlapCountRainbow ℋ c B t : ℝ) := fun B hB ↦ by
      have hmaps : ∀ A ∈ rainbowEdges ℋ c, (A ∩ B).card ∈ range (r + 1) := fun A _ ↦ by
        rw [mem_range]; have := card_le_card (inter_subset_right (s₁ := A) (s₂ := B))
        have := hsz hB; omega
      exact_mod_cast card_eq_sum_card_fiberwise hmaps
    conv_lhs => rw [sq]; lhs; rw [show ((rainbowEdges ℋ c).card : ℝ) = ∑ B ∈ ℋ,
        if IsRainbow c B then (1 : ℝ) else 0 by simp [rainbowEdges_def, sum_boole]]
    rw [sum_mul]; refine sum_congr rfl fun B hB ↦ ?_; by_cases hBc : IsRainbow c B
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hBc h), one_mul, hpart B hB]
      exact sum_congr rfl fun _ _ ↦ (ite_eq_left_iff.mpr (fun h ↦ absurd hBc h)).symm
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hBc), zero_mul]
      exact (sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hBc)).symm
  obtain ⟨_, ⟨A₁, hA₁⟩, _⟩ := Finset.isRSpread_iff.mp hspread
  have hB_eq : ∀ B ∈ ℋ, ∫ c, (∑ t ∈ range (r + 1),
        if IsRainbow c B then (overlapCountRainbow ℋ c B t : ℝ) else 0) ∂(coloringMeasure X q) =
      ∑ t ∈ range (r + 1), (overlapCount ℋ A₁ t : ℝ) * pR *
        (((q - t).descFactorial (r - t) : ℝ) / (q : ℝ) ^ (r - t)) := fun B hB ↦ by
    rw [integral_coloringMeasure_sum]; refine sum_congr rfl fun t _ ↦ ?_
    rw [integral_indicator_overlapCountRainbow hq hsz hB t,
      overlapCount_eq_of_isEdgeTransitive htrans hB hA₁ t]
  rw [hsq, integral_coloringMeasure_sum, sum_congr rfl hB_eq, sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [show Ico 1 0 = ∅ by simp]
    simp only [Nat.zero_add, range_one, sum_singleton, Nat.sub_zero, pow_zero,
      Nat.descFactorial_zero, Nat.cast_one, div_one, sum_empty, mul_zero, add_zero,
      overlapCount_self_of_sized hsz hA₁, pR]; linarith [sq_nonneg (ℋ.card : ℝ)]
  · rw [show range (r + 1) = insert 0 (insert r (Ico 1 r)) by
      ext t; simp only [mem_range, mem_insert, mem_Ico]; omega,
      sum_insert (by simp; omega), sum_insert (by simp)]
    have ht0 : (overlapCount ℋ A₁ 0 : ℝ) * pR *
        (((q - 0).descFactorial (r - 0) : ℝ) / (q : ℝ) ^ (r - 0)) ≤ (ℋ.card : ℝ) * pR * pR := by
      simp only [Nat.sub_zero]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast overlapCount_le_card ℋ A₁ 0) hpR_nn) hpR_nn
    have htr : (overlapCount ℋ A₁ r : ℝ) * pR *
        (((q - r).descFactorial (r - r) : ℝ) / (q : ℝ) ^ (r - r)) = pR := by
      rw [overlapCount_self_of_sized hsz hA₁]; simp
    have hmid : ∑ t ∈ Ico 1 r, (overlapCount ℋ A₁ t : ℝ) * pR *
          (((q - t).descFactorial (r - t) : ℝ) / (q : ℝ) ^ (r - t)) ≤
        pR * ((ℋ.card : ℝ) * ∑ t ∈ Ico 1 r,
          (if (t : ℝ) ≤ α * (r : ℝ) then (K₀ / κ) ^ t else (r.choose t : ℝ) / κ ^ t) *
            (((q - t).descFactorial (r - t) : ℝ) / (q : ℝ) ^ (r - t))) := by
      rw [mul_sum, mul_sum]; refine sum_le_sum fun t ht ↦ ?_
      have hover_le : (overlapCount ℋ A₁ t : ℝ) ≤
          (if (t : ℝ) ≤ α * (r : ℝ) then (K₀ / κ) ^ t else (r.choose t : ℝ) / κ ^ t) *
            (ℋ.card : ℝ) := by
        split_ifs with hαt
        · exact conditionP1_iff.mp hp1 A₁ hA₁ t (mem_Ico.mp ht).1 hαt
        · exact overlapCount_le_choose_div_pow_of_isRSpread hspread hsz hA₁ t
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hover_le hpR_nn)
        (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))).trans
        (le_of_eq (by ring))
    refine (mul_le_mul_of_nonneg_left (add_le_add ht0 (add_le_add (le_of_eq htr) hmid))
      (Nat.cast_nonneg ℋ.card)).trans (le_of_eq ?_); dsimp only [pR]; ring
private lemma memLp_two_coloringMeasure {X : Type*} [Fintype X] [DecidableEq X] {q : ℕ}
    (hq : 0 < q) (f : (X → Fin q) → ℝ) : MemLp f 2 (coloringMeasure X q) := by
  have := isProbabilityMeasure_coloringMeasure X hq
  refine memLp_of_bounded (a := -∑ c : X → Fin q, |f c|) (b := ∑ c : X → Fin q, |f c|) ?_
    Measurable.of_discrete.aestronglyMeasurable 2
  refine Filter.Eventually.of_forall fun c ↦ ⟨?_, (le_abs_self (f c)).trans
    (single_le_sum (fun c' _ ↦ abs_nonneg (f c')) (mem_univ c))⟩
  have hle := single_le_sum (fun c' _ ↦ abs_nonneg (f c')) (mem_univ c)
  linarith [neg_abs_le (f c)]

/-- Variance upper bound for `|ℋ*(c)|` under `coloringMeasure X q` (`1 ≤ r ≤ q`). -/
theorem variance_card_rainbowEdges_le {X : Type*} [Fintype X] [DecidableEq X]
    {q r : ℕ} {κ α K₀ : ℝ} (hr : 1 ≤ r) (hrq : r ≤ q) {ℋ : Finset (Finset X)}
    (htrans : IsEdgeTransitive ℋ) (hsz : (ℋ : Set (Finset X)).Sized r)
    (hspread : ℋ.IsRSpread κ) (hp1 : ConditionP1 ℋ r κ α K₀) :
    variance (fun c ↦ ((rainbowEdges ℋ c).card : ℝ)) (coloringMeasure X q) ≤
      (ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r) +
        ((ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)) ^ 2 *
          ∑ t ∈ Ico 1 r, (if (t : ℝ) ≤ α * (r : ℝ) then (K₀ / κ) ^ t else (2 : ℝ) ^ r / κ ^ t) *
            Real.exp (t : ℝ) := by
  have hq : 0 < q := lt_of_lt_of_le (by omega) hrq
  have := isProbabilityMeasure_coloringMeasure X hq
  let Z : (X → Fin q) → ℝ := fun c ↦ ((rainbowEdges ℋ c).card : ℝ)
  let pR : ℝ := (q.descFactorial r : ℝ) / (q : ℝ) ^ r
  rw [variance_eq_sub (memLp_two_coloringMeasure hq Z),
    show (coloringMeasure X q)[Z] = (ℋ.card : ℝ) * pR from integral_card_rainbowEdges hq hsz,
    show (coloringMeasure X q)[Z ^ 2] =
      ∫ c, ((rainbowEdges ℋ c).card : ℝ) ^ 2 ∂(coloringMeasure X q) from rfl]
  have hsq_le := integral_card_rainbowEdges_sq_le hq htrans hsz hspread hp1
  obtain ⟨hκ, ⟨A₁, hA₁⟩, -⟩ := Finset.isRSpread_iff.mp hspread
  have hpR_nn : 0 ≤ pR := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  have hsum_le : ∑ t ∈ Ico 1 r,
        (if (t : ℝ) ≤ α * (r : ℝ) then (K₀ / κ) ^ t else (r.choose t : ℝ) / κ ^ t) *
          (((q - t).descFactorial (r - t) : ℝ) / (q : ℝ) ^ (r - t)) ≤
      pR * ∑ t ∈ Ico 1 r, (if (t : ℝ) ≤ α * (r : ℝ) then (K₀ / κ) ^ t else (2 : ℝ) ^ r / κ ^ t) *
        Real.exp (t : ℝ) := by
    rw [mul_sum]; refine sum_le_sum fun t ht ↦ ?_; obtain ⟨ht1, htr_lt⟩ := mem_Ico.mp ht
    have hexp := descFactorial_sub_div_pow_le_exp_mul htr_lt.le hrq; split_ifs with hαt
    · have hKκ_nn : 0 ≤ (K₀ / κ) ^ t := nonneg_of_mul_nonneg_left
        ((Nat.cast_nonneg _).trans (conditionP1_iff.mp hp1 A₁ hA₁ t ht1 hαt))
        (Nat.cast_pos.mpr (card_pos.mpr ⟨A₁, hA₁⟩))
      exact (mul_le_mul_of_nonneg_left hexp hKκ_nn).trans (le_of_eq (by ring))
    · have hch : (r.choose t : ℝ) / κ ^ t ≤ (2 : ℝ) ^ r / κ ^ t := div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.choose_le_two_pow r t) (pow_nonneg hκ.le t)
      exact ((mul_le_mul_of_nonneg_right hch
          (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))).trans
        (mul_le_mul_of_nonneg_left hexp (div_nonneg (by positivity) (pow_nonneg hκ.le t)))).trans
        (le_of_eq (by ring))
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg ℋ.card))
    (mul_nonneg (Nat.cast_nonneg ℋ.card) hpR_nn)
  have halg : ∀ (c p s1 s2 : ℝ), c * p * (c * s1) ≤ c * p * (c * (p * s2)) →
      (c * p) * (1 + c * p + c * s1) - (c * p) ^ 2 ≤ c * p + (c * p) ^ 2 * s2 :=
    fun c p s1 s2 _ ↦ by linarith [show (c * p) * (1 + c * p + c * s1) - (c * p) ^ 2 =
      c * p + c * p * (c * s1) by ring, show c * p * (c * (p * s2)) = (c * p) ^ 2 * s2 by ring]
  dsimp only [pR] at hsq_le hmul ⊢; exact (sub_le_sub_right hsq_le _).trans (halg _ _ _ _ hmul)
private lemma sum_Ico_pow_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) (r : ℕ) :
    ∑ t ∈ Ico 1 r, u ^ t ≤ 2 * u := by
  rcases r with _ | n
  · simp; linarith
  · have htele : (1 - u) * ∑ t ∈ Ico 1 (n + 1), u ^ t = u * (1 - u ^ n) := by
      induction n with
      | zero => simp
      | succ m ihm => rw [sum_Ico_succ_top (Nat.le_add_left 1 m), mul_add, ihm]; ring
    linarith [mul_nonneg hu0 (pow_nonneg hu0 n),
      mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ 1 - u)
        (sum_nonneg fun t (_ : t ∈ Ico 1 (n + 1)) ↦ pow_nonneg hu0 t)]

/-- Stage 1 Chebyshev concentration: for `r ≥ r₀` and `κ ≥ κ₀` (uniformly in `X` and `q ≥ r`),
`|ℋ*(c)|` concentrates within `1 / 4` of its mean with failure probability at most `ε / 4`. -/
theorem stageOne_chebyshev_concentration.{u} {ε α K₀ : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hK₀ : 0 ≤ K₀) :
    ∃ r₀ : ℕ, ∃ κ₀ : ℝ, 1 ≤ κ₀ ∧
      ∀ {X : Type u} [Fintype X] [DecidableEq X] {r q : ℕ} {κ : ℝ} {ℋ : Finset (Finset X)},
        r₀ ≤ r → κ₀ ≤ κ → r ≤ q → (ℋ : Set (Finset X)).Sized r → ℋ.IsRSpread κ →
        IsEdgeTransitive ℋ → ConditionP1 ℋ r κ α K₀ → (coloringMeasure X q).real
          {c | |((rainbowEdges ℋ c).card : ℝ) -
              (ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)| >
            (1 / 4 : ℝ) * ((ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r))} ≤ ε / 4 := by
  classical
  let m : ℕ := Nat.ceil (1 / α) + 1; let r₀ : ℕ := Nat.ceil (192 / ε) + 1
  let κ₀ : ℝ := max 1 (max (Real.exp 1 * (192 / ε + 2))
    (max (Real.exp 1 * (K₀ + 1) * (384 / ε + 2)) (Real.exp 1 * (8 : ℝ) ^ m)))
  refine ⟨r₀, κ₀, le_max_left _ _, fun {X} _ _ {r q κ ℋ} hr₀ hκ₀ hrq hsz hspread htrans hp1 ↦ ?_⟩
  have hr1 : 1 ≤ r := (Nat.le_add_left 1 _).trans hr₀
  have hq : 0 < q := lt_of_lt_of_le (by omega) hrq
  have := isProbabilityMeasure_coloringMeasure X hq
  obtain ⟨hκ_pos, -, -⟩ := Finset.isRSpread_iff.mp hspread
  let Z : (X → Fin q) → ℝ := fun c ↦ ((rainbowEdges ℋ c).card : ℝ)
  let μZ : ℝ := (ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)
  have hκ1 : Real.exp 1 * (192 / ε + 2) ≤ κ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hκ₀)
  have hκ2 : Real.exp 1 * (K₀ + 1) * (384 / ε + 2) ≤ κ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hκ₀))
  have hκ3 : Real.exp 1 * (8 : ℝ) ^ m ≤ κ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hκ₀))
  have h192_pos : (0 : ℝ) < 192 / ε := by positivity
  have hμZ_ge : 192 / ε ≤ μZ := by
    have hdesc : (Real.exp 1)⁻¹ ^ r ≤ (q.descFactorial r : ℝ) / (q : ℝ) ^ r := by
      rw [show (Real.exp 1)⁻¹ ^ r = Real.exp (-(r : ℝ)) by
        rw [← Real.exp_neg, ← Real.exp_nat_mul]; ring_nf]
      exact descFactorial_div_pow_ge_exp_neg hrq
    have hbase : 192 / ε + 2 ≤ κ * (Real.exp 1)⁻¹ :=
      (le_mul_inv_iff₀ (Real.exp_pos 1)).mpr (by linarith)
    have hpow : κ * (Real.exp 1)⁻¹ ≤ (κ * (Real.exp 1)⁻¹) ^ r := by
      simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ κ * (Real.exp 1)⁻¹) hr1
    have hprod : (κ * (Real.exp 1)⁻¹) ^ r ≤ μZ := by
      rw [mul_pow]; exact mul_le_mul (card_ge_pow_of_isRSpread hspread hsz) hdesc (by positivity)
        (Nat.cast_nonneg _)
    linarith
  have hμZ_pos : 0 < μZ := lt_of_lt_of_le h192_pos hμZ_ge; have hterm1 : 1 / μZ ≤ ε / 192 := by
    simpa [one_div_div] using one_div_le_one_div_of_le h192_pos hμZ_ge
  have hsum_bound : ∑ t ∈ Ico 1 r,
        (if (t : ℝ) ≤ α * (r : ℝ) then (K₀ / κ) ^ t else (2 : ℝ) ^ r / κ ^ t) *
          Real.exp (t : ℝ) ≤ ε / 192 + ε / 192 := by
    rw [← sum_filter_add_sum_filter_not (Ico 1 r) (fun t : ℕ ↦ (t : ℝ) ≤ α * (r : ℝ))]
    refine add_le_add ?_ ?_
    · let u : ℝ := K₀ * Real.exp 1 / κ; have hu0 : 0 ≤ u := by positivity
      have hu_bound : u ≤ 1 / (384 / ε + 2) := by
        rw [div_le_div_iff₀ hκ_pos (by positivity)]; have := Real.exp_pos 1; nlinarith
      have h384 : (0 : ℝ) < 384 / ε := by positivity
      have hu_half : u ≤ 1 / 2 :=
        hu_bound.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
      have hu_eps : u ≤ ε / 384 := by
        simpa [one_div_div] using hu_bound.trans (one_div_le_one_div_of_le h384 (by linarith))
      rw [sum_congr (s₁ := (Ico 1 r).filter (fun t : ℕ ↦ (t : ℝ) ≤ α * (r : ℝ))) rfl fun t ht ↦ by
        have hcond := (mem_filter.mp ht).2
        change (if (t : ℝ) ≤ α * (r : ℝ) then (K₀ / κ) ^ t else (2 : ℝ) ^ r / κ ^ t) *
          Real.exp (t : ℝ) = u ^ t
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
          show Real.exp (t : ℝ) = (Real.exp 1) ^ t by rw [← Real.exp_nat_mul]; simp,
          div_pow, div_pow, mul_pow]; ring]
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun t _ _ ↦ pow_nonneg hu0 t)).trans
        ((sum_Ico_pow_le_two_mul hu0 hu_half r).trans (by linarith))
    · have hαm : 1 ≤ α * (m : ℝ) := by
        have hm_ge : 1 / α ≤ (m : ℝ) := by
          have := Nat.le_ceil (1 / α); dsimp only [m]; push_cast; linarith
        linarith [mul_le_mul_of_nonneg_left hm_ge hα.le, mul_one_div_cancel hα.ne']
      have heκ : Real.exp 1 / κ ≤ (8 : ℝ)⁻¹ ^ m := by
        rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ hκ_pos (by positivity)]; linarith
      let S₂ := (Ico 1 r).filter (fun t : ℕ ↦ ¬ (t : ℝ) ≤ α * (r : ℝ)); have hterm_S₂ : ∀ t ∈ S₂,
          (if (t : ℝ) ≤ α * (r : ℝ) then (K₀ / κ) ^ t else (2 : ℝ) ^ r / κ ^ t) *
            Real.exp (t : ℝ) ≤ (4⁻¹ : ℝ) ^ r := fun t ht ↦ by
        have hnot := (mem_filter.mp ht).2; have hrmt : r ≤ m * t := by
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          have h2 : (α * (m : ℝ)) * (r : ℝ) < ((m * t : ℕ) : ℝ) := by
            push_cast; linarith [mul_lt_mul_of_pos_left (lt_of_not_ge hnot) hm_pos]
          exact (Nat.cast_lt.mp ((le_mul_of_one_le_left (Nat.cast_nonneg r) hαm).trans_lt h2)).le
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
          show Real.exp (t : ℝ) = (Real.exp 1) ^ t by rw [← Real.exp_nat_mul]; simp,
          show (2 : ℝ) ^ r / κ ^ t * (Real.exp 1) ^ t =
            (2 : ℝ) ^ r * (Real.exp 1 / κ) ^ t by rw [div_pow]; ring]
        have hpow : (Real.exp 1 / κ) ^ t ≤ (8 : ℝ)⁻¹ ^ r :=
          (pow_le_pow_left₀ (by positivity) heκ t).trans
            (by rw [← pow_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hrmt)
        exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans (by rw [← mul_pow]; norm_num)
      have hcard_S₂ : (S₂.card : ℝ) ≤ (2 : ℝ) ^ r := by
        have h1 : S₂.card ≤ (Ico 1 r).card := card_filter_le _ _; rw [Nat.card_Ico] at h1
        exact_mod_cast (by omega : S₂.card ≤ r).trans Nat.lt_two_pow_self.le
      have h2r_inv : (2⁻¹ : ℝ) ^ r ≤ ε / 192 := by
        have hr0_cast : (r₀ : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr₀
        have hr_ge : 192 / ε ≤ (r : ℝ) := by
          have := Nat.le_ceil (192 / ε); dsimp only [r₀] at hr0_cast; push_cast at hr0_cast
          linarith
        simpa [inv_pow, one_div_div] using one_div_le_one_div_of_le h192_pos
          (hr_ge.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le))
      have hsum_S₂ : ∑ t ∈ S₂,
          (if (t : ℝ) ≤ α * (r : ℝ) then (K₀ / κ) ^ t else (2 : ℝ) ^ r / κ ^ t) *
            Real.exp (t : ℝ) ≤ (S₂.card : ℝ) * (4⁻¹ : ℝ) ^ r :=
        (sum_le_sum hterm_S₂).trans (by rw [sum_const, nsmul_eq_mul])
      have h24 : (2 : ℝ) ^ r * (4⁻¹ : ℝ) ^ r = (2⁻¹ : ℝ) ^ r := by
        rw [← mul_pow]; congr 1; norm_num
      exact hsum_S₂.trans ((mul_le_mul_of_nonneg_right hcard_S₂ (by positivity)).trans
        (h24.le.trans h2r_inv))
  have hvar := variance_card_rainbowEdges_le hr1 hrq htrans hsz hspread hp1
  have hmean : (coloringMeasure X q)[Z] = μZ := integral_card_rainbowEdges hq hsz
  have hcheb := meas_ge_le_variance_div_sq (μ := coloringMeasure X q)
    (memLp_two_coloringMeasure hq Z) (c := (1 / 4 : ℝ) * μZ) (by positivity)
  have hsub_set : {c : X → Fin q | |Z c - μZ| > (1 / 4 : ℝ) * μZ} ⊆
      {c : X → Fin q | (1 / 4 : ℝ) * μZ ≤ |Z c - (coloringMeasure X q)[Z]|} :=
    fun c (hc : |Z c - μZ| > _) ↦ by change (1 / 4 : ℝ) * μZ ≤ _; rw [hmean]; exact le_of_lt hc
  have hreal_cheb : (coloringMeasure X q).real {c | |Z c - μZ| > (1 / 4 : ℝ) * μZ} ≤
      variance Z (coloringMeasure X q) / ((1 / 4 : ℝ) * μZ) ^ 2 := by
    refine (measureReal_mono hsub_set).trans ?_; rw [Measure.real_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans
      (le_of_eq (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))))
  have hdiv_le : variance Z (coloringMeasure X q) / ((1 / 4 : ℝ) * μZ) ^ 2 ≤
      16 * (1 / μZ + ∑ t ∈ Ico 1 r,
        (if (t : ℝ) ≤ α * (r : ℝ) then (K₀ / κ) ^ t else (2 : ℝ) ^ r / κ ^ t) *
          Real.exp (t : ℝ)) := by
    rw [div_le_iff₀ (by positivity)]; have hμZ_ne : μZ ≠ 0 := hμZ_pos.ne'
    rw [show ∀ S : ℝ, 16 * (1 / μZ + S) * ((1 / 4 : ℝ) * μZ) ^ 2 = μZ + μZ ^ 2 * S from
      fun _ ↦ by field_simp; ring]; exact hvar
  linarith [hreal_cheb.trans hdiv_le]

/-- Overlap-controlled rainbow sub-hypergraph `ℋ**(c)` whose colored intersection counts
`f*_{t', B}(c)` satisfy Markov upper bounds for every `1 ≤ t' ≤ r`. -/
noncomputable def wellBehavedRainbowEdges {X : Type*} [DecidableEq X] {q : ℕ}
    (ℋ : Finset (Finset X)) (c : X → Fin q) (r : ℕ) (κ α K₀ M : ℝ) : Finset (Finset X) := by
  classical exact (rainbowEdges ℋ c).filter fun B ↦ ∀ t' : ℕ, 1 ≤ t' → t' ≤ r →
    (overlapCountRainbow ℋ c B t' : ℝ) ≤
      M * (4 : ℝ) ^ t' * (((q - t').descFactorial (r - t') : ℝ) / (q : ℝ) ^ (r - t')) *
        (if (t' : ℝ) ≤ α * (r : ℝ) then (K₀ / κ) ^ t' else (2 : ℝ) ^ r / κ ^ t') * (ℋ.card : ℝ)

/-- Definitional unfolding of `wellBehavedRainbowEdges`. -/
theorem wellBehavedRainbowEdges_def {X : Type*} [DecidableEq X] {q : ℕ}
    (ℋ : Finset (Finset X)) (c : X → Fin q) (r : ℕ) (κ α K₀ M : ℝ) :
    wellBehavedRainbowEdges ℋ c r κ α K₀ M = by
      classical exact (rainbowEdges ℋ c).filter fun B ↦ ∀ t' : ℕ, 1 ≤ t' → t' ≤ r →
        (overlapCountRainbow ℋ c B t' : ℝ) ≤
          M * (4 : ℝ) ^ t' * (((q - t').descFactorial (r - t') : ℝ) / (q : ℝ) ^ (r - t')) *
            (if (t' : ℝ) ≤ α * (r : ℝ) then (K₀ / κ) ^ t' else (2 : ℝ) ^ r / κ ^ t') *
            (ℋ.card : ℝ) := by rfl

/-- Membership characterization for `wellBehavedRainbowEdges`. -/
@[simp, grind =]
theorem mem_wellBehavedRainbowEdges_iff {X : Type*} [DecidableEq X] {q : ℕ}
    {ℋ : Finset (Finset X)} {c : X → Fin q} {r : ℕ} {κ α K₀ M : ℝ} {B : Finset X} :
    B ∈ wellBehavedRainbowEdges ℋ c r κ α K₀ M ↔
      B ∈ rainbowEdges ℋ c ∧ ∀ t' : ℕ, 1 ≤ t' → t' ≤ r → (overlapCountRainbow ℋ c B t' : ℝ) ≤
        M * (4 : ℝ) ^ t' * (((q - t').descFactorial (r - t') : ℝ) / (q : ℝ) ^ (r - t')) *
          (if (t' : ℝ) ≤ α * (r : ℝ) then (K₀ / κ) ^ t' else (2 : ℝ) ^ r / κ ^ t') *
          (ℋ.card : ℝ) := by
  classical rw [wellBehavedRainbowEdges_def]; simp

/-- `wellBehavedRainbowEdges ℋ c r κ α K₀ M` is a sub-hypergraph of `rainbowEdges ℋ c`. -/
theorem wellBehavedRainbowEdges_subset {X : Type*} [DecidableEq X] {q : ℕ}
    (ℋ : Finset (Finset X)) (c : X → Fin q) (r : ℕ) (κ α K₀ M : ℝ) :
    wellBehavedRainbowEdges ℋ c r κ α K₀ M ⊆ rainbowEdges ℋ c :=
  fun _ hB ↦ (mem_wellBehavedRainbowEdges_iff.mp hB).1

/-- Every `B ∈ wellBehavedRainbowEdges ℋ c r κ α K₀ M` has internal overlap counts bounded by
the Stage 1 Markov threshold for all `1 ≤ t' ≤ r`. -/
theorem overlapCount_wellBehavedRainbowEdges_le {X : Type*} [DecidableEq X] {q : ℕ}
    {ℋ : Finset (Finset X)} {c : X → Fin q} {r : ℕ} {κ α K₀ M : ℝ}
    {B : Finset X} (hB : B ∈ wellBehavedRainbowEdges ℋ c r κ α K₀ M)
    {t' : ℕ} (ht₁ : 1 ≤ t') (htr : t' ≤ r) :
    (overlapCount (wellBehavedRainbowEdges ℋ c r κ α K₀ M) B t' : ℝ) ≤
      M * (4 : ℝ) ^ t' * (((q - t').descFactorial (r - t') : ℝ) / (q : ℝ) ^ (r - t')) *
        (if (t' : ℝ) ≤ α * (r : ℝ) then (K₀ / κ) ^ t' else (2 : ℝ) ^ r / κ ^ t') * (ℋ.card : ℝ) :=
  (Nat.cast_le.mpr (card_le_card (filter_subset_filter _
    (wellBehavedRainbowEdges_subset ℋ c r κ α K₀ M)))).trans
    ((mem_wellBehavedRainbowEdges_iff.mp hB).2 t' ht₁ htr)
private lemma sum_Icc_quarter_pow_le_third (r : ℕ) : ∑ t' ∈ Icc 1 r, (4⁻¹ : ℝ) ^ t' ≤ 1 / 3 := by
  have hexact : ∑ t' ∈ Icc 1 r, (4⁻¹ : ℝ) ^ t' = (1 - (4⁻¹ : ℝ) ^ r) / 3 := by
    induction r with
    | zero => simp
    | succ n ih => rw [sum_Icc_succ_top (Nat.le_add_left 1 n), ih]; ring
  rw [hexact]; linarith [show (0 : ℝ) ≤ (4⁻¹ : ℝ) ^ r by positivity]
private lemma coloringMeasure_real_sdiff_wellBehaved_gt_le {X : Type*} [Fintype X] [DecidableEq X]
    {q r : ℕ} {ε κ α K₀ M : ℝ} (hε : 0 < ε) (hK₀ : 0 ≤ K₀) (hM : 32 / ε ≤ M)
    (hr : 1 ≤ r) (hrq : r ≤ q) {ℋ : Finset (Finset X)} (hsz : (ℋ : Set (Finset X)).Sized r)
    (hspread : ℋ.IsRSpread κ) (hp1 : ConditionP1 ℋ r κ α K₀) :
    (coloringMeasure X q).real
      {c | ((rainbowEdges ℋ c \ wellBehavedRainbowEdges ℋ c r κ α K₀ M).card : ℝ) >
        (1 / 4 : ℝ) * ((ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r))} ≤ ε / 4 := by
  classical
  have hq : 0 < q := lt_of_lt_of_le (by omega) hrq
  have := isProbabilityMeasure_coloringMeasure X hq
  obtain ⟨hκ, ⟨A₀, hA₀⟩, -⟩ := Finset.isRSpread_iff.mp hspread
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM
  let pR : ℝ := (q.descFactorial r : ℝ) / (q : ℝ) ^ r; let μZ : ℝ := (ℋ.card : ℝ) * pR
  have hpR_pos : 0 < pR := div_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hrq))
    (pow_pos (Nat.cast_pos.mpr hq) r)
  have hμZ_pos : 0 < μZ := mul_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨A₀, hA₀⟩)) hpR_pos
  let g (t' : ℕ) : ℝ := if (t' : ℝ) ≤ α * (r : ℝ) then (K₀ / κ) ^ t' else (2 : ℝ) ^ r / κ ^ t'
  let qFac (t' : ℕ) : ℝ := ((q - t').descFactorial (r - t') : ℝ) / (q : ℝ) ^ (r - t')
  let θ (t' : ℕ) : ℝ := M * (4 : ℝ) ^ t' * qFac t' * g t' * (ℋ.card : ℝ)
  have hg_nn (t' : ℕ) : 0 ≤ g t' := by
    dsimp only [g]; split_ifs
    · exact pow_nonneg (div_nonneg hK₀ hκ.le) t'
    · exact div_nonneg (by positivity) (pow_nonneg hκ.le t')
  have hqFac_nn (t' : ℕ) : 0 ≤ qFac t' :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  have hθ_nn (t' : ℕ) : 0 ≤ θ t' :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM_pos.le (by positivity)) (hqFac_nn t'))
      (hg_nn t')) (Nat.cast_nonneg _)
  let badFun (c : X → Fin q) : ℝ :=
    ((rainbowEdges ℋ c \ wellBehavedRainbowEdges ℋ c r κ α K₀ M).card : ℝ)
  let Φ (c : X → Fin q) : ℝ := ∑ t' ∈ Icc 1 r,
    (θ t')⁻¹ * ∑ B ∈ ℋ, if IsRainbow c B then (overlapCountRainbow ℋ c B t' : ℝ) else 0
  have hpointwise (c : X → Fin q) : badFun c ≤ Φ c := by
    let term (B : Finset X) (s : ℕ) : ℝ := (θ s)⁻¹ * (overlapCountRainbow ℋ c B s : ℝ)
    have hterm_nn (B : Finset X) (s : ℕ) : 0 ≤ term B s :=
      mul_nonneg (inv_nonneg.mpr (hθ_nn s)) (Nat.cast_nonneg _)
    have hbad_le : badFun c ≤ ∑ B ∈ rainbowEdges ℋ c \ wellBehavedRainbowEdges ℋ c r κ α K₀ M,
        ∑ s ∈ Icc 1 r, term B s := by
      rw [show badFun c = ∑ _B ∈ rainbowEdges ℋ c \ wellBehavedRainbowEdges ℋ c r κ α K₀ M,
        (1 : ℝ) by simp [badFun]]
      refine sum_le_sum fun B hB ↦ ?_; obtain ⟨hBrain, hBnot⟩ := mem_sdiff.mp hB
      have hnot_all : ¬ ∀ t' : ℕ, 1 ≤ t' → t' ≤ r → (overlapCountRainbow ℋ c B t' : ℝ) ≤ θ t' :=
        fun hall ↦ hBnot (mem_wellBehavedRainbowEdges_iff.mpr ⟨hBrain, hall⟩)
      push Not at hnot_all; obtain ⟨t', ht1, htr', hgt⟩ := hnot_all
      have hg_pos : 0 < g t' * (ℋ.card : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt (hθ_nn t') hgt)
        ((Nat.cast_le.mpr (overlapCountRainbow_le_overlapCount ℋ c B t')).trans
          (overlapCount_le_piecewise hspread hsz hp1 (mem_rainbowEdges_iff.mp hBrain).1 ht1))
      have hfac_pos : 0 < M * (4 : ℝ) ^ t' * qFac t' := mul_pos (mul_pos hM_pos (by positivity))
        (div_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (Nat.sub_le_sub_right hrq t')))
          (pow_pos (Nat.cast_pos.mpr hq) _))
      have hθ_pos : 0 < θ t' := by
        rw [show θ t' = (M * (4 : ℝ) ^ t' * qFac t') * (g t' * (ℋ.card : ℝ)) by
          dsimp only [θ]; ring]
        exact mul_pos hfac_pos hg_pos
      exact ((le_inv_mul_iff₀ hθ_pos).mpr (by linarith)).trans
        (single_le_sum (fun s _ ↦ hterm_nn B s) (mem_Icc.mpr ⟨ht1, htr'⟩))
    refine hbad_le.trans ((sum_le_sum_of_subset_of_nonneg sdiff_subset
      fun B _ _ ↦ sum_nonneg fun s _ ↦ hterm_nn B s).trans (le_of_eq ?_))
    rw [sum_comm]; refine sum_congr rfl fun t' _ ↦ ?_
    simp only [term, ← mul_sum]; rw [rainbowEdges_def, sum_filter]
  have hint_Φ : ∫ c, Φ c ∂(coloringMeasure X q) ≤ μZ / (3 * M) := by
    dsimp only [Φ]; rw [integral_coloringMeasure_sum]
    have hterm_int : ∀ t' ∈ Icc 1 r, ∫ c, ((θ t')⁻¹ * ∑ B ∈ ℋ,
          if IsRainbow c B then (overlapCountRainbow ℋ c B t' : ℝ) else 0) ∂(coloringMeasure X q) ≤
        μZ / M * (4⁻¹ : ℝ) ^ t' := fun t' ht' ↦ by
      by_cases hθ0 : θ t' = 0
      · simp only [hθ0, inv_zero, zero_mul, integral_zero]; positivity
      · have hθ_pos : 0 < θ t' := lt_of_le_of_ne (hθ_nn t') (Ne.symm hθ0)
        rw [integral_const_mul, integral_coloringMeasure_sum]
        have hB_eq : ∀ B ∈ ℋ, ∫ c, (if IsRainbow c B then (overlapCountRainbow ℋ c B t' : ℝ)
              else 0) ∂(coloringMeasure X q) = (overlapCount ℋ B t' : ℝ) * pR * qFac t' :=
          fun B hB ↦ integral_indicator_overlapCountRainbow hq hsz hB t'
        have hsum_B : ∑ B ∈ ℋ, ∫ c, (if IsRainbow c B then (overlapCountRainbow ℋ c B t' : ℝ)
              else 0) ∂(coloringMeasure X q) ≤ μZ * (qFac t' * g t' * (ℋ.card : ℝ)) := by
          rw [sum_congr rfl hB_eq]; refine (sum_le_sum fun B hB ↦ mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (overlapCount_le_piecewise hspread hsz hp1 hB
              (mem_Icc.mp ht').1) hpR_pos.le) (hqFac_nn t')).trans ?_
          simp only [sum_const, nsmul_eq_mul, μZ]; exact le_of_eq (by ring)
        have hθ_eq : θ t' = (M * (4 : ℝ) ^ t') * (qFac t' * g t' * (ℋ.card : ℝ)) := by
          dsimp only [θ]; ring
        have hb_ne : qFac t' * g t' * (ℋ.card : ℝ) ≠ 0 := right_ne_zero_of_mul (hθ_eq ▸ hθ0)
        have halg : ∀ (a b : ℝ), b ≠ 0 →
            ((M * (4 : ℝ) ^ t') * b)⁻¹ * (a * b) ≤ a / M * (4⁻¹ : ℝ) ^ t' := fun _ b hb ↦ by
          rw [inv_pow]; have hM_ne : M ≠ 0 := hM_pos.ne'; field_simp [hb, hM_ne]; exact le_rfl
        exact (mul_le_mul_of_nonneg_left hsum_B (inv_nonneg.mpr hθ_pos.le)).trans
          (hθ_eq ▸ halg μZ _ hb_ne)
    exact ((sum_le_sum hterm_int).trans (le_of_eq (mul_sum _ _ _).symm)).trans
      ((mul_le_mul_of_nonneg_left (sum_Icc_quarter_pow_le_third r) (by positivity)).trans
        (le_of_eq (by ring)))
  have hint_le : ∫ c, badFun c ∂(coloringMeasure X q) ≤ ∫ c, Φ c ∂(coloringMeasure X q) := by
    simp_rw [coloringMeasure_eq_uniformOn_univ, TauCeti.Probability.integral_uniformOn_univ,
      smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun c _ ↦ hpointwise c) (by positivity)
  have hquarter_pos : 0 < (1 / 4 : ℝ) * μZ := by positivity
  have hmeas_le : (coloringMeasure X q).real {c | badFun c > (1 / 4 : ℝ) * μZ} ≤
      (coloringMeasure X q).real {c | (1 / 4 : ℝ) * μZ ≤ badFun c} :=
    measureReal_mono fun _ (hc : badFun _ > _) ↦ le_of_lt hc
  have hchain : ((1 / 4 : ℝ) * μZ) *
      (coloringMeasure X q).real {c | badFun c > (1 / 4 : ℝ) * μZ} ≤ μZ / (3 * M) :=
    (mul_le_mul_of_nonneg_left hmeas_le hquarter_pos.le).trans ((mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) Integrable.of_finite
      ((1 / 4 : ℝ) * μZ)).trans (hint_le.trans hint_Φ))
  have hcancel : ∀ (u m0 : ℝ), 0 < u → 0 < m0 →
      (u / (3 * m0)) / ((1 / 4 : ℝ) * u) = 4 / (3 * m0) :=
    fun _ _ hu hm0 ↦ by have := hu.ne'; have := hm0.ne'; field_simp
  have h43M : (coloringMeasure X q).real {c | badFun c > (1 / 4 : ℝ) * μZ} ≤ 4 / (3 * M) :=
    ((le_div_iff₀' hquarter_pos).mpr hchain).trans (le_of_eq (hcancel μZ M hμZ_pos hM_pos))
  refine h43M.trans ((div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (by linarith : 3 * (32 / ε) ≤ 3 * M)).trans ?_)
  have h32_eq : 4 / (3 * (32 / ε)) = ε / 24 := by have := hε.ne'; field_simp; ring
  linarith

/-- Joint Stage 1 Chebyshev and Markov concentration for `M = ⌈32 / ε⌉₊`: with probability at
least `1 - ε / 2`, both `|ℋ*(c)|` lies within `1 / 4` of its expectation and `ℋ**(c)` has size
at least `(1 / 2) * |ℋ| * (q)_r / q^r`. -/
theorem coloringMeasure_real_card_wellBehaved_ge.{u} {ε α K₀ : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hK₀ : 0 ≤ K₀) :
    ∃ r₀ : ℕ, ∃ κ₀ : ℝ, 1 ≤ κ₀ ∧
      ∀ {X : Type u} [Fintype X] [DecidableEq X] {r q : ℕ} {κ : ℝ} {ℋ : Finset (Finset X)},
        r₀ ≤ r → κ₀ ≤ κ → r ≤ q → (ℋ : Set (Finset X)).Sized r → ℋ.IsRSpread κ →
        IsEdgeTransitive ℋ → ConditionP1 ℋ r κ α K₀ → (coloringMeasure X q).real
          {c | |((rainbowEdges ℋ c).card : ℝ) -
                (ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)| ≤
              (1 / 4 : ℝ) * ((ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)) ∧
            (1 / 2 : ℝ) * ((ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)) ≤
              ((wellBehavedRainbowEdges ℋ c r κ α K₀ (Nat.ceil (32 / ε) : ℝ)).card : ℝ)} ≥
          1 - ε / 2 := by
  obtain ⟨r₀, κ₀, hκ₀, hcheb⟩ := stageOne_chebyshev_concentration.{u} hε hα hK₀
  refine ⟨max 1 r₀, κ₀, hκ₀, fun {X} _ _ {r q κ ℋ} hr hκ hrq hsz hspread htrans hp1 ↦ ?_⟩
  have hr1 : 1 ≤ r := (le_max_left 1 r₀).trans hr; have hq : 0 < q := lt_of_lt_of_le (by omega) hrq
  have := isProbabilityMeasure_coloringMeasure X hq; let M : ℝ := (Nat.ceil (32 / ε) : ℝ)
  let μZ : ℝ := (ℋ.card : ℝ) * ((q.descFactorial r : ℝ) / (q : ℝ) ^ r)
  let E₁ : Set (X → Fin q) := {c | |((rainbowEdges ℋ c).card : ℝ) - μZ| > (1 / 4 : ℝ) * μZ}
  let E₂ : Set (X → Fin q) := {c |
    ((rainbowEdges ℋ c \ wellBehavedRainbowEdges ℋ c r κ α K₀ M).card : ℝ) > (1 / 4 : ℝ) * μZ}
  let G : Set (X → Fin q) := {c | |((rainbowEdges ℋ c).card : ℝ) - μZ| ≤ (1 / 4 : ℝ) * μZ ∧
    (1 / 2 : ℝ) * μZ ≤ ((wellBehavedRainbowEdges ℋ c r κ α K₀ M).card : ℝ)}
  have hE₁ : (coloringMeasure X q).real E₁ ≤ ε / 4 :=
    hcheb ((le_max_right 1 r₀).trans hr) hκ hrq hsz hspread htrans hp1
  have hE₂ : (coloringMeasure X q).real E₂ ≤ ε / 4 :=
    coloringMeasure_real_sdiff_wellBehaved_gt_le hε hK₀ (Nat.le_ceil (32 / ε))
      hr1 hrq hsz hspread hp1
  have hcompl_sub : Gᶜ ⊆ E₁ ∪ E₂ := fun c hc ↦ by
    by_cases hc1 : |((rainbowEdges ℋ c).card : ℝ) - μZ| ≤ (1 / 4 : ℝ) * μZ
    · right; change ((rainbowEdges ℋ c \ wellBehavedRainbowEdges ℋ c r κ α K₀ M).card : ℝ) >
        (1 / 4 : ℝ) * μZ
      have hc2 : ¬ (1 / 2 : ℝ) * μZ ≤ ((wellBehavedRainbowEdges ℋ c r κ α K₀ M).card : ℝ) :=
        fun h ↦ hc ⟨hc1, h⟩
      have hpart : ((rainbowEdges ℋ c \ wellBehavedRainbowEdges ℋ c r κ α K₀ M).card : ℝ) +
          ((wellBehavedRainbowEdges ℋ c r κ α K₀ M).card : ℝ) = ((rainbowEdges ℋ c).card : ℝ) := by
        exact_mod_cast card_sdiff_add_card_eq_card (wellBehavedRainbowEdges_subset ℋ c r κ α K₀ M)
      linarith [(abs_le.mp hc1).1]
    · exact Or.inl (lt_of_not_ge hc1)
  have hG_compl_le : (coloringMeasure X q).real Gᶜ ≤ ε / 2 :=
    (measureReal_mono hcompl_sub).trans ((measureReal_union_le E₁ E₂).trans (by linarith))
  have hsum := measureReal_add_measureReal_compl (μ := coloringMeasure X q) (s := G)
    MeasurableSet.of_discrete
  rw [probReal_univ] at hsum; linarith

end Papers.arxiv_2210_08534
