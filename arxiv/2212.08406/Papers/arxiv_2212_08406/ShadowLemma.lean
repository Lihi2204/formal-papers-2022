module

/- Source paper attribution (adapted work):
   Adapted from: Benjamin Gunby, Xiaoyu He, Bhargav Narayanan, and Sam Spiro,
   "Antichain Codes", arXiv:2212.08406v1 (2022-12-16), https://arxiv.org/abs/2212.08406v1.
   Copyright (c) 2022 the authors, licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2212_08406.Defs

/-!
# Antichain Codes: The Shadow Expansion Lemma

Formalization of Section 2 (`lines 168–258`) of Benjamin Gunby, Xiaoyu He, Bhargav Narayanan,
and Sam Spiro, *Antichain Codes* (`arXiv:2212.08406`,
`Temp_Antichains.tex`), establishing the long-range shadow
expansion inequality for a uniform family `S` and a disjoint uniform distance-`(2r + 1)` code
`A` in the upper half of the Boolean lattice:

1. **Quadruple sample space and triple binomial lower bound**: defines
   `Papers.«arxiv-2212.08406».quadSampleSpace r A` of quadruples `(a, b, b', c)` with `a ∈ A`,
   disjoint `r`-subsets `b, b' ⊆ a`, and an `r`-subset `c ⊆ aᶜ`, computes its exact cardinality,
   and proves the lower bound on
   `((k - r).choose r : ℝ) * ((k - 2 * r).choose r : ℝ) * ((n - k + r).choose r : ℝ)`.
2. **Probabilistic concentration claims**: under the negation of the target shadow expansion bound,
   shows that `symmDiff a b ∉ ∂^[2 * r] S` holds with probability strictly less than `1 / 4`
   (`Papers.«arxiv-2212.08406».shadow_claim_down`) and `symmDiff a (b ∪ b' ∪ c) ∈ ∂^[2 * r] S`
   holds with probability strictly less than `1 / 8`
   (`Papers.«arxiv-2212.08406».shadow_claim_up_down_down`).
3. **Edge expansion and double-counting proof**: deduces a distance-`2r` edge-expansion lower
   bound across `∂^[2 * r] S` in layer `k - 2 * r`
   (`Papers.«arxiv-2212.08406».shadow_claim_edge_expansion`), derives the shadow expansion lemma
   (`Papers.«arxiv-2212.08406».shadow_expansion_lemma`) by double counting `r`-extensions from
   layer `k - 3 * r` to `k - 2 * r`, and gives a concrete non-vacuity witness on `Fin 12`.

## Main declarations

* `Papers.«arxiv-2212.08406».quadSampleSpace`,
  `Papers.«arxiv-2212.08406».quadSampleSpace_def`,
  `Papers.«arxiv-2212.08406».mem_quadSampleSpace`,
  `Papers.«arxiv-2212.08406».card_quadSampleSpace_eq`,
  `Papers.«arxiv-2212.08406».card_quadSampleSpace`.
* `Papers.«arxiv-2212.08406».binomial_triple_lower_bound`.
* `Papers.«arxiv-2212.08406».shadow_claim_down_card`,
  `Papers.«arxiv-2212.08406».shadow_claim_down`.
* `Papers.«arxiv-2212.08406».shadow_claim_up_down_down_card`,
  `Papers.«arxiv-2212.08406».shadow_claim_up_down_down`.
* `Papers.«arxiv-2212.08406».shadow_claim_edge_expansion`.
* `Papers.«arxiv-2212.08406».shadow_expansion_lemma`.
* `Papers.«arxiv-2212.08406».shadow_expansion_witness_fin_twelve`.

## Source correspondence

From `Temp_Antichains.tex` (`arXiv:2212.08406`, Section 2,
lines 168–258):

* Eq. `\eqref{eq:binomial}` (`line 214`):
  `Papers.«arxiv-2212.08406».binomial_triple_lower_bound`.
* Claim 2.2 (`\label{Nclaim:down}`, `lines 180–193`):
  `Papers.«arxiv-2212.08406».shadow_claim_down_card`,
  `Papers.«arxiv-2212.08406».shadow_claim_down`.
* Claim 2.3 (`\label{Nclaim:up-down-down}`, `lines 196–221`):
  `Papers.«arxiv-2212.08406».shadow_claim_up_down_down_card`,
  `Papers.«arxiv-2212.08406».shadow_claim_up_down_down`.
* Claim 2.4 (`lines 224–239`): `Papers.«arxiv-2212.08406».shadow_claim_edge_expansion`.
* Lemma 2.1 (`\label{lem:shadow}`, `lines 168–258`):
  `Papers.«arxiv-2212.08406».shadow_expansion_lemma`,
  `Papers.«arxiv-2212.08406».shadow_expansion_witness_fin_twelve`.

## Formalization notes

Minor typographical discrepancies in Section 2 proofs (`Temp_Antichains.tex`): line 188 refers to
a distance-`(2r + 2)` code where the standing hypothesis `IsDistCode (2 * r + 1) A` already
suffices, line 236 prints `{k - r \choose d}` and `\binom{n - k - r}{r}` in place of
`{k - r \choose r}` and `\binom{n - k + r}{r}`, and line 253 writes strict `<` where equality
holds at `S = ∅`.
-/

public section

namespace Papers.arxiv_2212_08406

open Finset
open scoped FinsetFamily ENNReal

/-! ### 1. Quadruple sample space and triple binomial lower bound -/

section QuadSampleSpace

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The finite sample space of quadruples `(a, b, b', c)` with `a ∈ A`, disjoint `r`-subsets
`b, b' ⊆ a`, and an `r`-subset `c ⊆ aᶜ`. -/
def quadSampleSpace (r : ℕ) (A : Finset (Finset α)) :
    Finset (Finset α × Finset α × Finset α × Finset α) :=
  A.biUnion fun a ↦
    (a.powersetCard r).biUnion fun b ↦
      ((a \ b).powersetCard r).biUnion fun b' ↦
        (aᶜ.powersetCard r).image fun c ↦ (a, b, b', c)

/-- Definitional unfolding of `Papers.«arxiv-2212.08406».quadSampleSpace`. -/
theorem quadSampleSpace_def (r : ℕ) (A : Finset (Finset α)) :
    quadSampleSpace r A =
      A.biUnion fun a ↦
        (a.powersetCard r).biUnion fun b ↦
          ((a \ b).powersetCard r).biUnion fun b' ↦
            (aᶜ.powersetCard r).image fun c ↦ (a, b, b', c) := by
  unfold quadSampleSpace
  rfl

/-- Elementwise membership characterization of `Papers.«arxiv-2212.08406».quadSampleSpace`. -/
@[simp, grind =]
theorem mem_quadSampleSpace {r : ℕ} {A : Finset (Finset α)}
    {q : Finset α × Finset α × Finset α × Finset α} :
    q ∈ quadSampleSpace r A ↔
      q.1 ∈ A ∧ q.2.1 ⊆ q.1 ∧ #q.2.1 = r ∧
        q.2.2.1 ⊆ q.1 ∧ Disjoint q.2.1 q.2.2.1 ∧ #q.2.2.1 = r ∧
        Disjoint q.1 q.2.2.2 ∧ #q.2.2.2 = r := by
  simp only [quadSampleSpace, mem_biUnion, mem_image, mem_powersetCard, subset_sdiff,
    subset_compl_iff_disjoint_left, Prod.ext_iff]
  constructor
  · rintro ⟨a, ha, b, ⟨hba, hbr⟩, b', ⟨⟨hb'a, hb'disj⟩, hb'r⟩, c, ⟨hcdisj, hcr⟩,
      rfl, rfl, rfl, rfl⟩
    exact ⟨ha, hba, hbr, hb'a, hb'disj.symm, hb'r, hcdisj, hcr⟩
  · rintro ⟨ha, hba, hbr, hb'a, hb'disj, hb'r, hcdisj, hcr⟩
    exact ⟨q.1, ha, q.2.1, ⟨hba, hbr⟩, q.2.2.1, ⟨⟨hb'a, hb'disj.symm⟩, hb'r⟩,
      q.2.2.2, ⟨hcdisj, hcr⟩, rfl, rfl, rfl, rfl⟩

/-- Exact cardinality of `Papers.«arxiv-2212.08406».quadSampleSpace r A` for a uniform family
`A ⊆ powersetCard (k - r) univ`. -/
theorem card_quadSampleSpace_eq {r k : ℕ} {A : Finset (Finset α)}
    (hA : A ⊆ powersetCard (k - r) univ) :
    #(quadSampleSpace r A) =
      #A * (k - r).choose r * (k - 2 * r).choose r * (Fintype.card α - (k - r)).choose r := by
  have hmaps : ∀ q ∈ quadSampleSpace r A, q.1 ∈ A := fun q hq ↦ (mem_quadSampleSpace.mp hq).1
  rw [card_eq_sum_card_fiberwise hmaps]
  calc
    ∑ a ∈ A, #{q ∈ quadSampleSpace r A | q.1 = a}
        = ∑ _a ∈ A, (k - r).choose r * (k - 2 * r).choose r *
            (Fintype.card α - (k - r)).choose r := by
          refine sum_congr rfl fun a ha ↦ ?_
          have ha_card : #a = k - r := (mem_powersetCard.mp (hA ha)).2
          have hbij : #{q ∈ quadSampleSpace r A | q.1 = a} =
              #((a.powersetCard r).sigma fun b ↦
                ((a \ b).powersetCard r) ×ˢ (aᶜ.powersetCard r)) := by
            refine card_bij (fun q _ ↦ ⟨q.2.1, (q.2.2.1, q.2.2.2)⟩) ?_ ?_ ?_
            · intro q hq
              rw [mem_filter, mem_quadSampleSpace] at hq
              rcases hq with ⟨⟨_, hba, hbr, hb'a, hbb', hb'r, hac, hcr⟩, rfl⟩
              simp only [mem_sigma, mem_product, mem_powersetCard, subset_sdiff,
                subset_compl_iff_disjoint_left]
              exact ⟨⟨hba, hbr⟩, ⟨⟨hb'a, hbb'.symm⟩, hb'r⟩, ⟨hac, hcr⟩⟩
            · intro q₁ hq₁ q₂ hq₂ heq
              rw [mem_filter] at hq₁ hq₂
              simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at heq
              exact Prod.ext (hq₁.2.trans hq₂.2.symm) (Prod.ext heq.1 (Prod.ext heq.2.1 heq.2.2))
            · rintro ⟨b, ⟨b', c⟩⟩ hmem
              simp only [mem_sigma, mem_product, mem_powersetCard, subset_sdiff,
                subset_compl_iff_disjoint_left] at hmem
              rcases hmem with ⟨⟨hba, hbr⟩, ⟨⟨hb'a, hb'b⟩, hb'r⟩, ⟨hca, hcr⟩⟩
              refine ⟨(a, b, b', c), mem_filter.mpr ⟨mem_quadSampleSpace.mpr
                ⟨ha, hba, hbr, hb'a, hb'b.symm, hb'r, hca, hcr⟩, rfl⟩, rfl⟩
          rw [hbij, card_sigma]
          calc
            ∑ b ∈ a.powersetCard r, #(((a \ b).powersetCard r) ×ˢ (aᶜ.powersetCard r))
                = ∑ _b ∈ a.powersetCard r,
                    (k - 2 * r).choose r * (Fintype.card α - (k - r)).choose r := by
                  refine sum_congr rfl fun b hb ↦ ?_
                  rw [card_product, card_powersetCard, card_powersetCard,
                    card_sdiff_of_subset (mem_powersetCard.mp hb).1, card_compl, ha_card,
                    (mem_powersetCard.mp hb).2, Nat.sub_sub, two_mul]
            _ = (k - r).choose r * (k - 2 * r).choose r *
                  (Fintype.card α - (k - r)).choose r := by
                rw [sum_const, smul_eq_mul, card_powersetCard, ha_card, mul_assoc]
    _ = #A * (k - r).choose r * (k - 2 * r).choose r * (Fintype.card α - (k - r)).choose r := by
          rw [sum_const, smul_eq_mul]; ring

/-- Exact cardinality of `Papers.«arxiv-2212.08406».quadSampleSpace r A` written with
`Fintype.card α - k + r`, under `r ≤ k` and `k ≤ Fintype.card α`. -/
theorem card_quadSampleSpace {r k : ℕ} {A : Finset (Finset α)}
    (hA : A ⊆ powersetCard (k - r) univ) (hr : r ≤ k) (hk : k ≤ Fintype.card α) :
    #(quadSampleSpace r A) =
      #A * (k - r).choose r * (k - 2 * r).choose r * (Fintype.card α - k + r).choose r := by
  rw [card_quadSampleSpace_eq hA, show Fintype.card α - (k - r) = Fintype.card α - k + r by omega]

end QuadSampleSpace

section ParameterBounds

private lemma nat_bounds_of_shadow_hyps {r k n : ℕ} (hr : 1 ≤ r) (hnr : 8 * r ≤ n)
    (hk_lo : (n : ℝ) / 2 + 3 * r ≤ k) (hk_hi : (k : ℝ) ≤ 3 * n / 4) :
    n + 6 * r ≤ 2 * k ∧ 4 * k ≤ 3 * n ∧ 7 * r ≤ k ∧ k ≤ n ∧
      n - k + 3 * r ≤ n / 2 ∧ n / 2 ≤ k - 2 * r ∧ n - k + 2 * r ≤ k - 2 * r ∧
      4 * r ≤ n / 2 := by
  have hk_lo_nat : n + 6 * r ≤ 2 * k := by exact_mod_cast (by linarith : (n : ℝ) + 6 * r ≤ 2 * k)
  have hk_hi_nat : 4 * k ≤ 3 * n := by exact_mod_cast (by linarith : 4 * (k : ℝ) ≤ 3 * n)
  refine ⟨hk_lo_nat, hk_hi_nat, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private lemma cast_div_two_le (n : ℕ) : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
  have hreal : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
  linarith

private lemma real_two_r_pow_three (r : ℕ) :
    (2 * (r : ℝ)) ^ (3 * r) = (8 : ℝ) ^ r * (r : ℝ) ^ (3 * r) := by
  rw [mul_pow, show (2 : ℝ) ^ (3 * r) = (8 : ℝ) ^ r by rw [pow_mul]; norm_num]

private lemma real_pow_two_add_one (x : ℝ) (r : ℕ) : x ^ (2 * r) * x ^ r = x ^ (3 * r) := by
  rw [← pow_add, show 2 * r + r = 3 * r by ring]

private lemma cast_le_choose_mul_sub {a b c d k₁ k₂ mid : ℕ}
    (h : a + k₂.choose d * b ≤ k₁.choose d * c) (h1 : k₁ ≤ mid) (h2 : mid ≤ k₂) :
    (a : ℝ) ≤ (mid.choose d : ℝ) * ((c : ℝ) - (b : ℝ)) := by
  have hm1 := Nat.mul_le_mul_right b (Nat.choose_le_choose d h2)
  have hm2 := Nat.mul_le_mul_right c (Nat.choose_le_choose d h1)
  have hr : (a : ℝ) + (mid.choose d : ℝ) * (b : ℝ) ≤ (mid.choose d : ℝ) * (c : ℝ) := by
    exact_mod_cast (by omega : a + mid.choose d * b ≤ mid.choose d * c)
  linarith

/-- Triple binomial lower bound: when `1 ≤ r`, `8 * r ≤ n`, `n / 2 + 3 * r ≤ k ≤ 3 * n / 4`,
the product `(k - r).choose r * (k - 2 * r).choose r * (n - k + r).choose r` is at least
`n ^ (3 * r) / (16 ^ r * r ^ (3 * r))`. -/
theorem binomial_triple_lower_bound {r k n : ℕ} (hr : 1 ≤ r) (hnr : 8 * r ≤ n)
    (hk_lo : (n : ℝ) / 2 + 3 * r ≤ k) (hk_hi : (k : ℝ) ≤ 3 * n / 4) :
    (n : ℝ) ^ (3 * r) / ((16 : ℝ) ^ r * (r : ℝ) ^ (3 * r)) ≤
      ((k - r).choose r : ℝ) * ((k - 2 * r).choose r : ℝ) * ((n - k + r).choose r : ℝ) := by
  obtain ⟨_, _, h7r, hkn, _, _, _, _⟩ := nat_bounds_of_shadow_hyps hr hnr hk_lo hk_hi
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hb1 : (n : ℝ) / (2 * r) ≤ ((k - r : ℕ) : ℝ) / r := by
    rw [Nat.cast_sub (by omega), div_le_div_iff₀ (by positivity) hr_pos]; nlinarith
  have hb2 : (n : ℝ) / (2 * r) ≤ ((k - 2 * r : ℕ) : ℝ) / r := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat,
      div_le_div_iff₀ (by positivity) hr_pos]; nlinarith
  have hb3 : (n : ℝ) / (4 * r) ≤ ((n - k + r : ℕ) : ℝ) / r := by
    rw [Nat.cast_add, Nat.cast_sub hkn, div_le_div_iff₀ (by positivity) hr_pos]; nlinarith
  have hp1 : ((n : ℝ) / (2 * r)) ^ r ≤ ((k - r).choose r : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hb1 r).trans (pow_div_le_choose hr (by omega))
  have hp2 : ((n : ℝ) / (2 * r)) ^ r ≤ ((k - 2 * r).choose r : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hb2 r).trans (pow_div_le_choose hr (by omega))
  have hp3 : ((n : ℝ) / (4 * r)) ^ r ≤ ((n - k + r).choose r : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hb3 r).trans (pow_div_le_choose hr (by omega))
  have hprod :
      ((n : ℝ) / (2 * r)) ^ r * ((n : ℝ) / (2 * r)) ^ r * ((n : ℝ) / (4 * r)) ^ r ≤
        ((k - r).choose r : ℝ) * ((k - 2 * r).choose r : ℝ) * ((n - k + r).choose r : ℝ) := by
    gcongr
  refine le_trans ?_ hprod
  have hpow_n : (n : ℝ) ^ (3 * r) = (n : ℝ) ^ r * (n : ℝ) ^ r * (n : ℝ) ^ r := by
    rw [← pow_add, ← pow_add, show r + r + r = 3 * r by ring]
  have hpow_r : (r : ℝ) ^ (3 * r) = (r : ℝ) ^ r * (r : ℝ) ^ r * (r : ℝ) ^ r := by
    rw [← pow_add, ← pow_add, show r + r + r = 3 * r by ring]
  have hpow_16 : (16 : ℝ) ^ r = (2 : ℝ) ^ r * (2 : ℝ) ^ r * (4 : ℝ) ^ r := by
    rw [← mul_pow, ← mul_pow]; norm_num
  have heq :
      (n : ℝ) ^ (3 * r) / ((16 : ℝ) ^ r * (r : ℝ) ^ (3 * r)) =
        ((n : ℝ) / (2 * r)) ^ r * ((n : ℝ) / (2 * r)) ^ r * ((n : ℝ) / (4 * r)) ^ r := by
    simp only [div_pow, mul_pow]
    rw [hpow_n, hpow_r, hpow_16]
    field_simp
  exact heq.le

end ParameterBounds

/-! ### 2. Downward and up-down-down concentration claims -/

section Helpers

private lemma uniformOn_top_lt_inv_iff {Ω : Type*} {s : Finset Ω} {P : Ω → Prop}
    [DecidablePred P] {d : ℕ} (hd : 0 < d) (hne : s.Nonempty) :
    @ProbabilityTheory.uniformOn _ ⊤ (s : Set Ω) {q | P q} < (1 / (d : ℝ≥0∞)) ↔
      #{q ∈ s | P q} * d < #s := by
  classical
  have hm_s : @MeasurableSet Ω ⊤ (s : Set Ω) := MeasurableSpace.measurableSet_top
  have hm_f : @MeasurableSet Ω ⊤ ((s.filter P : Finset Ω) : Set Ω) :=
    MeasurableSpace.measurableSet_top
  have hinter : (s : Set Ω) ∩ {q | P q} = ((s.filter P : Finset Ω) : Set Ω) := by
    ext q; simp
  have hunif :
      @ProbabilityTheory.uniformOn Ω ⊤ (s : Set Ω) {q | P q} =
        (#(s.filter P) : ℝ≥0∞) / (#s : ℝ≥0∞) := by
    dsimp only [ProbabilityTheory.uniformOn]
    rw [@ProbabilityTheory.cond_apply Ω ⊤ (s : Set Ω) hm_s (@MeasureTheory.Measure.count Ω ⊤)
        {q | P q}, hinter, @MeasureTheory.Measure.count_apply_finset' Ω ⊤ s hm_s,
      @MeasureTheory.Measure.count_apply_finset' Ω ⊤ (s.filter P) hm_f,
      div_eq_mul_inv, mul_comm]
  have hs0 : (#s : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hne).ne'
  have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [hunif, ENNReal.div_lt_iff (Or.inl hs0) (Or.inl (ENNReal.natCast_ne_top _)),
    one_div, ← ENNReal.div_eq_inv_mul,
    ENNReal.lt_div_iff_mul_lt (Or.inl hd0) (Or.inl (ENNReal.natCast_ne_top _)), ← Nat.cast_mul]
  exact Nat.cast_lt

private lemma card_quadSampleSpace_pos {α : Type*} [Fintype α] [DecidableEq α] {r k : ℕ}
    {A : Finset (Finset α)} (hr : 1 ≤ r) (hnr : 8 * r ≤ Fintype.card α)
    (hk_lo : (Fintype.card α : ℝ) / 2 + 3 * r ≤ k) (hk_hi : (k : ℝ) ≤ 3 * Fintype.card α / 4)
    (hA : A ⊆ powersetCard (k - r) univ) (hne : A.Nonempty) :
    0 < #(quadSampleSpace r A) := by
  obtain ⟨_, _, h7r, hkn, _, _, _, _⟩ := nat_bounds_of_shadow_hyps hr hnr hk_lo hk_hi
  rw [card_quadSampleSpace hA (by omega) hkn]
  have hc1 : 0 < (k - r).choose r := Nat.choose_pos (by omega)
  have hc2 : 0 < (k - 2 * r).choose r := Nat.choose_pos (by omega)
  have hc3 : 0 < (Fintype.card α - k + r).choose r := Nat.choose_pos (by omega)
  have hApos : 0 < #A := card_pos.mpr hne
  positivity

private lemma card_quadSampleSpace_lb {α : Type*} [Fintype α] [DecidableEq α] {r k : ℕ}
    {A : Finset (Finset α)} (hr : 1 ≤ r) (hnr : 8 * r ≤ Fintype.card α)
    (hk_lo : (Fintype.card α : ℝ) / 2 + 3 * r ≤ k) (hk_hi : (k : ℝ) ≤ 3 * Fintype.card α / 4)
    (hA : A ⊆ powersetCard (k - r) univ) :
    (Fintype.card α : ℝ) ^ (3 * r) * (#A : ℝ) / ((16 : ℝ) ^ r * (r : ℝ) ^ (3 * r)) ≤
      (#(quadSampleSpace r A) : ℝ) := by
  obtain ⟨_, _, h7r, hkn, _, _, _, _⟩ := nat_bounds_of_shadow_hyps hr hnr hk_lo hk_hi
  rw [card_quadSampleSpace hA (by omega) hkn, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  have hmul := mul_le_mul_of_nonneg_left
    (binomial_triple_lower_bound hr hnr hk_lo hk_hi) (Nat.cast_nonneg #A)
  refine le_trans ?_ (hmul.trans_eq (by ring))
  rw [mul_div_assoc', mul_comm (#A : ℝ)]

private lemma local_lym_shadow_bounds {α : Type*} [Fintype α] [DecidableEq α] {r k : ℕ}
    (hr : 1 ≤ r) (hnr : 8 * r ≤ Fintype.card α)
    (hk_lo : (Fintype.card α : ℝ) / 2 + 3 * r ≤ k) (hk_hi : (k : ℝ) ≤ 3 * Fintype.card α / 4)
    {S A : Finset (Finset α)} (hS : S ⊆ powersetCard k univ)
    (hA : A ⊆ powersetCard (k - r) univ \ ∂^[r] S) :
    #S ≤ #(∂^[2 * r] S) ∧ #(∂^[2 * r] S) ≤ #(∂^[3 * r] S) ∧
      #(∂^[2 * r] S ∪ ∂^[r] A) ≤ #(∂^[3 * r] S ∪ ∂^[2 * r] A) := by
  obtain ⟨hk_lo_nat, _, h7r, _, _, _, _, _⟩ := nat_bounds_of_shadow_hyps hr hnr hk_lo hk_hi
  have hS_2r : #S ≤ #(∂^[2 * r] S) :=
    card_le_card_shadow_iterate_of_half_le hS (Or.inr (by omega))
  have hS_2r_sub : ∂^[2 * r] S ⊆ powersetCard (k - 2 * r) univ :=
    shadow_iterate_subset_powersetCard hS
  have hS_3r : #(∂^[2 * r] S) ≤ #(∂^[3 * r] S) := by
    have hstep := card_le_card_shadow_iterate_of_half_le (j := r) hS_2r_sub (Or.inr (by omega))
    rwa [← shadow_iterate_add, show r + 2 * r = 3 * r by ring] at hstep
  have hA_r_sub : ∂^[r] A ⊆ powersetCard (k - 2 * r) univ := by
    simpa only [Nat.sub_sub, two_mul] using
      shadow_iterate_subset_powersetCard (r := r) (hA.trans sdiff_subset)
  have hU_le : #(∂^[2 * r] S ∪ ∂^[r] A) ≤ #(∂^[3 * r] S ∪ ∂^[2 * r] A) := by
    have hstep := card_le_card_shadow_iterate_of_half_le (j := r)
      (union_subset hS_2r_sub hA_r_sub) (Or.inr (by omega))
    rw [shadow_iterate_union, ← shadow_iterate_add, ← shadow_iterate_add,
      show r + 2 * r = 3 * r by ring, show r + r = 2 * r by ring] at hstep
    exact hstep
  exact ⟨hS_2r, hS_3r, hU_le⟩

private lemma nonempty_of_shadow_lt {α : Type*} [Fintype α] [DecidableEq α] {r k : ℕ}
    (hr : 1 ≤ r) (hnr : 8 * r ≤ Fintype.card α)
    (hk_lo : (Fintype.card α : ℝ) / 2 + 3 * r ≤ k) (hk_hi : (k : ℝ) ≤ 3 * Fintype.card α / 4)
    {S A : Finset (Finset α)} (hS : S ⊆ powersetCard k univ)
    (hlt : (#(∂^[3 * r] S ∪ ∂^[2 * r] A) : ℝ) <
      (#S : ℝ) + (Fintype.card α : ℝ) ^ r * (#A : ℝ) / (4 * (2 * r : ℝ) ^ (3 * r))) :
    A.Nonempty := by
  obtain ⟨hk_lo_nat, _, _, _, _, _, _, _⟩ := nat_bounds_of_shadow_hyps hr hnr hk_lo hk_hi
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp only [card_empty, Nat.cast_zero, mul_zero, zero_div, add_zero, shadow_iterate_empty,
      union_empty] at hlt
    have hle : (#S : ℝ) ≤ (#(∂^[3 * r] S) : ℝ) := by
      exact_mod_cast card_le_card_shadow_iterate_of_half_le (j := 3 * r) hS (Or.inr (by omega))
    linarith
  · exact hne

private lemma symmDiff_sdiff_eq {α : Type*} [DecidableEq α] {a b : Finset α} (hb : b ⊆ a) :
    symmDiff a b = a \ b := by
  ext x
  simp only [mem_symmDiff, mem_sdiff]
  exact ⟨fun h ↦ h.elim id fun ⟨hxb, hxa⟩ ↦ False.elim (hxa (hb hxb)), fun h ↦ Or.inl h⟩

private lemma symmDiff_disjoint_eq {α : Type*} [DecidableEq α] {a c : Finset α}
    (hac : Disjoint a c) : symmDiff a c = a ∪ c := by
  ext x
  simp only [mem_symmDiff, mem_union]
  constructor
  · rintro (⟨hxa, _⟩ | ⟨hxc, _⟩)
    · exact Or.inl hxa
    · exact Or.inr hxc
  · rintro (hxa | hxc)
    · exact Or.inl ⟨hxa, Finset.disjoint_left.mp hac hxa⟩
    · exact Or.inr ⟨hxc, Finset.disjoint_right.mp hac hxc⟩

private lemma symmDiff_triple_eq {α : Type*} [DecidableEq α] {a b b' c : Finset α}
    (hb : b ⊆ a) (hb' : b' ⊆ a) (hac : Disjoint a c) :
    symmDiff a (b ∪ b' ∪ c) = (a ∪ c) \ (b ∪ b') := by
  ext x
  simp only [mem_symmDiff, mem_sdiff, mem_union]
  constructor
  · rintro (⟨hxa, hnot⟩ | ⟨hmem, hna⟩)
    · exact ⟨Or.inl hxa, fun h ↦ hnot (Or.inl h)⟩
    · rcases hmem with (hxb | hxb') | hxc
      · exact False.elim (hna (hb hxb))
      · exact False.elim (hna (hb' hxb'))
      · exact ⟨Or.inr hxc, fun h ↦ h.elim (fun hb_x ↦ Finset.disjoint_left.mp hac (hb hb_x) hxc)
          (fun hb'_x ↦ Finset.disjoint_left.mp hac (hb' hb'_x) hxc)⟩
  · rintro ⟨hxa | hxc, hnot⟩
    · exact Or.inl ⟨hxa, fun h ↦ h.elim hnot (Finset.disjoint_left.mp hac hxa)⟩
    · exact Or.inr ⟨Or.inr hxc, Finset.disjoint_right.mp hac hxc⟩

private lemma sdiff_symmDiff_triple_eq {α : Type*} [DecidableEq α] {a b b' c : Finset α}
    (hb : b ⊆ a) (hb' : b' ⊆ a) (hbb' : Disjoint b b') (hac : Disjoint a c) :
    (a \ b) \ ((a ∪ c) \ (b ∪ b')) = b' ∧ ((a ∪ c) \ (b ∪ b')) \ (a \ b) = c := by
  constructor
  · ext x
    simp only [mem_sdiff, mem_union, not_and, not_or]
    constructor
    · rintro ⟨⟨hxa, hxb⟩, hnot⟩
      by_contra hxb'
      exact (hnot (Or.inl hxa)) hxb hxb'
    · intro hxb'
      exact ⟨⟨hb' hxb', Finset.disjoint_right.mp hbb' hxb'⟩, fun _ _ hnot ↦ hnot hxb'⟩
  · ext x
    simp only [mem_sdiff, mem_union, not_and, not_or]
    constructor
    · rintro ⟨⟨hxa | hxc, hnot⟩, hna⟩
      · exact False.elim (hna hxa hnot.1)
      · exact hxc
    · intro hxc
      have hna : x ∉ a := Finset.disjoint_right.mp hac hxc
      exact ⟨⟨Or.inr hxc, fun hxb ↦ hna (hb hxb), fun hxb' ↦ hna (hb' hxb')⟩,
        fun hxa _ ↦ hna hxa⟩

private lemma card_powersetCard_pair_sup {α : Type*} [Fintype α] [DecidableEq α]
    (U : Finset (Finset α)) {m d : ℕ} (hU : U ⊆ powersetCard m univ)
    (hdm : d ≤ m) (hm : m ≤ Fintype.card α) :
    #{p ∈ powersetCard m (univ : Finset α) ×ˢ ∂^[d] U | p.2 ⊆ p.1} =
      (Fintype.card α - m + d).choose d * #(∂^[d] U) := by
  have hmaps : ∀ p ∈ {p ∈ powersetCard m (univ : Finset α) ×ˢ ∂^[d] U | p.2 ⊆ p.1},
      p.2 ∈ ∂^[d] U := fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).2
  rw [card_eq_sum_card_fiberwise hmaps]
  have hUd : ∂^[d] U ⊆ powersetCard (m - d) univ := shadow_iterate_subset_powersetCard hU
  calc
    ∑ y ∈ ∂^[d] U,
        #{p ∈ {p ∈ powersetCard m (univ : Finset α) ×ˢ ∂^[d] U | p.2 ⊆ p.1} | p.2 = y}
        = ∑ _y ∈ ∂^[d] U, (Fintype.card α - m + d).choose d := by
          refine sum_congr rfl fun y hy ↦ ?_
          have hy_card : #y = m - d := (mem_powersetCard.mp (hUd hy)).2
          have hbij :
              #{p ∈ {p ∈ powersetCard m (univ : Finset α) ×ˢ ∂^[d] U | p.2 ⊆ p.1} | p.2 = y} =
                #(yᶜ.powersetCard d) := by
            refine card_bij (fun p _ ↦ p.1 \ y) ?_ ?_ ?_
            · intro p hp
              simp only [mem_filter, mem_product, mem_powersetCard] at hp
              rcases hp with ⟨⟨⟨⟨_, hx_card⟩, _⟩, hy'x⟩, hpy⟩
              refine mem_powersetCard.mpr ⟨subset_compl_iff_disjoint_left.mpr
                disjoint_sdiff_self_right, ?_⟩
              have hsub_card := card_sdiff_add_card_eq_card hy'x
              rw [hpy] at hsub_card
              omega
            · intro p₁ hp₁ p₂ hp₂ heq
              simp only [mem_filter, mem_product] at hp₁ hp₂
              rcases hp₁ with ⟨⟨_, hy₁x₁⟩, hpy₁⟩
              rcases hp₂ with ⟨⟨_, hy₂x₂⟩, hpy₂⟩
              rw [hpy₁] at hy₁x₁
              rw [hpy₂] at hy₂x₂
              refine Prod.ext ?_ (hpy₁.trans hpy₂.symm)
              rw [← union_sdiff_of_subset hy₁x₁, ← union_sdiff_of_subset hy₂x₂, heq]
            · intro u hu
              rw [mem_powersetCard, subset_compl_iff_disjoint_left] at hu
              refine ⟨(y ∪ u, y), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
                ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, hy⟩, subset_union_left⟩, rfl⟩,
                union_sdiff_cancel_left hu.1⟩
              rw [card_union_of_disjoint hu.1, hy_card, hu.2]
              omega
          rw [hbij, card_powersetCard, card_compl, hy_card,
            show Fintype.card α - (m - d) = Fintype.card α - m + d by omega]
    _ = (Fintype.card α - m + d).choose d * #(∂^[d] U) := by
          rw [sum_const, smul_eq_mul, mul_comm]

private lemma card_powersetCard_pair_sub {α : Type*} [Fintype α] [DecidableEq α]
    (U : Finset (Finset α)) {m d : ℕ} (hU : U ⊆ powersetCard m univ) (hdm : d ≤ m) :
    #{p ∈ U ×ˢ ∂^[d] U | p.2 ⊆ p.1} = m.choose d * #U := by
  have hmaps : ∀ p ∈ {p ∈ U ×ˢ ∂^[d] U | p.2 ⊆ p.1}, p.1 ∈ U :=
    fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).1
  rw [card_eq_sum_card_fiberwise hmaps]
  calc
    ∑ x ∈ U, #{p ∈ {p ∈ U ×ˢ ∂^[d] U | p.2 ⊆ p.1} | p.1 = x}
        = ∑ _x ∈ U, m.choose d := by
          refine sum_congr rfl fun x hx ↦ ?_
          have hx_card : #x = m := (mem_powersetCard.mp (hU hx)).2
          have hbij :
              #{p ∈ {p ∈ U ×ˢ ∂^[d] U | p.2 ⊆ p.1} | p.1 = x} = #(x.powersetCard d) := by
            refine card_bij (fun p _ ↦ p.1 \ p.2) ?_ ?_ ?_
            · intro p hp
              simp only [mem_filter, mem_product] at hp
              rcases hp with ⟨⟨⟨_, hy⟩, hyx⟩, hpx⟩
              have hy_card : #p.2 = m - d :=
                (mem_powersetCard.mp (shadow_iterate_subset_powersetCard hU hy)).2
              have hsub_card := card_sdiff_add_card_eq_card hyx
              rw [hpx] at hsub_card ⊢
              exact mem_powersetCard.mpr ⟨sdiff_subset, by omega⟩
            · intro p₁ hp₁ p₂ hp₂ heq
              simp only [mem_filter, mem_product] at hp₁ hp₂
              rcases hp₁ with ⟨⟨_, hy₁x₁⟩, hpx₁⟩
              rcases hp₂ with ⟨⟨_, hy₂x₂⟩, hpx₂⟩
              rw [hpx₁] at hy₁x₁ heq
              rw [hpx₂] at hy₂x₂ heq
              refine Prod.ext (hpx₁.trans hpx₂.symm) ?_
              rw [← Finset.sdiff_sdiff_eq_self hy₁x₁, ← Finset.sdiff_sdiff_eq_self hy₂x₂, heq]
            · intro u hu
              rw [mem_powersetCard] at hu
              have hy_mem : x \ u ∈ ∂^[d] U := mem_shadow_iterate_iff_exists_sdiff.mpr
                ⟨x, hx, sdiff_subset, by rw [Finset.sdiff_sdiff_eq_self hu.1, hu.2]⟩
              refine ⟨(x, x \ u), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
                ⟨hx, hy_mem⟩, sdiff_subset⟩, rfl⟩, Finset.sdiff_sdiff_eq_self hu.1⟩
          rw [hbij, card_powersetCard, hx_card]
    _ = m.choose d * #U := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma card_pair_sub_bound {α : Type*} [Fintype α] [DecidableEq α]
    {U V : Finset (Finset α)} {X : Finset (Finset α × Finset α)} {m d : ℕ}
    (hU : U ⊆ powersetCard m univ) (hV : V ⊆ powersetCard m univ) (hdisj : Disjoint V U)
    (hX : X ⊆ {p ∈ V ×ˢ ∂^[d] U | p.2 ⊆ p.1}) (hdm : d ≤ m) (hm : m ≤ Fintype.card α) :
    #X + m.choose d * #U ≤ (Fintype.card α - m + d).choose d * #(∂^[d] U) := by
  let All := {p ∈ powersetCard m (univ : Finset α) ×ˢ ∂^[d] U | p.2 ⊆ p.1}
  let Sub := {p ∈ U ×ˢ ∂^[d] U | p.2 ⊆ p.1}
  have hX_All : X ⊆ All := fun p hp ↦ by
    have hp' := mem_filter.mp (hX hp)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hV (mem_product.mp hp'.1).1,
      (mem_product.mp hp'.1).2⟩, hp'.2⟩
  have hSub_All : Sub ⊆ All := fun p hp ↦ by
    have hp' := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hU (mem_product.mp hp'.1).1,
      (mem_product.mp hp'.1).2⟩, hp'.2⟩
  have hdisj_XS : Disjoint X Sub := disjoint_left.mpr fun p hpX hpS ↦
    Finset.disjoint_left.mp hdisj (mem_product.mp (mem_filter.mp (hX hpX)).1).1
      (mem_product.mp (mem_filter.mp hpS).1).1
  rw [← card_powersetCard_pair_sup U hU hdm hm, ← card_powersetCard_pair_sub U hU hdm]
  exact card_union_of_disjoint hdisj_XS ▸ card_le_card (union_subset hX_All hSub_All)

end Helpers

section Claims

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Counting version of the downward shadow concentration claim: under the contradiction
hypothesis for shadow expansion, fewer than a quarter of the quadruples `(a, b, b', c)` in
`quadSampleSpace r A` satisfy `symmDiff a b ∉ ∂^[2 * r] S`. -/
theorem shadow_claim_down_card {r k : ℕ} (hr : 1 ≤ r) (hnr : 8 * r ≤ Fintype.card α)
    (hk_lo : (Fintype.card α : ℝ) / 2 + 3 * r ≤ k) (hk_hi : (k : ℝ) ≤ 3 * Fintype.card α / 4)
    {S A : Finset (Finset α)} (hS : S ⊆ powersetCard k univ)
    (hA : A ⊆ powersetCard (k - r) univ \ ∂^[r] S) (hcode : IsDistCode (2 * r + 1) A)
    (hlt : (#(∂^[3 * r] S ∪ ∂^[2 * r] A) : ℝ) <
      (#S : ℝ) + (Fintype.card α : ℝ) ^ r * (#A : ℝ) / (4 * (2 * r : ℝ) ^ (3 * r))) :
    #{q ∈ quadSampleSpace r A | symmDiff q.1 q.2.1 ∉ ∂^[2 * r] S} * 4 < #(quadSampleSpace r A) := by
  obtain ⟨_, _, h7r, hkn, _, _, _, _⟩ := nat_bounds_of_shadow_hyps hr hnr hk_lo hk_hi
  obtain ⟨hS_2r, _, hU_le⟩ := local_lym_shadow_bounds hr hnr hk_lo hk_hi hS hA
  have hA_sub : A ⊆ powersetCard (k - r) univ := hA.trans sdiff_subset
  have hsplit : #(∂^[2 * r] S ∪ ∂^[r] A) = #(∂^[2 * r] S) + #(∂^[r] A \ ∂^[2 * r] S) := by
    rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff_self_right]
  have hsdiff_real :
      (#(∂^[r] A \ ∂^[2 * r] S) : ℝ) <
        (Fintype.card α : ℝ) ^ r * (#A : ℝ) / (4 * (2 * r : ℝ) ^ (3 * r)) := by
    have h1 : (#S : ℝ) + (#(∂^[r] A \ ∂^[2 * r] S) : ℝ) ≤ (#(∂^[3 * r] S ∪ ∂^[2 * r] A) : ℝ) := by
      exact_mod_cast (show #S + #(∂^[r] A \ ∂^[2 * r] S) ≤ #(∂^[3 * r] S ∪ ∂^[2 * r] A) by omega)
    linarith
  have hchoose_lb :
      (Fintype.card α : ℝ) ^ r / (2 * (r : ℝ)) ^ (3 * r) ≤ ((k - r).choose r : ℝ) := by
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hk_lb : (Fintype.card α : ℝ) / (2 * r) ≤ ((k - r : ℕ) : ℝ) / r := by
      rw [Nat.cast_sub (by omega), div_le_div_iff₀ (by positivity) hr_pos]; nlinarith
    have hpow1 : ((Fintype.card α : ℝ) / (2 * r)) ^ r ≤ ((k - r).choose r : ℝ) :=
      (pow_le_pow_left₀ (by positivity) hk_lb r).trans (pow_div_le_choose hr (by omega))
    have hpow2 : (2 * (r : ℝ)) ^ r ≤ (2 * (r : ℝ)) ^ (3 * r) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hdiv : (Fintype.card α : ℝ) ^ r / (2 * (r : ℝ)) ^ (3 * r) ≤
        ((Fintype.card α : ℝ) / (2 * r)) ^ r := by
      rw [div_pow]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow2
    exact hdiv.trans hpow1
  have hshadow_A_lb :
      (Fintype.card α : ℝ) ^ r * (#A : ℝ) / (2 * (r : ℝ)) ^ (3 * r) ≤ (#(∂^[r] A) : ℝ) := by
    rw [card_shadow_iterate_of_isDistCode hcode hA_sub, Nat.cast_mul]
    have := mul_le_mul_of_nonneg_right hchoose_lb (Nat.cast_nonneg #A)
    linarith [show (Fintype.card α : ℝ) ^ r * (#A : ℝ) / (2 * (r : ℝ)) ^ (3 * r) =
      (Fintype.card α : ℝ) ^ r / (2 * (r : ℝ)) ^ (3 * r) * (#A : ℝ) by ring]
  have hsdiff_nat : 4 * #(∂^[r] A \ ∂^[2 * r] S) < #(∂^[r] A) := by
    have hmul := mul_lt_mul_of_pos_left hsdiff_real (by norm_num : (0 : ℝ) < 4)
    have h4eq : (4 : ℝ) * ((Fintype.card α : ℝ) ^ r * (#A : ℝ) / (4 * (2 * r : ℝ) ^ (3 * r))) =
        (Fintype.card α : ℝ) ^ r * (#A : ℝ) / (2 * (r : ℝ)) ^ (3 * r) := by ring
    exact_mod_cast (h4eq ▸ hmul).trans_le hshadow_A_lb
  let M : ℕ := (k - 2 * r).choose r * (Fintype.card α - k + r).choose r
  have hM_pos : 0 < M := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  let E₁ := {q ∈ quadSampleSpace r A | symmDiff q.1 q.2.1 ∉ ∂^[2 * r] S}
  have hmaps : ∀ q ∈ E₁, q.1 \ q.2.1 ∈ ∂^[r] A \ ∂^[2 * r] S := fun q hq ↦ by
    rw [mem_filter, mem_quadSampleSpace] at hq
    rw [symmDiff_sdiff_eq hq.1.2.1] at hq
    exact mem_sdiff.mpr ⟨mem_shadow_iterate_iff_exists_sdiff.mpr
      ⟨q.1, hq.1.1, sdiff_subset, by rw [Finset.sdiff_sdiff_eq_self hq.1.2.1, hq.1.2.2.1]⟩, hq.2⟩
  have hE₁_card : #E₁ = #(∂^[r] A \ ∂^[2 * r] S) * M := by
    rw [card_eq_sum_card_fiberwise hmaps]
    calc
      ∑ t ∈ ∂^[r] A \ ∂^[2 * r] S, #{q ∈ E₁ | q.1 \ q.2.1 = t}
          = ∑ _t ∈ ∂^[r] A \ ∂^[2 * r] S, M := by
            refine sum_congr rfl fun t ht ↦ ?_
            have ht_s := mem_sdiff.mp ht
            obtain ⟨a, ha, hta, hcard_at⟩ := mem_shadow_iterate_iff_exists_sdiff.mp ht_s.1
            have ha_card : #a = k - r := (mem_powersetCard.mp (hA_sub ha)).2
            have ht_card : #t = k - 2 * r := by
              have := card_sdiff_add_card_eq_card hta; omega
            have hbij : #{q ∈ E₁ | q.1 \ q.2.1 = t} = #(t.powersetCard r ×ˢ aᶜ.powersetCard r) := by
              refine card_bij (fun q _ ↦ (q.2.2.1, q.2.2.2)) ?_ ?_ ?_
              · intro q hq
                rw [mem_filter, mem_filter, mem_quadSampleSpace] at hq
                rcases hq with ⟨⟨⟨ha', hb', hbr', hb'a, hdisj, hcr', hdisjc, hcc⟩, _⟩, hqt⟩
                have heq_ac := eq_of_sdiff_eq_sdiff_of_isDistCode hcode ha' ha hb' sdiff_subset
                  hbr'.le hcard_at.le (by rw [hqt, Finset.sdiff_sdiff_eq_self hta])
                rw [mem_product, mem_powersetCard, mem_powersetCard,
                  subset_compl_iff_disjoint_left, ← heq_ac.1]
                refine ⟨⟨fun x hx ↦ hqt ▸ mem_sdiff.mpr ⟨hb'a hx, fun hxb ↦
                  Finset.disjoint_left.mp hdisj hxb hx⟩, hcr'⟩, hdisjc, hcc⟩
              · intro q₁ hq₁ q₂ hq₂ heq
                rw [mem_filter, mem_filter, mem_quadSampleSpace] at hq₁ hq₂
                have heq12 := eq_of_sdiff_eq_sdiff_of_isDistCode hcode hq₁.1.1.1 hq₂.1.1.1
                  hq₁.1.1.2.1 hq₂.1.1.2.1 hq₁.1.1.2.2.1.le hq₂.1.1.2.2.1.le
                  (hq₁.2.trans hq₂.2.symm)
                exact Prod.ext heq12.1
                  (Prod.ext heq12.2 (Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)))
              · rintro ⟨b', c⟩ hbc
                rw [mem_product, mem_powersetCard, mem_powersetCard,
                  subset_compl_iff_disjoint_left] at hbc
                rcases hbc with ⟨⟨hb't, hb'r⟩, ⟨hcdisj, hcr⟩⟩
                have hat_sdiff : a \ (a \ t) = t := Finset.sdiff_sdiff_eq_self hta
                refine ⟨(a, a \ t, b', c), mem_filter.mpr ⟨mem_filter.mpr
                  ⟨mem_quadSampleSpace.mpr ⟨ha, sdiff_subset, hcard_at, hb't.trans hta,
                    Finset.disjoint_left.mpr fun _ hxb hxb' ↦ (mem_sdiff.mp hxb).2 (hb't hxb'),
                    hb'r, hcdisj, hcr⟩, ?_⟩, hat_sdiff⟩, rfl⟩
                rw [symmDiff_sdiff_eq sdiff_subset, hat_sdiff]
                exact ht_s.2
            rw [hbij, card_product, card_powersetCard, card_powersetCard, card_compl, ht_card,
              ha_card, show Fintype.card α - (k - r) = Fintype.card α - k + r by omega]
      _ = #(∂^[r] A \ ∂^[2 * r] S) * M := by rw [sum_const, smul_eq_mul]
  have hQ_card : #(quadSampleSpace r A) = #(∂^[r] A) * M := by
    rw [card_quadSampleSpace hA_sub (by omega) hkn,
      card_shadow_iterate_of_isDistCode hcode hA_sub]
    ring
  calc
    #E₁ * 4 = (4 * #(∂^[r] A \ ∂^[2 * r] S)) * M := by rw [hE₁_card]; ring
    _ < #(∂^[r] A) * M := Nat.mul_lt_mul_of_pos_right hsdiff_nat hM_pos
    _ = #(quadSampleSpace r A) := hQ_card.symm

/-- Downward shadow concentration: under the contradiction hypothesis for shadow expansion, the
uniform probability over `quadSampleSpace r A` that `symmDiff a b ∉ ∂^[2 * r] S` is strictly less
than `1 / 4`. -/
theorem shadow_claim_down {r k : ℕ} (hr : 1 ≤ r) (hnr : 8 * r ≤ Fintype.card α)
    (hk_lo : (Fintype.card α : ℝ) / 2 + 3 * r ≤ k) (hk_hi : (k : ℝ) ≤ 3 * Fintype.card α / 4)
    {S A : Finset (Finset α)} (hS : S ⊆ powersetCard k univ)
    (hA : A ⊆ powersetCard (k - r) univ \ ∂^[r] S) (hcode : IsDistCode (2 * r + 1) A)
    (hlt : (#(∂^[3 * r] S ∪ ∂^[2 * r] A) : ℝ) <
      (#S : ℝ) + (Fintype.card α : ℝ) ^ r * (#A : ℝ) / (4 * (2 * r : ℝ) ^ (3 * r))) :
    @ProbabilityTheory.uniformOn (Finset α × Finset α × Finset α × Finset α) ⊤
        (quadSampleSpace r A : Set _) {q | symmDiff q.1 q.2.1 ∉ ∂^[2 * r] S} < (1 / 4 : ℝ≥0∞) := by
  have hne := nonempty_of_shadow_lt hr hnr hk_lo hk_hi hS hlt
  have hcnt := shadow_claim_down_card hr hnr hk_lo hk_hi hS hA hcode hlt
  have hq_pos := card_quadSampleSpace_pos hr hnr hk_lo hk_hi (hA.trans sdiff_subset) hne
  have hprob := (uniformOn_top_lt_inv_iff (d := 4) (by norm_num) (card_pos.mp hq_pos)).mpr hcnt
  simpa using hprob

private lemma shadow_claim_up_down_down_pair_lt {r k : ℕ}
    (hr : 1 ≤ r) (hnr : 8 * r ≤ Fintype.card α)
    (hk_lo : (Fintype.card α : ℝ) / 2 + 3 * r ≤ k) (hk_hi : (k : ℝ) ≤ 3 * Fintype.card α / 4)
    {S A : Finset (Finset α)} (hS : S ⊆ powersetCard k univ)
    (hA : A ⊆ powersetCard (k - r) univ \ ∂^[r] S)
    (hlt : (#(∂^[3 * r] S ∪ ∂^[2 * r] A) : ℝ) <
      (#S : ℝ) + (Fintype.card α : ℝ) ^ r * (#A : ℝ) / (4 * (2 * r : ℝ) ^ (3 * r))) :
    (#{p ∈ ∂⁺^[r] A ×ˢ ∂^[2 * r] S | p.2 ⊆ p.1 ∧ #(p.1 \ p.2) = 2 * r} : ℝ) <
      (Fintype.card α : ℝ) ^ (3 * r) * (#A : ℝ) /
        (4 * (32 : ℝ) ^ r * (r : ℝ) ^ (3 * r) * ((2 * r).factorial : ℝ)) := by
  obtain ⟨_, _, h7r, hkn, _, _, _, h4r⟩ := nat_bounds_of_shadow_hyps hr hnr hk_lo hk_hi
  obtain ⟨_, hS_3r, _⟩ := local_lym_shadow_bounds hr hnr hk_lo hk_hi hS hA
  have hA_sub : A ⊆ powersetCard (k - r) univ := hA.trans sdiff_subset
  let P : Finset (Finset α × Finset α) :=
    {p ∈ ∂⁺^[r] A ×ˢ ∂^[2 * r] S | p.2 ⊆ p.1 ∧ #(p.1 \ p.2) = 2 * r}
  have hdisj_AS : Disjoint (∂⁺^[r] A) S := by
    rw [disjoint_left]
    intro x hxA hxS
    obtain ⟨a, ha, hax, hcard⟩ := mem_upShadow_iterate_iff_exists_sdiff.mp hxA
    exact (mem_sdiff.mp (hA ha)).2 (mem_shadow_iterate_iff_exists_sdiff.mpr ⟨x, hxS, hax, hcard⟩)
  have hV_sub : ∂⁺^[r] A ⊆ powersetCard k univ := by
    simpa only [Nat.sub_add_cancel (by omega : r ≤ k)] using
      upShadow_iterate_subset_powersetCard (r := r) hA_sub
  have hP_nat : #P + k.choose (2 * r) * #S ≤
      (Fintype.card α - k + 2 * r).choose (2 * r) * #(∂^[2 * r] S) :=
    card_pair_sub_bound hS hV_sub hdisj_AS
      (fun p hp ↦ by
        rw [mem_filter, mem_product] at hp ⊢
        exact ⟨hp.1, hp.2.1⟩) (by omega) hkn
  have hP_le_mid :
      (#P : ℝ) ≤ ((Fintype.card α / 2).choose (2 * r) : ℝ) *
        ((#(∂^[2 * r] S) : ℝ) - (#S : ℝ)) :=
    cast_le_choose_mul_sub hP_nat (by omega) (by omega)
  have hS_diff_lt :
      (#(∂^[2 * r] S) : ℝ) - (#S : ℝ) <
        (Fintype.card α : ℝ) ^ r * (#A : ℝ) / (4 * (2 * r : ℝ) ^ (3 * r)) := by
    have hle : (#(∂^[2 * r] S) : ℝ) ≤ (#(∂^[3 * r] S ∪ ∂^[2 * r] A) : ℝ) := by
      exact_mod_cast hS_3r.trans (card_le_card subset_union_left)
    linarith
  have hmid_pos : (0 : ℝ) < ((Fintype.card α / 2).choose (2 * r) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hmid_ub :
      ((Fintype.card α / 2).choose (2 * r) : ℝ) ≤
        (Fintype.card α : ℝ) ^ (2 * r) / ((4 : ℝ) ^ r * ((2 * r).factorial : ℝ)) := by
    have h1 := choose_le_pow_div_factorial (Fintype.card α / 2) (2 * r)
    have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (cast_div_two_le (Fintype.card α)) (2 * r)
    have h3 : ((Fintype.card α : ℝ) / 2) ^ (2 * r) =
        (Fintype.card α : ℝ) ^ (2 * r) / (4 : ℝ) ^ r := by
      rw [div_pow, show (2 : ℝ) ^ (2 * r) = (4 : ℝ) ^ r by rw [pow_mul]; norm_num]
    exact h1.trans ((div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)).trans_eq (by
      rw [h3, div_div]))
  have hcomb := hP_le_mid.trans_lt (mul_lt_mul_of_pos_left hS_diff_lt hmid_pos)
  have hmul2 := mul_le_mul_of_nonneg_right hmid_ub
    (by positivity : 0 ≤ (Fintype.card α : ℝ) ^ r * (#A : ℝ) / (4 * (2 * r : ℝ) ^ (3 * r)))
  refine hcomb.trans_le (hmul2.trans_eq ?_)
  have hpow_32 : (4 : ℝ) ^ r * (8 : ℝ) ^ r = (32 : ℝ) ^ r := by rw [← mul_pow]; norm_num
  rw [real_two_r_pow_three]
  calc
    (Fintype.card α : ℝ) ^ (2 * r) / ((4 : ℝ) ^ r * ((2 * r).factorial : ℝ)) *
        ((Fintype.card α : ℝ) ^ r * (#A : ℝ) / (4 * ((8 : ℝ) ^ r * (r : ℝ) ^ (3 * r))))
        = ((Fintype.card α : ℝ) ^ (2 * r) * (Fintype.card α : ℝ) ^ r) * (#A : ℝ) /
            (4 * ((4 : ℝ) ^ r * (8 : ℝ) ^ r) * (r : ℝ) ^ (3 * r) * ((2 * r).factorial : ℝ)) := by
          ring
    _ = (Fintype.card α : ℝ) ^ (3 * r) * (#A : ℝ) /
          (4 * (32 : ℝ) ^ r * (r : ℝ) ^ (3 * r) * ((2 * r).factorial : ℝ)) := by
          rw [real_pow_two_add_one, hpow_32]

/-- Counting version of the up-down-down avoidance claim: fewer than `1 / 8` of the quadruples
`(a, b, b', c)` in `quadSampleSpace r A` satisfy `symmDiff a (b ∪ b' ∪ c) ∈ ∂^[2 * r] S`. -/
theorem shadow_claim_up_down_down_card {r k : ℕ} (hr : 1 ≤ r) (hnr : 8 * r ≤ Fintype.card α)
    (hk_lo : (Fintype.card α : ℝ) / 2 + 3 * r ≤ k) (hk_hi : (k : ℝ) ≤ 3 * Fintype.card α / 4)
    {S A : Finset (Finset α)} (hS : S ⊆ powersetCard k univ)
    (hA : A ⊆ powersetCard (k - r) univ \ ∂^[r] S) (hcode : IsDistCode (2 * r + 1) A)
    (hlt : (#(∂^[3 * r] S ∪ ∂^[2 * r] A) : ℝ) <
      (#S : ℝ) + (Fintype.card α : ℝ) ^ r * (#A : ℝ) / (4 * (2 * r : ℝ) ^ (3 * r))) :
    #{q ∈ quadSampleSpace r A | symmDiff q.1 (q.2.1 ∪ q.2.2.1 ∪ q.2.2.2) ∈ ∂^[2 * r] S} * 8 <
      #(quadSampleSpace r A) := by
  have hA_sub : A ⊆ powersetCard (k - r) univ := hA.trans sdiff_subset
  let P : Finset (Finset α × Finset α) :=
    {p ∈ ∂⁺^[r] A ×ˢ ∂^[2 * r] S | p.2 ⊆ p.1 ∧ #(p.1 \ p.2) = 2 * r}
  have hP_lt :
      (#P : ℝ) < (Fintype.card α : ℝ) ^ (3 * r) * (#A : ℝ) /
        (4 * (32 : ℝ) ^ r * (r : ℝ) ^ (3 * r) * ((2 * r).factorial : ℝ)) :=
    shadow_claim_up_down_down_pair_lt hr hnr hk_lo hk_hi hS hA hlt
  let E₂ := {q ∈ quadSampleSpace r A | symmDiff q.1 (q.2.1 ∪ q.2.2.1 ∪ q.2.2.2) ∈ ∂^[2 * r] S}
  let φ : Finset α × Finset α × Finset α × Finset α → Finset α × Finset α :=
    fun q ↦ (symmDiff q.1 q.2.2.2, symmDiff q.1 (q.2.1 ∪ q.2.2.1 ∪ q.2.2.2))
  have hmaps_E₂ : ∀ q ∈ E₂, φ q ∈ P := by
    intro q hq
    rw [mem_filter, mem_quadSampleSpace] at hq
    rcases hq with ⟨⟨ha, hb, hbr, hb', hbb', hb'r, hac, hcr⟩, hmem⟩
    have hx_eq : symmDiff q.1 q.2.2.2 = q.1 ∪ q.2.2.2 := symmDiff_disjoint_eq hac
    have hy_eq : symmDiff q.1 (q.2.1 ∪ q.2.2.1 ∪ q.2.2.2) = (q.1 ∪ q.2.2.2) \ (q.2.1 ∪ q.2.2.1) :=
      symmDiff_triple_eq hb hb' hac
    rw [mem_filter, mem_product]
    dsimp only [φ]
    refine ⟨⟨hx_eq ▸ mem_upShadow_iterate_iff_exists_sdiff.mpr
        ⟨q.1, ha, subset_union_left, by rw [union_sdiff_cancel_left hac, hcr]⟩, hmem⟩,
      by rw [hx_eq, hy_eq]; exact sdiff_subset, ?_⟩
    rw [hx_eq, hy_eq, Finset.sdiff_sdiff_eq_self ((union_subset hb hb').trans subset_union_left),
      card_union_of_disjoint hbb', hbr, hb'r, two_mul]
  have hE₂_card : #E₂ ≤ (2 * r).choose r * #P := by
    rw [card_eq_sum_card_fiberwise hmaps_E₂]
    calc
      ∑ p ∈ P, #{q ∈ E₂ | φ q = p}
          ≤ ∑ _p ∈ P, (2 * r).choose r := by
            refine sum_le_sum fun p hp ↦ ?_
            by_cases hne_f : ({q ∈ E₂ | φ q = p} : Finset _).Nonempty
            · obtain ⟨q₀, hq₀⟩ := hne_f
              obtain ⟨hq₀_in, hφ₀⟩ := mem_filter.mp hq₀
              have hq₀_q := (mem_filter.mp hq₀_in).1
              rcases mem_quadSampleSpace.mp hq₀_q with ⟨ha₀, _, _, _, _, _, hac₀, hcr₀⟩
              have hp_card : #(p.1 \ p.2) = 2 * r := (mem_filter.mp hp).2.2
              have hφ_eq : ∀ {q}, q ∈ quadSampleSpace r A → φ q = p →
                  q.1 ∪ q.2.2.2 = p.1 ∧ q.2.1 ∪ q.2.2.1 ⊆ p.1 ∧
                    p.2 = p.1 \ (q.2.1 ∪ q.2.2.1) := by
                intro q hq hφ
                rcases mem_quadSampleSpace.mp hq with ⟨_, hb, _, hb', _, _, hac, _⟩
                have h1 := congrArg Prod.fst hφ
                have h2 := congrArg Prod.snd hφ
                dsimp only [φ] at h1 h2
                have hx : q.1 ∪ q.2.2.2 = p.1 := by rw [← h1, symmDiff_disjoint_eq hac]
                exact ⟨hx, hx ▸ (union_subset hb hb').trans subset_union_left,
                  by rw [← h1, ← h2, symmDiff_disjoint_eq hac, symmDiff_triple_eq hb hb' hac]⟩
              have hle : #{q ∈ E₂ | φ q = p} ≤ #((p.1 \ p.2).powersetCard r) := by
                refine card_le_card_of_injOn (fun q ↦ q.2.1) ?_ ?_
                · intro q hq
                  rw [mem_coe, mem_filter, mem_filter] at hq
                  have hqr := (mem_quadSampleSpace.mp hq.1.1).2.2.1
                  obtain ⟨_, hsub, hy⟩ := hφ_eq hq.1.1 hq.2
                  rw [mem_coe, mem_powersetCard, hy, Finset.sdiff_sdiff_eq_self hsub]
                  exact ⟨subset_union_left, hqr⟩
                · intro q₁ hq₁ q₂ hq₂ heq
                  dsimp only at heq
                  rw [mem_coe, mem_filter, mem_filter] at hq₁ hq₂
                  obtain ⟨hx₁, hsub₁, hy₁⟩ := hφ_eq hq₁.1.1 hq₁.2
                  obtain ⟨hx₂, hsub₂, hy₂⟩ := hφ_eq hq₂.1.1 hq₂.2
                  obtain ⟨hx₀, _, _⟩ := hφ_eq hq₀_q hφ₀
                  rcases mem_quadSampleSpace.mp hq₁.1.1 with
                    ⟨ha₁, _, _, _, hbb'₁, _, hac₁, hcr₁⟩
                  rcases mem_quadSampleSpace.mp hq₂.1.1 with
                    ⟨ha₂, _, _, _, hbb'₂, _, hac₂, hcr₂⟩
                  have hac₁₀ := eq_of_union_eq_union_of_isDistCode hcode ha₁ ha₀ hac₁ hac₀
                    hcr₁.le hcr₀.le (hx₁.trans hx₀.symm)
                  have hac₂₀ := eq_of_union_eq_union_of_isDistCode hcode ha₂ ha₀ hac₂ hac₀
                    hcr₂.le hcr₀.le (hx₂.trans hx₀.symm)
                  have hu_bb' : q₁.2.1 ∪ q₁.2.2.1 = q₂.2.1 ∪ q₂.2.2.1 := by
                    rw [← Finset.sdiff_sdiff_eq_self hsub₁, ← Finset.sdiff_sdiff_eq_self hsub₂,
                      ← hy₁, ← hy₂]
                  have hb'eq : q₁.2.2.1 = q₂.2.2.1 := by
                    rw [← union_sdiff_cancel_left hbb'₁, ← union_sdiff_cancel_left hbb'₂,
                      hu_bb', heq]
                  exact Prod.ext (hac₁₀.1.trans hac₂₀.1.symm)
                    (Prod.ext heq (Prod.ext hb'eq (hac₁₀.2.trans hac₂₀.2.symm)))
              simpa only [card_powersetCard, hp_card] using hle
            · rw [not_nonempty_iff_eq_empty.mp hne_f, card_empty]; exact Nat.zero_le _
      _ = (2 * r).choose r * #P := by rw [sum_const, smul_eq_mul, mul_comm]
  have hchoose_le_fac : (2 * r).choose r ≤ (2 * r).factorial := by
    have hmul := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ 2 * r)
    have hpos : 0 < r.factorial * r.factorial :=
      Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos r)
    rw [show 2 * r - r = r by omega] at hmul
    exact (Nat.le_mul_of_pos_right _ hpos).trans_eq (by linarith)
  have hE₂_lt :
      (#E₂ : ℝ) * 8 < (Fintype.card α : ℝ) ^ (3 * r) * (#A : ℝ) /
        ((16 : ℝ) ^ r * (r : ℝ) ^ (3 * r)) := by
    have hfac_pos : (0 : ℝ) < ((2 * r).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hE₂_le : (#E₂ : ℝ) ≤ ((2 * r).factorial : ℝ) * (#P : ℝ) := by
      exact_mod_cast hE₂_card.trans (Nat.mul_le_mul_right _ hchoose_le_fac)
    have hr2_le : (2 : ℝ) ^ r ≥ 2 :=
      (pow_one (2 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) hr)
    have h32 : (32 : ℝ) ^ r = (2 : ℝ) ^ r * (16 : ℝ) ^ r := by rw [← mul_pow]; norm_num
    have hcomb := hE₂_le.trans_lt (mul_lt_mul_of_pos_left hP_lt hfac_pos)
    have hfac_eq :
        ((2 * r).factorial : ℝ) * ((Fintype.card α : ℝ) ^ (3 * r) * (#A : ℝ) /
          (4 * (32 : ℝ) ^ r * (r : ℝ) ^ (3 * r) * ((2 * r).factorial : ℝ))) =
          (Fintype.card α : ℝ) ^ (3 * r) * (#A : ℝ) /
            (4 * (2 : ℝ) ^ r * ((16 : ℝ) ^ r * (r : ℝ) ^ (3 * r))) := by rw [h32]; field_simp
    have hmul8 : (#E₂ : ℝ) * 8 <
        8 * ((Fintype.card α : ℝ) ^ (3 * r) * (#A : ℝ) /
          (4 * (2 : ℝ) ^ r * ((16 : ℝ) ^ r * (r : ℝ) ^ (3 * r)))) := by linarith [hfac_eq ▸ hcomb]
    refine hmul8.trans_le ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hnonneg : 0 ≤ (Fintype.card α : ℝ) ^ (3 * r) * (#A : ℝ) *
        ((16 : ℝ) ^ r * (r : ℝ) ^ (3 * r)) := by positivity
    nlinarith
  exact_mod_cast hE₂_lt.trans_le (card_quadSampleSpace_lb hr hnr hk_lo hk_hi hA_sub)

/-- Up-down-down avoidance: under the contradiction hypothesis for shadow expansion, the uniform
probability over `quadSampleSpace r A` that `symmDiff a (b ∪ b' ∪ c) ∈ ∂^[2 * r] S` is strictly
less than `1 / 8`. -/
theorem shadow_claim_up_down_down {r k : ℕ} (hr : 1 ≤ r) (hnr : 8 * r ≤ Fintype.card α)
    (hk_lo : (Fintype.card α : ℝ) / 2 + 3 * r ≤ k) (hk_hi : (k : ℝ) ≤ 3 * Fintype.card α / 4)
    {S A : Finset (Finset α)} (hS : S ⊆ powersetCard k univ)
    (hA : A ⊆ powersetCard (k - r) univ \ ∂^[r] S) (hcode : IsDistCode (2 * r + 1) A)
    (hlt : (#(∂^[3 * r] S ∪ ∂^[2 * r] A) : ℝ) <
      (#S : ℝ) + (Fintype.card α : ℝ) ^ r * (#A : ℝ) / (4 * (2 * r : ℝ) ^ (3 * r))) :
    @ProbabilityTheory.uniformOn (Finset α × Finset α × Finset α × Finset α) ⊤
        (quadSampleSpace r A : Set _)
        {q | symmDiff q.1 (q.2.1 ∪ q.2.2.1 ∪ q.2.2.2) ∈ ∂^[2 * r] S} < (1 / 8 : ℝ≥0∞) := by
  have hne := nonempty_of_shadow_lt hr hnr hk_lo hk_hi hS hlt
  have hcnt := shadow_claim_up_down_down_card hr hnr hk_lo hk_hi hS hA hcode hlt
  have hq_pos := card_quadSampleSpace_pos hr hnr hk_lo hk_hi (hA.trans sdiff_subset) hne
  have hprob := (uniformOn_top_lt_inv_iff (d := 8) (by norm_num) (card_pos.mp hq_pos)).mpr hcnt
  simpa using hprob

end Claims

/-! ### 3. Edge expansion, shadow expansion lemma, and non-vacuity witness -/

section ExpansionAndLemma

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Distance-`2r` edge expansion: under the contradiction hypothesis for shadow expansion, the
number of ordered distance-`2r` pairs `(x, y)` in layer `k - 2 * r` with `x ∈ ∂^[2 * r] S` and
`y ∉ ∂^[2 * r] S` is at least `n ^ (3 * r) * #A / (2 * 16 ^ r * r ^ (3 * r))`. -/
theorem shadow_claim_edge_expansion {r k : ℕ} (hr : 1 ≤ r) (hnr : 8 * r ≤ Fintype.card α)
    (hk_lo : (Fintype.card α : ℝ) / 2 + 3 * r ≤ k) (hk_hi : (k : ℝ) ≤ 3 * Fintype.card α / 4)
    {S A : Finset (Finset α)} (hS : S ⊆ powersetCard k univ)
    (hA : A ⊆ powersetCard (k - r) univ \ ∂^[r] S) (hcode : IsDistCode (2 * r + 1) A)
    (hlt : (#(∂^[3 * r] S ∪ ∂^[2 * r] A) : ℝ) <
      (#S : ℝ) + (Fintype.card α : ℝ) ^ r * (#A : ℝ) / (4 * (2 * r : ℝ) ^ (3 * r))) :
    (Fintype.card α : ℝ) ^ (3 * r) * (#A : ℝ) / (2 * (16 : ℝ) ^ r * (r : ℝ) ^ (3 * r)) ≤
      (#{p ∈ powersetCard (k - 2 * r) univ ×ˢ powersetCard (k - 2 * r) univ |
        #(symmDiff p.1 p.2) = 2 * r ∧ p.1 ∈ ∂^[2 * r] S ∧ p.2 ∉ ∂^[2 * r] S} : ℝ) := by
  obtain ⟨_, _, h7r, _, _, _, _, _⟩ := nat_bounds_of_shadow_hyps hr hnr hk_lo hk_hi
  have hne := nonempty_of_shadow_lt hr hnr hk_lo hk_hi hS hlt
  have hA_sub : A ⊆ powersetCard (k - r) univ := hA.trans sdiff_subset
  let Q₀ := quadSampleSpace r A
  let E₁ := {q ∈ Q₀ | symmDiff q.1 q.2.1 ∉ ∂^[2 * r] S}
  let E₂ := {q ∈ Q₀ | symmDiff q.1 (q.2.1 ∪ q.2.2.1 ∪ q.2.2.2) ∈ ∂^[2 * r] S}
  let G := {q ∈ Q₀ | symmDiff q.1 q.2.1 ∈ ∂^[2 * r] S ∧
    symmDiff q.1 (q.2.1 ∪ q.2.2.1 ∪ q.2.2.2) ∉ ∂^[2 * r] S}
  have hq_ne : Q₀.Nonempty :=
    card_pos.mp (card_quadSampleSpace_pos hr hnr hk_lo hk_hi hA_sub hne)
  have hcnt1 : #E₁ * 4 < #Q₀ := by
    have h1 := shadow_claim_down hr hnr hk_lo hk_hi hS hA hcode hlt
    rw [show (1 / 4 : ℝ≥0∞) = 1 / ((4 : ℕ) : ℝ≥0∞) by norm_num,
      uniformOn_top_lt_inv_iff (d := 4) (by norm_num) hq_ne] at h1
    exact h1
  have hcnt2 : #E₂ * 8 < #Q₀ := by
    have h2 := shadow_claim_up_down_down hr hnr hk_lo hk_hi hS hA hcode hlt
    rw [show (1 / 8 : ℝ≥0∞) = 1 / ((8 : ℕ) : ℝ≥0∞) by norm_num,
      uniformOn_top_lt_inv_iff (d := 8) (by norm_num) hq_ne] at h2
    exact h2
  have hQ_sub : Q₀ ⊆ G ∪ E₁ ∪ E₂ := by
    intro q hq
    simp only [G, E₁, E₂, mem_union, mem_filter]
    by_cases h1 : symmDiff q.1 q.2.1 ∈ ∂^[2 * r] S
    · by_cases h2 : symmDiff q.1 (q.2.1 ∪ q.2.2.1 ∪ q.2.2.2) ∈ ∂^[2 * r] S
      · exact Or.inr ⟨hq, h2⟩
      · exact Or.inl (Or.inl ⟨hq, h1, h2⟩)
    · exact Or.inl (Or.inr ⟨hq, h1⟩)
  have hQ_le_2G : #Q₀ ≤ 2 * #G := by
    have hsum : #Q₀ ≤ #G + #E₁ + #E₂ :=
      (card_le_card hQ_sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
    omega
  let E := {p ∈ powersetCard (k - 2 * r) (univ : Finset α) ×ˢ
    powersetCard (k - 2 * r) (univ : Finset α) |
    #(symmDiff p.1 p.2) = 2 * r ∧ p.1 ∈ ∂^[2 * r] S ∧ p.2 ∉ ∂^[2 * r] S}
  let ψ : Finset α × Finset α × Finset α × Finset α → Finset α × Finset α :=
    fun q ↦ (symmDiff q.1 q.2.1, symmDiff q.1 (q.2.1 ∪ q.2.2.1 ∪ q.2.2.2))
  have hG_le_E : #G ≤ #E := by
    refine card_le_card_of_injOn ψ ?_ ?_
    · intro q hq
      rw [mem_coe, mem_filter, mem_quadSampleSpace] at hq
      rcases hq with ⟨⟨ha, hb, hbr, hb', hbb', hb'r, hac, hcr⟩, h1, h2⟩
      have ha_card : #q.1 = k - r := (mem_powersetCard.mp (hA_sub ha)).2
      have hx_eq : symmDiff q.1 q.2.1 = q.1 \ q.2.1 := symmDiff_sdiff_eq hb
      have hy_eq : symmDiff q.1 (q.2.1 ∪ q.2.2.1 ∪ q.2.2.2) =
          (q.1 ∪ q.2.2.2) \ (q.2.1 ∪ q.2.2.1) := symmDiff_triple_eq hb hb' hac
      have hsdiffs := sdiff_symmDiff_triple_eq hb hb' hbb' hac
      have hsymm_eq : symmDiff (symmDiff q.1 q.2.1) (symmDiff q.1 (q.2.1 ∪ q.2.2.1 ∪ q.2.2.2)) =
          q.2.2.1 ∪ q.2.2.2 := by
        rw [hx_eq, hy_eq, symmDiff_def, hsdiffs.1, hsdiffs.2]
      have hdisj_b'c : Disjoint q.2.2.1 q.2.2.2 :=
        Finset.disjoint_left.mpr fun _ hz ↦ Finset.disjoint_left.mp hac (hb' hz)
      have hx_card : #(q.1 \ q.2.1) = k - 2 * r := by
        rw [card_sdiff_of_subset hb, ha_card, hbr]; omega
      have hy_card : #((q.1 ∪ q.2.2.2) \ (q.2.1 ∪ q.2.2.1)) = k - 2 * r := by
        have hsub_u : q.2.1 ∪ q.2.2.1 ⊆ q.1 ∪ q.2.2.2 :=
          (union_subset hb hb').trans subset_union_left
        rw [card_sdiff_of_subset hsub_u, card_union_of_disjoint hac, card_union_of_disjoint hbb',
          ha_card, hcr, hbr, hb'r]
        omega
      rw [mem_coe, mem_filter, mem_product, mem_powersetCard, mem_powersetCard]
      dsimp only [ψ]
      refine ⟨⟨⟨subset_univ _, by rw [hx_eq, hx_card]⟩, ⟨subset_univ _, by rw [hy_eq, hy_card]⟩⟩,
        ?_, h1, h2⟩
      rw [hsymm_eq, card_union_of_disjoint hdisj_b'c, hb'r, hcr, two_mul]
    · intro q₁ hq₁ q₂ hq₂ heq
      rw [mem_coe, mem_filter, mem_quadSampleSpace] at hq₁ hq₂
      rcases hq₁ with ⟨⟨ha₁, hb₁, hbr₁, hb₁', hbb'₁, _, hac₁, _⟩, _, _⟩
      rcases hq₂ with ⟨⟨ha₂, hb₂, hbr₂, hb₂', hbb'₂, _, hac₂, _⟩, _, _⟩
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only [ψ] at h1 h2
      have hdiff1 : q₁.1 \ q₁.2.1 = q₂.1 \ q₂.2.1 := by
        rwa [symmDiff_sdiff_eq hb₁, symmDiff_sdiff_eq hb₂] at h1
      have ha_b := eq_of_sdiff_eq_sdiff_of_isDistCode hcode ha₁ ha₂ hb₁ hb₂ hbr₁.le hbr₂.le hdiff1
      have hsdiffs₁ := sdiff_symmDiff_triple_eq hb₁ hb₁' hbb'₁ hac₁
      have hsdiffs₂ := sdiff_symmDiff_triple_eq hb₂ hb₂' hbb'₂ hac₂
      have hb'_eq : q₁.2.2.1 = q₂.2.2.1 := by
        rw [← hsdiffs₁.1, ← hsdiffs₂.1, ← symmDiff_sdiff_eq hb₁, ← symmDiff_sdiff_eq hb₂,
          ← symmDiff_triple_eq hb₁ hb₁' hac₁, ← symmDiff_triple_eq hb₂ hb₂' hac₂, h1, h2]
      have hc_eq : q₁.2.2.2 = q₂.2.2.2 := by
        rw [← hsdiffs₁.2, ← hsdiffs₂.2, ← symmDiff_sdiff_eq hb₁, ← symmDiff_sdiff_eq hb₂,
          ← symmDiff_triple_eq hb₁ hb₁' hac₁, ← symmDiff_triple_eq hb₂ hb₂' hac₂, h1, h2]
      exact Prod.ext ha_b.1 (Prod.ext ha_b.2 (Prod.ext hb'_eq hc_eq))
  have hQ_le_2E : (#Q₀ : ℝ) ≤ 2 * (#E : ℝ) := by
    exact_mod_cast hQ_le_2G.trans (Nat.mul_le_mul_left 2 hG_le_E)
  have hQ_lb := card_quadSampleSpace_lb hr hnr hk_lo hk_hi hA_sub
  have := hQ_lb.trans hQ_le_2E
  linarith [show (Fintype.card α : ℝ) ^ (3 * r) * (#A : ℝ) /
    (2 * (16 : ℝ) ^ r * (r : ℝ) ^ (3 * r)) =
    ((Fintype.card α : ℝ) ^ (3 * r) * (#A : ℝ) / ((16 : ℝ) ^ r * (r : ℝ) ^ (3 * r))) / 2 by ring]

private lemma shadow_expansion_edge_set_lt {r k : ℕ}
    (hr : 1 ≤ r) (hnr : 8 * r ≤ Fintype.card α)
    (hk_lo : (Fintype.card α : ℝ) / 2 + 3 * r ≤ k) (hk_hi : (k : ℝ) ≤ 3 * Fintype.card α / 4)
    {S A : Finset (Finset α)} (hS : S ⊆ powersetCard k univ)
    (hA : A ⊆ powersetCard (k - r) univ \ ∂^[r] S)
    (hlt : (#(∂^[3 * r] S ∪ ∂^[2 * r] A) : ℝ) <
      (#S : ℝ) + (Fintype.card α : ℝ) ^ r * (#A : ℝ) / (4 * (2 * r : ℝ) ^ (3 * r))) :
    (#{p ∈ powersetCard (k - 2 * r) (univ : Finset α) ×ˢ
        powersetCard (k - 2 * r) (univ : Finset α) |
        #(symmDiff p.1 p.2) = 2 * r ∧ p.1 ∈ ∂^[2 * r] S ∧ p.2 ∉ ∂^[2 * r] S} : ℝ) <
      (Fintype.card α : ℝ) ^ (3 * r) * (#A : ℝ) / (4 * (16 : ℝ) ^ r * (r : ℝ) ^ (3 * r)) := by
  obtain ⟨_, _, h7r, hkn, _, hnk2, hnkr_le, _⟩ := nat_bounds_of_shadow_hyps hr hnr hk_lo hk_hi
  let E := {p ∈ powersetCard (k - 2 * r) (univ : Finset α) ×ˢ
    powersetCard (k - 2 * r) (univ : Finset α) |
    #(symmDiff p.1 p.2) = 2 * r ∧ p.1 ∈ ∂^[2 * r] S ∧ p.2 ∉ ∂^[2 * r] S}
  let Q := {q ∈ powersetCard (k - 2 * r) (univ : Finset α) ×ˢ
    powersetCard (k - 3 * r) (univ : Finset α) |
    q.2 ∈ ∂^[3 * r] S ∧ q.2 ⊆ q.1 ∧ #(q.1 \ q.2) = r ∧ q.1 ∉ ∂^[2 * r] S}
  have hmaps_EQ : ∀ p ∈ E, (p.2, p.1 ∩ p.2) ∈ Q := by
    intro p hp
    rw [mem_filter, mem_product, mem_powersetCard, mem_powersetCard] at hp
    rcases hp with ⟨⟨⟨_, hx_card⟩, ⟨_, hy_card⟩⟩, hsymm, hxS, hyS⟩
    have hsymm_sum : #(p.1 \ p.2) + #(p.2 \ p.1) = 2 * r := by
      rw [← card_union_of_disjoint disjoint_sdiff_sdiff, ← symmDiff_def, hsymm]
    have hx_split : #(p.1 ∩ p.2) + #(p.1 \ p.2) = k - 2 * r := by
      rw [← hx_card, card_inter_add_card_sdiff]
    have hy_split : #(p.1 ∩ p.2) + #(p.2 \ p.1) = k - 2 * r := by
      rw [← hy_card, inter_comm p.1 p.2, card_inter_add_card_sdiff]
    have hs1 : #(p.1 \ p.2) = r := by omega
    have hs2 : #(p.2 \ p.1) = r := by omega
    have hinter_card : #(p.1 ∩ p.2) = k - 3 * r := by omega
    have hx_sdiff : #(p.1 \ (p.1 ∩ p.2)) = r := by rw [sdiff_inter_self_left, hs1]
    have hy_sdiff : #(p.2 \ (p.1 ∩ p.2)) = r := by rw [inter_comm, sdiff_inter_self_left, hs2]
    have hz_mem : p.1 ∩ p.2 ∈ ∂^[3 * r] S := by
      rw [show 3 * r = r + 2 * r by ring, shadow_iterate_add]
      exact mem_shadow_iterate_iff_exists_sdiff.mpr ⟨p.1, hxS, inter_subset_left, hx_sdiff⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hy_card⟩,
      mem_powersetCard.mpr ⟨subset_univ _, hinter_card⟩⟩,
      hz_mem, inter_subset_right, hy_sdiff, hyS⟩
  have hE_le_Q : #E ≤ (Fintype.card α).choose r * #Q := by
    rw [card_eq_sum_card_fiberwise hmaps_EQ]
    have hfib_le : ∀ q ∈ Q, #{p ∈ E | (p.2, p.1 ∩ p.2) = q} ≤ (Fintype.card α).choose r := by
      intro q hq
      rw [mem_filter, mem_product, mem_powersetCard, mem_powersetCard] at hq
      rcases hq with ⟨⟨⟨_, hy_card⟩, ⟨_, hz_card⟩⟩, _, _, _, _⟩
      have hle_y : #{p ∈ E | (p.2, p.1 ∩ p.2) = q} ≤ #(q.1ᶜ.powersetCard r) := by
        refine card_le_card_of_injOn (fun p ↦ p.1 \ p.2) ?_ ?_
        · intro p hp
          dsimp only
          rw [mem_coe, mem_filter, mem_filter, mem_product, mem_powersetCard] at hp
          rcases hp with ⟨⟨⟨⟨_, hx_card⟩, _⟩, _, _, _⟩, hpq⟩
          have hx_split : #(p.1 ∩ p.2) + #(p.1 \ p.2) = k - 2 * r := by
            rw [← hx_card, card_inter_add_card_sdiff]
          have hy_eq : p.2 = q.1 := congrArg Prod.fst hpq
          have hz_eq : p.1 ∩ p.2 = q.2 := congrArg Prod.snd hpq
          rw [mem_coe, mem_powersetCard, subset_compl_iff_disjoint_left, ← hy_eq]
          exact ⟨disjoint_sdiff_self_right, by rw [hz_eq, hz_card] at hx_split; omega⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          dsimp only at heq
          rw [mem_coe, mem_filter] at hp₁ hp₂
          have hsplit : ∀ {u v : Finset α}, u = (u ∩ v) ∪ (u \ v) := fun {u v} ↦ by
            ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
          have hx₁ : p₁.1 = q.2 ∪ (p₁.1 \ p₁.2) := by
            rw [← congrArg Prod.snd hp₁.2]; exact hsplit
          have hx₂ : p₂.1 = q.2 ∪ (p₂.1 \ p₂.2) := by
            rw [← congrArg Prod.snd hp₂.2]; exact hsplit
          exact Prod.ext (by rw [hx₁, hx₂, heq])
            ((congrArg Prod.fst hp₁.2).trans (congrArg Prod.fst hp₂.2).symm)
      have hcard_y : #(q.1ᶜ.powersetCard r) = (Fintype.card α - k + 2 * r).choose r := by
        rw [card_powersetCard, card_compl, hy_card,
          show Fintype.card α - (k - 2 * r) = Fintype.card α - k + 2 * r by omega]
      exact hle_y.trans (hcard_y ▸ Nat.choose_le_choose r (hnkr_le.trans (by omega)))
    calc
      ∑ q ∈ Q, #{p ∈ E | (p.2, p.1 ∩ p.2) = q}
          ≤ ∑ _q ∈ Q, (Fintype.card α).choose r := sum_le_sum hfib_le
      _ = (Fintype.card α).choose r * #Q := by rw [sum_const, smul_eq_mul, mul_comm]
  have hS2_sub : ∂^[2 * r] S ⊆ powersetCard (k - 2 * r) univ :=
    shadow_iterate_subset_powersetCard hS
  have hQ_nat : #Q + (k - 2 * r).choose r * #(∂^[2 * r] S) ≤
      (Fintype.card α - k + 3 * r).choose r * #(∂^[3 * r] S) := by
    have hV_sub : powersetCard (k - 2 * r) (univ : Finset α) \ ∂^[2 * r] S ⊆
        powersetCard (k - 2 * r) univ := sdiff_subset
    have hdisj_VS : Disjoint (powersetCard (k - 2 * r) (univ : Finset α) \ ∂^[2 * r] S)
        (∂^[2 * r] S) := disjoint_sdiff_self_left
    have hQX : Q ⊆ {q ∈ (powersetCard (k - 2 * r) (univ : Finset α) \ ∂^[2 * r] S) ×ˢ
        ∂^[r] (∂^[2 * r] S) | q.2 ⊆ q.1} := fun q hq ↦ by
      rw [mem_filter, mem_product] at hq ⊢
      rw [← shadow_iterate_add, show r + 2 * r = 3 * r by ring]
      exact ⟨⟨mem_sdiff.mpr ⟨hq.1.1, hq.2.2.2.2⟩, hq.2.1⟩, hq.2.2.1⟩
    have hb := card_pair_sub_bound hS2_sub hV_sub hdisj_VS hQX (by omega) (by omega)
    rw [← shadow_iterate_add, show r + 2 * r = 3 * r by ring,
      show Fintype.card α - (k - 2 * r) + r = Fintype.card α - k + 3 * r by omega] at hb
    exact hb
  have hQ_le_mid :
      (#Q : ℝ) ≤ ((Fintype.card α / 2).choose r : ℝ) *
        ((#(∂^[3 * r] S) : ℝ) - (#(∂^[2 * r] S) : ℝ)) :=
    cast_le_choose_mul_sub hQ_nat (by omega) hnk2
  obtain ⟨hS_2r, _, _⟩ := local_lym_shadow_bounds hr hnr hk_lo hk_hi hS hA
  have hS3_diff_lt :
      (#(∂^[3 * r] S) : ℝ) - (#(∂^[2 * r] S) : ℝ) <
        (Fintype.card α : ℝ) ^ r * (#A : ℝ) / (4 * (2 * r : ℝ) ^ (3 * r)) := by
    have hle1 : (#(∂^[3 * r] S) : ℝ) ≤ (#(∂^[3 * r] S ∪ ∂^[2 * r] A) : ℝ) := by
      exact_mod_cast card_le_card subset_union_left
    have hle2 : (#S : ℝ) ≤ (#(∂^[2 * r] S) : ℝ) := by exact_mod_cast hS_2r
    linarith
  have hmid_pos : (0 : ℝ) < ((Fintype.card α / 2).choose r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hQ_lt :
      (#Q : ℝ) < ((Fintype.card α / 2).choose r : ℝ) *
        ((Fintype.card α : ℝ) ^ r * (#A : ℝ) / (4 * (2 * r : ℝ) ^ (3 * r))) :=
    hQ_le_mid.trans_lt (mul_lt_mul_of_pos_left hS3_diff_lt hmid_pos)
  have hchoose_n_pos : (0 : ℝ) < ((Fintype.card α).choose r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hchoose_prod_ub :
      ((Fintype.card α).choose r : ℝ) * ((Fintype.card α / 2).choose r : ℝ) ≤
        (Fintype.card α : ℝ) ^ (2 * r) / (2 : ℝ) ^ r := by
    have h1 := choose_le_pow (Fintype.card α) r
    have h2 := choose_le_pow (Fintype.card α / 2) r
    have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _) (cast_div_two_le (Fintype.card α)) r
    refine (mul_le_mul h1 (h2.trans h3) (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    rw [div_pow, mul_div_assoc', ← pow_add, two_mul]
  have hE_le_r : (#E : ℝ) ≤ ((Fintype.card α).choose r : ℝ) * (#Q : ℝ) := by
    exact_mod_cast hE_le_Q
  have hmul := hE_le_r.trans_lt (mul_lt_mul_of_pos_left hQ_lt hchoose_n_pos)
  have hmul2 := mul_le_mul_of_nonneg_right hchoose_prod_ub
    (by positivity : 0 ≤ (Fintype.card α : ℝ) ^ r * (#A : ℝ) / (4 * (2 * r : ℝ) ^ (3 * r)))
  refine hmul.trans_le ((le_of_eq_of_le (by rw [mul_assoc]) hmul2).trans_eq ?_)
  have hpow_16 : (2 : ℝ) ^ r * (8 : ℝ) ^ r = (16 : ℝ) ^ r := by rw [← mul_pow]; norm_num
  rw [real_two_r_pow_three]
  calc
    (Fintype.card α : ℝ) ^ (2 * r) / (2 : ℝ) ^ r *
        ((Fintype.card α : ℝ) ^ r * (#A : ℝ) / (4 * ((8 : ℝ) ^ r * (r : ℝ) ^ (3 * r))))
        = ((Fintype.card α : ℝ) ^ (2 * r) * (Fintype.card α : ℝ) ^ r) * (#A : ℝ) /
            (4 * ((2 : ℝ) ^ r * (8 : ℝ) ^ r) * (r : ℝ) ^ (3 * r)) := by ring
    _ = (Fintype.card α : ℝ) ^ (3 * r) * (#A : ℝ) /
          (4 * (16 : ℝ) ^ r * (r : ℝ) ^ (3 * r)) := by rw [real_pow_two_add_one, hpow_16]

/-- The Shadow Expansion Lemma: if `1 ≤ r`, `8 * r ≤ n`, `n / 2 + 3 * r ≤ k ≤ 3 * n / 4`,
`S ⊆ powersetCard k univ`, and `A ⊆ powersetCard (k - r) univ \ ∂^[r] S` is a
distance-`(2 * r + 1)` code, then `#(∂^[3 * r] S ∪ ∂^[2 * r] A)` is at least
`#S + n ^ r * #A / (4 * (2 * r) ^ (3 * r))`. -/
theorem shadow_expansion_lemma {r k : ℕ} (hr : 1 ≤ r) (hnr : 8 * r ≤ Fintype.card α)
    (hk_lo : (Fintype.card α : ℝ) / 2 + 3 * r ≤ k) (hk_hi : (k : ℝ) ≤ 3 * Fintype.card α / 4)
    {S A : Finset (Finset α)} (hS : S ⊆ powersetCard k univ)
    (hA : A ⊆ powersetCard (k - r) univ \ ∂^[r] S) (hcode : IsDistCode (2 * r + 1) A) :
    (#S : ℝ) + (Fintype.card α : ℝ) ^ r * (#A : ℝ) / (4 * (2 * r : ℝ) ^ (3 * r)) ≤
      (#(∂^[3 * r] S ∪ ∂^[2 * r] A) : ℝ) := by
  obtain ⟨hk_lo_nat, _, _, _, _, _, _, _⟩ := nat_bounds_of_shadow_hyps hr hnr hk_lo hk_hi
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp only [card_empty, Nat.cast_zero, mul_zero, zero_div, add_zero, shadow_iterate_empty,
      union_empty]
    exact_mod_cast card_le_card_shadow_iterate_of_half_le (j := 3 * r) hS (Or.inr (by omega))
  by_contra hlt_not
  have hlt : (#(∂^[3 * r] S ∪ ∂^[2 * r] A) : ℝ) <
      (#S : ℝ) + (Fintype.card α : ℝ) ^ r * (#A : ℝ) / (4 * (2 * r : ℝ) ^ (3 * r)) :=
    lt_of_not_ge hlt_not
  have hE_lb := shadow_claim_edge_expansion hr hnr hk_lo hk_hi hS hA hcode hlt
  have hE_lt := shadow_expansion_edge_set_lt hr hnr hk_lo hk_hi hS hA hlt
  have hcontra := hE_lb.trans_lt hE_lt
  have hn_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hnum_pos : 0 < (Fintype.card α : ℝ) ^ (3 * r) * (#A : ℝ) := by positivity
  have hden_pos : 0 < (16 : ℝ) ^ r * (r : ℝ) ^ (3 * r) := by positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hcontra
  nlinarith

/-- Non-vacuity witness on `Fin 12` (`r = 1, n = 12, k = 9`) with a nonempty family `S` and a
two-element distance-`3` code `A` satisfying all hypotheses and the conclusion of
`Papers.«arxiv-2212.08406».shadow_expansion_lemma`. -/
theorem shadow_expansion_witness_fin_twelve :
    ∃ S A : Finset (Finset (Fin 12)),
      S.Nonempty ∧
      #A = 2 ∧
      S ⊆ powersetCard 9 univ ∧
      A ⊆ powersetCard (9 - 1) univ \ ∂^[1] S ∧
      IsDistCode (2 * 1 + 1) A ∧
      (#S : ℝ) + (Fintype.card (Fin 12) : ℝ) ^ 1 * (#A : ℝ) / (4 * (2 * 1 : ℝ) ^ (3 * 1)) ≤
        (#(∂^[3 * 1] S ∪ ∂^[2 * 1] A) : ℝ) := by
  let s₀ : Finset (Fin 12) := univ \ {0, 1, 2}
  let a₁ : Finset (Fin 12) := univ \ {2, 3, 10, 11}
  let a₂ : Finset (Fin 12) := univ \ {0, 1, 10, 11}
  let S : Finset (Finset (Fin 12)) := {s₀}
  let A : Finset (Finset (Fin 12)) := {a₁, a₂}
  have hcard_s : ∀ {T : Finset (Fin 12)} {m : ℕ}, #T = m → #(univ \ T) = 12 - m :=
    fun {T m} hT ↦ by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hT]
  have hs₀_card : #s₀ = 9 := hcard_s (by decide : #({0, 1, 2} : Finset (Fin 12)) = 3)
  have ha₁_card : #a₁ = 8 := hcard_s (by decide : #({2, 3, 10, 11} : Finset (Fin 12)) = 4)
  have ha₂_card : #a₂ = 8 := hcard_s (by decide : #({0, 1, 10, 11} : Finset (Fin 12)) = 4)
  have hS : S ⊆ powersetCard 9 univ := fun s hs ↦
    (mem_singleton.mp hs) ▸ mem_powersetCard.mpr ⟨subset_univ _, hs₀_card⟩
  have hnot_mem : ∀ {x : Fin 12} {a : Finset (Fin 12)}, x ∈ a → x ∉ s₀ → a ∉ ∂^[1] S := by
    intro x a hxa hxs hmem
    rw [mem_shadow_iterate_iff_exists_sdiff] at hmem
    obtain ⟨s, hs, hsub, _⟩ := hmem
    exact hxs ((mem_singleton.mp hs) ▸ hsub hxa)
  have ha₁_not : a₁ ∉ ∂^[1] S :=
    hnot_mem (mem_sdiff.mpr ⟨mem_univ (0 : Fin 12), by decide⟩)
      fun h ↦ (mem_sdiff.mp h).2 (by decide)
  have ha₂_not : a₂ ∉ ∂^[1] S :=
    hnot_mem (mem_sdiff.mpr ⟨mem_univ (2 : Fin 12), by decide⟩)
      fun h ↦ (mem_sdiff.mp h).2 (by decide)
  have hA : A ⊆ powersetCard (9 - 1) univ \ ∂^[1] S := by
    intro a ha
    rw [mem_insert, mem_singleton] at ha
    rw [mem_sdiff, mem_powersetCard]
    rcases ha with rfl | rfl
    · exact ⟨⟨subset_univ _, ha₁_card⟩, ha₁_not⟩
    · exact ⟨⟨subset_univ _, ha₂_card⟩, ha₂_not⟩
  have hne12 : a₁ ≠ a₂ := fun h ↦ by
    have h0 : (0 : Fin 12) ∈ a₁ := mem_sdiff.mpr ⟨mem_univ _, by decide⟩
    rw [h] at h0
    exact (mem_sdiff.mp h0).2 (by decide)
  have hdist12 : 3 ≤ #(symmDiff a₁ a₂) := by
    have hsub : ({0, 1, 2, 3} : Finset (Fin 12)) ⊆ symmDiff a₁ a₂ := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> rw [mem_symmDiff] <;>
        [left; left; right; right] <;> exact ⟨mem_sdiff.mpr ⟨mem_univ _, by decide⟩,
          fun h ↦ (mem_sdiff.mp h).2 (by decide)⟩
    exact (by decide : 3 ≤ #({0, 1, 2, 3} : Finset (Fin 12))).trans (card_le_card hsub)
  have hcode : IsDistCode (2 * 1 + 1) A := by
    rw [isDistCode_iff]
    intro x hx y hy hne
    rw [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hne
    · exact hdist12
    · simpa [symmDiff_comm] using hdist12
    · exact absurd rfl hne
  have hlem := shadow_expansion_lemma (α := Fin 12) (r := 1) (k := 9) (by omega)
    (by simp [Fintype.card_fin]) (by simp [Fintype.card_fin]; norm_num)
    (by simp [Fintype.card_fin]; norm_num) hS hA hcode
  rw [Nat.cast_one] at hlem
  exact ⟨S, A, singleton_nonempty s₀, card_pair hne12, hS, hA, hcode, hlem⟩

end ExpansionAndLemma

end Papers.arxiv_2212_08406
