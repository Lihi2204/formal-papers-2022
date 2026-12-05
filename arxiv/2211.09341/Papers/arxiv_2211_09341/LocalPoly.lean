module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Minzer, Kai Zheng, "Approaching the
   Soundness Barrier: A Near Optimal Analysis of the Cube versus Cube Test", arXiv:2211.09341,
   https://arxiv.org/abs/2211.09341. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09341.CloseToDegD

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Polynomial Extraction (`lm: gxsigma close`, `lm: gxsigma`) and Agreeing Families

Formalizes the local polynomial extraction results at the end of Section 3.1 of `arXiv:2211.09341`
unconditionally under standard Lean axioms:

1. **Lemma `lm: gxsigma close`** (`gxsigma_close`): for every excellent pair $(x, \sigma)$, the
   plurality function $f_{x,\sigma}$ is $4 d \gamma$-close to a degree-$\le d$ polynomial.
2. **Lemma `lm: gxsigma`** (`gxsigma_exists`): for every excellent pair $(x, \sigma)$, there exists
   a degree-$\le d$ polynomial $g_{x,\sigma}$ agreeing identically with $T(C)$ on at least a
   $1 - 2\sqrt{\gamma}$ fraction of cubes $C \in \mathcal{C}_{x,\sigma}$.
3. **Canonical Section 3.1 families**: `localPoly` ($g_{x,\sigma}$), `agreeCubes`
   ($\mathcal{F}_{x,\sigma}$), and `disagreeCubes` ($\mathcal{D}_{x,\sigma}$), together with
   `localPoly_spec` and `mu_disagreeCubes_le`.

## Main definitions

- `Papers.arxiv_2211_09341.localPoly`: chosen degree-`≤ d` polynomial $g_{x,\sigma}$.
- `Papers.arxiv_2211_09341.agreeCubes`: $\mathcal{F}_{x,\sigma}$.
- `Papers.arxiv_2211_09341.disagreeCubes`: $\mathcal{D}_{x,\sigma}$.

## Main results

- `Papers.arxiv_2211_09341.gxsigma_close` (Lemma `lm: gxsigma close`)
- `Papers.arxiv_2211_09341.gxsigma_exists` (Lemma `lm: gxsigma`)
- `Papers.arxiv_2211_09341.localPoly_spec`, `Papers.arxiv_2211_09341.mu_disagreeCubes_le`
-/

public section

namespace Papers.arxiv_2211_09341

open Finset Module

section LocalPolySection

variable {F : Type*} [Field F]

/-- Arithmetic consequence of `(11 * d) ^ 9 < q`: `2357947691 * d ^ 9 < q`. -/
private lemma card_field_gt_two_e9' {d q : ℕ} (hq : (11 * d) ^ 9 < q) :
    2357947691 * d ^ 9 < q := by
  have h11 : (11 * d) ^ 9 = 2357947691 * d ^ 9 := by rw [mul_pow]; norm_num
  omega

/-- Bundled arithmetic inequalities derived from `1 ≤ d` and `(11 * d) ^ 9 < q`. -/
private lemma gxsigma_params {d q : ℕ} (hd : 1 ≤ d) (hq : (11 * d) ^ 9 < q) :
    2 * 10 ^ 9 < q ∧ (2 * 10 ^ 9 : ℝ) < (q : ℝ) ∧ (0 : ℝ) < (q : ℝ) ∧ (1 : ℝ) ≤ (d : ℝ) ∧
    0 < gamma d ∧ (2357947691 : ℝ) * (d : ℝ) ^ 9 < (q : ℝ) ∧ 1 < q ^ 3 ∧ 0 < q ^ 3 - 1 := by
  have hq_big := card_field_gt_two_e9' hq
  have hd_pos : 0 < d := by omega
  have hq_ge : 2 * 10 ^ 9 < q := by
    have : 1 ≤ d ^ 9 := Nat.one_le_pow 9 d hd_pos
    omega
  have hqR : (2 * 10 ^ 9 : ℝ) < (q : ℝ) := by exact_mod_cast hq_ge
  have hqposR : (0 : ℝ) < (q : ℝ) := by linarith only [hqR]
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hγpos : 0 < gamma d := gamma_pos hd
  have hqbigR : (2357947691 : ℝ) * (d : ℝ) ^ 9 < (q : ℝ) := by
    have hcast : ((2357947691 * d ^ 9 : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast hq_big
    simpa [Nat.cast_mul, Nat.cast_pow] using hcast
  have hq3_gt1 : 1 < q ^ 3 := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) q)
  exact ⟨hq_ge, hqR, hqposR, hdR, hγpos, hqbigR, hq3_gt1, Nat.sub_pos_of_lt hq3_gt1⟩

/-- **Lemma `lm: gxsigma close` (`main4.tex:537-543`)**:
for every excellent pair `(x, σ)` (`6 ≤ n`, `1 ≤ d`, `(11 * d) ^ 9 < q`, `10^7 * d^6 / q ≤ ε`),
the plurality function `pluralityFun T x σ` is `4 * d * gamma d`-close to a global degree-`≤ d`
polynomial `g ∈ Cslib.Code.reedMuller F n d`. -/
theorem gxsigma_close [Fintype F] [DecidableEq F] {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d)
    (hq : (11 * d) ^ 9 < Fintype.card F) (T : CubesTable F n d) {ε : ℝ}
    (hε : 10 ^ 7 * (d : ℝ) ^ 6 / (Fintype.card F : ℝ) ≤ ε)
    (x : Fin n → F) (σ : F) (hex : IsExcellent T ε x σ) :
    ∃ g : (Fin n → F) → F, g ∈ Cslib.Code.reedMuller F n d ∧
      (#(Finset.univ.filter fun z : Fin n → F ↦ pluralityFun T x σ z ≠ g z) : ℝ) /
        (Fintype.card (Fin n → F) : ℝ) ≤ 4 * (d : ℝ) * gamma d := by
  classical
  have hεpos : 0 < ε := by
    have hd_pos : 0 < d := by omega
    have hq_pos : 0 < Fintype.card F := Fintype.card_pos
    exact lt_of_lt_of_le (by positivity) hε
  have hγpos : 0 < gamma d := gamma_pos hd
  set S := cubesWithVal T x σ
  have hμS : ε / 5 ≤ muThrough x S := ((isExcellent_iff T ε x σ).mp hex).1
  have hS_ne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have h0 : muThrough x S = 0 := by rw [muThrough_eq, hemp]; simp
    linarith
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS_ne
  have hagree := local_agree T hεpos x σ hex
  have hdis_avg : (∑ C ∈ S, (#(Finset.univ.filter fun y : C.1.carrier ↦
        T.fn C.1 y ≠ pluralityFun T x σ y.1) : ℝ) / (Fintype.card C.1.carrier : ℝ)) /
      (S.card : ℝ) ≤ gamma d := by
    have hsplit : ∀ C ∈ S,
        (#(Finset.univ.filter fun y : C.1.carrier ↦
          pluralityFun T x σ y.1 = T.fn C.1 y) : ℝ) / (Fintype.card C.1.carrier : ℝ) +
        (#(Finset.univ.filter fun y : C.1.carrier ↦
          T.fn C.1 y ≠ pluralityFun T x σ y.1) : ℝ) / (Fintype.card C.1.carrier : ℝ) = 1 :=
      fun C _ ↦ by
        have hpos : (0 : ℝ) < (Fintype.card C.1.carrier : ℝ) := by
          have : 0 < Fintype.card C.1.carrier := Fintype.card_pos_iff.mpr ⟨⟨x, C.2⟩⟩
          exact_mod_cast this
        have hsym : (Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ pluralityFun T x σ y.1) =
            Finset.univ.filter fun y : C.1.carrier ↦ ¬ (pluralityFun T x σ y.1 = T.fn C.1 y) := by
          ext y; simp [ne_comm]
        rw [hsym, ← add_div]
        have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset C.1.carrier))
          (fun y ↦ pluralityFun T x σ y.1 = T.fn C.1 y)
        rw [Finset.card_univ] at hc
        have hcR : (#(Finset.univ.filter fun y : C.1.carrier ↦
              pluralityFun T x σ y.1 = T.fn C.1 y) : ℝ) +
            (#(Finset.univ.filter fun y : C.1.carrier ↦
              ¬ (pluralityFun T x σ y.1 = T.fn C.1 y)) : ℝ) = (Fintype.card C.1.carrier : ℝ) := by
          exact_mod_cast hc
        rw [hcR, div_self (ne_of_gt hpos)]
    have hsum1 : (∑ C ∈ S, (#(Finset.univ.filter fun y : C.1.carrier ↦
            pluralityFun T x σ y.1 = T.fn C.1 y) : ℝ) / (Fintype.card C.1.carrier : ℝ)) /
          (S.card : ℝ) +
        (∑ C ∈ S, (#(Finset.univ.filter fun y : C.1.carrier ↦
            T.fn C.1 y ≠ pluralityFun T x σ y.1) : ℝ) / (Fintype.card C.1.carrier : ℝ)) /
          (S.card : ℝ) = 1 := by
      rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_congr rfl hsplit, Finset.sum_const,
        nsmul_eq_mul, mul_one, div_self (ne_of_gt hSposR)]
    have hagree' : 1 - gamma d ≤
        (∑ C ∈ S, (#(Finset.univ.filter fun y : C.1.carrier ↦
            pluralityFun T x σ y.1 = T.fn C.1 y) : ℝ) / (Fintype.card C.1.carrier : ℝ)) /
          (S.card : ℝ) := by convert hagree using 2
    linarith
  let Good := S.filter fun C ↦
    cubeRelClose C.1 (T.fn C.1) (fun y ↦ pluralityFun T x σ y.1) (2 * gamma d)
  let Bad := S.filter fun C ↦
    ¬ cubeRelClose C.1 (T.fn C.1) (fun y ↦ pluralityFun T x σ y.1) (2 * gamma d)
  have hBad_le : (Bad.card : ℝ) ≤ (S.card : ℝ) / 2 := by
    have hmarkov : (Bad.card : ℝ) * (2 * gamma d) ≤ (S.card : ℝ) * gamma d := by
      calc
        (Bad.card : ℝ) * (2 * gamma d) = ∑ _C ∈ Bad, 2 * gamma d := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ C ∈ Bad, (#(Finset.univ.filter fun y : C.1.carrier ↦
              T.fn C.1 y ≠ pluralityFun T x σ y.1) : ℝ) / (Fintype.card C.1.carrier : ℝ) := by
              refine Finset.sum_le_sum fun C hC ↦ ?_
              have hnot := (Finset.mem_filter.mp hC).2
              rw [cubeRelClose_iff] at hnot
              have hlt : 2 * gamma d <
                  (#(Finset.univ.filter fun y : C.1.carrier ↦
                    T.fn C.1 y ≠ pluralityFun T x σ y.1) : ℝ) /
                  (Fintype.card C.1.carrier : ℝ) := not_le.mp hnot
              exact le_of_lt (by convert hlt using 2)
        _ ≤ ∑ C ∈ S, (#(Finset.univ.filter fun y : C.1.carrier ↦
              T.fn C.1 y ≠ pluralityFun T x σ y.1) : ℝ) / (Fintype.card C.1.carrier : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun _ _ _ ↦ by
                positivity
        _ ≤ (S.card : ℝ) * gamma d := by
              have := (div_le_iff₀ hSposR).mp hdis_avg; linarith
    nlinarith
  have hpart : (Good.card : ℝ) + (Bad.card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) (fun C ↦
      cubeRelClose C.1 (T.fn C.1) (fun y ↦ pluralityFun T x σ y.1) (2 * gamma d))
  have hGood_ge : (S.card : ℝ) / 2 ≤ (Good.card : ℝ) := by linarith
  have hGood_sub : Good ⊆ Finset.univ.filter fun C : cubesThrough F x ↦
      cubeRelClose C.1 (T.fn C.1) (fun y ↦ pluralityFun T x σ y.1) (2 * gamma d) :=
    fun C hC ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ C, (Finset.mem_filter.mp hC).2⟩
  have hclose : ε / 10 ≤ muThrough x (Finset.univ.filter fun C : cubesThrough F x ↦
      cubeRelClose C.1 (T.fn C.1) (fun y ↦ pluralityFun T x σ y.1) (2 * gamma d)) := by
    rw [muThrough_eq]
    have hNCpos : (0 : ℝ) < (Fintype.card (cubesThrough F x) : ℝ) := by
      rw [Fintype.card_congr (affThroughEquivLin x 3)]
      exact_mod_cast card_linSubspace_pos (F := F) (V := Fin n → F) (k := 3)
        (by rw [Module.finrank_fin_fun]; omega)
    have hS_eq : (S.card : ℝ) / (Fintype.card (cubesThrough F x) : ℝ) = muThrough x S :=
      (muThrough_eq x S).symm
    have hle_card : (Good.card : ℝ) ≤
        (#(Finset.univ.filter fun C : cubesThrough F x ↦
          cubeRelClose C.1 (T.fn C.1) (fun y ↦ pluralityFun T x σ y.1) (2 * gamma d)) : ℝ) := by
      exact_mod_cast Finset.card_le_card hGood_sub
    calc
      ε / 10 = (ε / 5) / 2 := by ring
      _ ≤ muThrough x S / 2 := by linarith
      _ = ((S.card : ℝ) / 2) / (Fintype.card (cubesThrough F x) : ℝ) := by rw [← hS_eq]; ring
      _ ≤ (Good.card : ℝ) / (Fintype.card (cubesThrough F x) : ℝ) :=
            div_le_div_of_nonneg_right hGood_ge (le_of_lt hNCpos)
      _ ≤ _ := div_le_div_of_nonneg_right hle_card (le_of_lt hNCpos)
  exact close_to_deg_d hn hd hq T hε (pluralityFun T x σ) x (by convert hclose using 2)

/-- Helper for `gxsigma_exists`: if `T.fn C` is `√(gamma d)`-close to `f` on `C` and `f` agrees
with `g ∈ reedMuller F n d` outside a `9 * d * √(gamma d)` fraction of `C \ {x}`, then
`T.fn C = g|_C` identically by Schwartz–Zippel. -/
private lemma gxsigma_cube_eq_of_close [Fintype F] {n d : ℕ} (hd : 1 ≤ d)
    (hq : (11 * d) ^ 9 < Fintype.card F) (T : CubesTable F n d)
    (f g : (Fin n → F) → F) (hg_rm : g ∈ Cslib.Code.reedMuller F n d)
    (x : Fin n → F) (C : cubesThrough F x)
    (hclose : cubeRelClose C.1 (T.fn C.1) (fun y ↦ f y.1) (Real.sqrt (gamma d)))
    [Fintype {y : Fin n → F // y ≠ x}]
    [DecidablePred fun y : {y : Fin n → F // y ≠ x} ↦ y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1]
    (hCfg :
      (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
        y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) / ((Fintype.card F ^ 3 - 1 : ℕ) : ℝ) ≤
        9 * (d : ℝ) * Real.sqrt (gamma d)) :
    ∀ y : C.1.carrier, T.fn C.1 y = g y.1 := by
  classical
  set q := Fintype.card F
  obtain ⟨hq_ge, hqR, hqposR, hdR, hγpos, hqbigR, hq3_gt1, hdB3⟩ := gxsigma_params hd hq
  have hsqγpos : 0 < Real.sqrt (gamma d) := Real.sqrt_pos.mpr hγpos
  have hCcl := (cubeRelClose_iff C.1 (T.fn C.1) (fun y ↦ f y.1) (Real.sqrt (gamma d))).mp hclose
  have hCfg' : (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
      y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) / ((q ^ 3 - 1 : ℕ) : ℝ) ≤
      9 * (d : ℝ) * Real.sqrt (gamma d) := by convert hCfg using 2
  by_contra hne_fun
  have hne : T.fn C.1 ≠ (fun y : C.1.carrier ↦ g y.1) := fun h ↦ hne_fun (congrFun h)
  have hsz := schwartz_zippel_affSubspace_frac C.1 (T.isDegLe C.1)
    (IsDegLeOnAffSubspace.of_reedMuller hg_rm C.1.carrier) hne
  have hcardC : Fintype.card C.1.carrier = q ^ 3 := by
    simpa [Nat.card_eq_fintype_card] using natCard_affSubspace_points C.1
  have hCpos : (0 : ℝ) < (Fintype.card C.1.carrier : ℝ) := by rw [hcardC]; positivity
  have hdis_le : #(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ g y.1) ≤
      #(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ f y.1) +
      #(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
        y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) + 1 := by
    let S1 := Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ f y.1
    let S2 := Finset.univ.filter fun y : C.1.carrier ↦ y.1 ≠ x ∧ f y.1 ≠ g y.1
    let S3 : Finset C.1.carrier := {⟨x, C.2⟩}
    have hsub : (Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ g y.1) ⊆ S1 ∪ S2 ∪ S3 := by
      intro y hy
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, S1, S2, S3] at hy ⊢
      by_cases h1 : T.fn C.1 y ≠ f y.1
      · exact Or.inl (Or.inl h1)
      · push Not at h1
        by_cases h2 : y.1 = x
        · exact Or.inr (Subtype.ext h2)
        · exact Or.inl (Or.inr ⟨h2, fun hfg ↦ hy (h1.trans hfg)⟩)
    have hS2_eq : S2.card = #(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
        y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) := by
      refine Finset.card_bij (fun y hy ↦ ⟨y.1, (Finset.mem_filter.mp hy).2.1⟩)
        (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2, (Finset.mem_filter.mp hy).2.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : {y : Fin n → F // y ≠ x} ↦ z.1) h))
        (fun y hy ↦ ⟨⟨y.1, (Finset.mem_filter.mp hy).2.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2, (Finset.mem_filter.mp hy).2.2⟩, rfl⟩)
    calc
      #(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ g y.1)
          ≤ (S1 ∪ S2 ∪ S3).card := Finset.card_le_card hsub
      _ ≤ (S1 ∪ S2).card + S3.card := Finset.card_union_le _ _
      _ ≤ S1.card + S2.card + 1 := by
            have := Finset.card_union_le S1 S2
            simp only [S3, Finset.card_singleton]; omega
      _ = _ := by rw [hS2_eq]
  have hdis_frac : (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ g y.1) : ℝ) /
      (Fintype.card C.1.carrier : ℝ) ≤
      Real.sqrt (gamma d) + 9 * (d : ℝ) * Real.sqrt (gamma d) + 1 / (q : ℝ) ^ 3 := by
    have hcast : (Fintype.card C.1.carrier : ℝ) = (q : ℝ) ^ 3 := by rw [hcardC]; push_cast; rfl
    have h1 : (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ f y.1) : ℝ) /
        (Fintype.card C.1.carrier : ℝ) ≤ Real.sqrt (gamma d) := by convert hCcl using 2
    have h2 : (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
          y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) / (Fintype.card C.1.carrier : ℝ) ≤
        9 * (d : ℝ) * Real.sqrt (gamma d) := by
      have hq3le : ((q ^ 3 - 1 : ℕ) : ℝ) ≤ (Fintype.card C.1.carrier : ℝ) := by
        rw [hcardC]; exact_mod_cast Nat.sub_le (q ^ 3) 1
      exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (by exact_mod_cast hdB3) hq3le) hCfg'
    have hdisR : (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ g y.1) : ℝ) ≤
        (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ f y.1) : ℝ) +
        (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
          y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) + 1 := by exact_mod_cast hdis_le
    calc
      (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ g y.1) : ℝ) /
          (Fintype.card C.1.carrier : ℝ)
          ≤ ((#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ f y.1) : ℝ) +
              (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
                y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) + 1) /
              (Fintype.card C.1.carrier : ℝ) := div_le_div_of_nonneg_right hdisR (le_of_lt hCpos)
      _ = (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ f y.1) : ℝ) /
            (Fintype.card C.1.carrier : ℝ) +
          (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
            y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) / (Fintype.card C.1.carrier : ℝ) +
          1 / (q : ℝ) ^ 3 := by rw [add_div, add_div, hcast]
      _ ≤ _ := by linarith only [h1, h2]
  have hsum1 : (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y = g y.1) : ℝ) /
        (Fintype.card C.1.carrier : ℝ) +
      (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ g y.1) : ℝ) /
        (Fintype.card C.1.carrier : ℝ) = 1 := by
    have htotC := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset C.1.carrier))
      (fun y ↦ T.fn C.1 y = g y.1)
    rw [Finset.card_univ] at htotC
    have htotR : (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y = g y.1) : ℝ) +
        (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ g y.1) : ℝ) =
        (Fintype.card C.1.carrier : ℝ) := by exact_mod_cast htotC
    rw [← add_div, htotR, div_self (ne_of_gt hCpos)]
  have h10 : Real.sqrt (gamma d) + 9 * (d : ℝ) * Real.sqrt (gamma d) ≤ 1 / 3 := by
    have h1 : Real.sqrt (gamma d) + 9 * (d : ℝ) * Real.sqrt (gamma d) ≤
        10 * (d : ℝ) * Real.sqrt (gamma d) := by nlinarith only [hdR, hsqγpos]
    have h2 : (10 * (d : ℝ) * Real.sqrt (gamma d)) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hγpos), gamma_eq]
      have hrew : (10 : ℝ) ^ 2 * (d : ℝ) ^ 2 * (1 / (1000 * (d : ℝ) ^ 3)) =
          1 / (10 * (d : ℝ)) := by field_simp; ring
      have h9 : (1 / 3 : ℝ) ^ 2 = 1 / 9 := by norm_num
      rw [hrew, h9, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hdR]
    have hnn : 0 ≤ 10 * (d : ℝ) * Real.sqrt (gamma d) := by positivity
    nlinarith only [h1, h2, hnn]
  have hdq_small : (d : ℝ) / (q : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hqposR (by norm_num)]
    have : (d : ℝ) ≤ (d : ℝ) ^ 9 := le_self_pow₀ hdR (by omega)
    linarith only [hqbigR, this]
  have hq3_small : 1 / (q : ℝ) ^ 3 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (q : ℝ) ≤ (q : ℝ) ^ 3 := le_self_pow₀ (by linarith only [hqR]) (by omega)
    linarith only [hqR, this]
  have hsz' : (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y = g y.1) : ℝ) /
      (Fintype.card C.1.carrier : ℝ) ≤ (d : ℝ) / (q : ℝ) := by convert hsz using 2
  linarith only [hdis_frac, hsum1, h10, hdq_small, hq3_small, hsz']

/-- Step 1 of `gxsigma_exists`: Markov on `local_agree` shows at least a `1 - √(gamma d)`
fraction of `C ∈ C_{x,σ}` are `√(gamma d)`-close to `pluralityFun T x σ`. -/
private lemma gxsigma_close_cubes_card [Fintype F] {n d : ℕ} (hd : 1 ≤ d)
    (T : CubesTable F n d) {ε : ℝ} (hεpos : 0 < ε) (x : Fin n → F) (σ : F)
    (hex : IsExcellent T ε x σ)
    [DecidablePred fun C : cubesThrough F x ↦
      cubeRelClose C.1 (T.fn C.1) (fun y ↦ pluralityFun T x σ y.1) (Real.sqrt (gamma d))] :
    (1 - Real.sqrt (gamma d)) * ((cubesWithVal T x σ).card : ℝ) ≤
      (#((cubesWithVal T x σ).filter fun C ↦
        cubeRelClose C.1 (T.fn C.1) (fun y ↦ pluralityFun T x σ y.1)
          (Real.sqrt (gamma d))) : ℝ) := by
  classical
  have hγpos : 0 < gamma d := gamma_pos hd
  set S := cubesWithVal T x σ
  set f := pluralityFun T x σ
  have hμS : ε / 5 ≤ muThrough x S := ((isExcellent_iff T ε x σ).mp hex).1
  have hS_ne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have h0 : muThrough x S = 0 := by rw [muThrough_eq, hemp]; simp
    linarith
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS_ne
  let ℱ := S.filter fun C ↦ cubeRelClose C.1 (T.fn C.1) (fun y ↦ f y.1) (Real.sqrt (gamma d))
  have hagree := local_agree T hεpos x σ hex
  have hdis_avg : (∑ C ∈ S, (#(Finset.univ.filter fun y : C.1.carrier ↦
        T.fn C.1 y ≠ f y.1) : ℝ) / (Fintype.card C.1.carrier : ℝ)) / (S.card : ℝ) ≤ gamma d := by
    have hsplit : ∀ C ∈ S,
        (#(Finset.univ.filter fun y : C.1.carrier ↦ f y.1 = T.fn C.1 y) : ℝ) /
            (Fintype.card C.1.carrier : ℝ) +
        (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ f y.1) : ℝ) /
            (Fintype.card C.1.carrier : ℝ) = 1 := fun C _ ↦ by
      have hpos : (0 : ℝ) < (Fintype.card C.1.carrier : ℝ) := by
        exact_mod_cast Fintype.card_pos_iff.mpr ⟨(⟨x, C.2⟩ : C.1.carrier)⟩
      have hsym : (Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ f y.1) =
          Finset.univ.filter fun y : C.1.carrier ↦ ¬ (f y.1 = T.fn C.1 y) := by
        ext y; simp [ne_comm]
      rw [hsym, ← add_div]
      have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset C.1.carrier))
        (fun y ↦ f y.1 = T.fn C.1 y)
      rw [Finset.card_univ] at hc
      have hcR : (#(Finset.univ.filter fun y : C.1.carrier ↦ f y.1 = T.fn C.1 y) : ℝ) +
          (#(Finset.univ.filter fun y : C.1.carrier ↦ ¬ (f y.1 = T.fn C.1 y)) : ℝ) =
          (Fintype.card C.1.carrier : ℝ) := by exact_mod_cast hc
      rw [hcR, div_self (ne_of_gt hpos)]
    have hsum1 : (∑ C ∈ S, (#(Finset.univ.filter fun y : C.1.carrier ↦ f y.1 = T.fn C.1 y) : ℝ) /
            (Fintype.card C.1.carrier : ℝ)) / (S.card : ℝ) +
        (∑ C ∈ S, (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ f y.1) : ℝ) /
            (Fintype.card C.1.carrier : ℝ)) / (S.card : ℝ) = 1 := by
      rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_congr rfl hsplit, Finset.sum_const,
        nsmul_eq_mul, mul_one, div_self (ne_of_gt hSposR)]
    have hagree' : 1 - gamma d ≤
        (∑ C ∈ S, (#(Finset.univ.filter fun y : C.1.carrier ↦ f y.1 = T.fn C.1 y) : ℝ) /
            (Fintype.card C.1.carrier : ℝ)) / (S.card : ℝ) := by convert hagree using 2
    linarith only [hsum1, hagree']
  let Bad := S.filter fun C ↦ ¬ cubeRelClose C.1 (T.fn C.1) (fun y ↦ f y.1) (Real.sqrt (gamma d))
  have hBad_markov : (Bad.card : ℝ) * Real.sqrt (gamma d) ≤ (S.card : ℝ) * gamma d := by
    calc
      (Bad.card : ℝ) * Real.sqrt (gamma d) = ∑ _C ∈ Bad, Real.sqrt (gamma d) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ C ∈ Bad, (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ f y.1) : ℝ) /
            (Fintype.card C.1.carrier : ℝ) := by
            refine Finset.sum_le_sum fun C hC ↦ ?_
            have hnot := (Finset.mem_filter.mp hC).2
            rw [cubeRelClose_iff] at hnot
            have hlt := not_le.mp hnot
            exact le_of_lt (by convert hlt using 2)
      _ ≤ ∑ C ∈ S, (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ f y.1) : ℝ) /
            (Fintype.card C.1.carrier : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun _ _ _ ↦ by
              positivity
      _ ≤ (S.card : ℝ) * gamma d := by
            have := (div_le_iff₀ hSposR).mp hdis_avg; linarith only [this]
  have hBad_le : (Bad.card : ℝ) ≤ Real.sqrt (gamma d) * (S.card : ℝ) := by
    have hsq : Real.sqrt (gamma d) * Real.sqrt (gamma d) = gamma d :=
      Real.mul_self_sqrt (le_of_lt hγpos)
    have hsqpos : 0 < Real.sqrt (gamma d) := Real.sqrt_pos.mpr hγpos
    nlinarith only [hBad_markov, hsq, hsqpos]
  have hpart : (ℱ.card : ℝ) + (Bad.card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) (fun C ↦
      cubeRelClose C.1 (T.fn C.1) (fun y ↦ f y.1) (Real.sqrt (gamma d)))
  have hres : (1 - Real.sqrt (gamma d)) * (S.card : ℝ) ≤ (ℱ.card : ℝ) := by
    linarith only [hBad_le, hpart]
  dsimp only [ℱ, f] at hres
  convert hres

/-- Step 2 of `gxsigma_exists`: `G₃` sampling transfers global proximity `dist(f, g) ≤ 4 d γ` to
average cube-error `≤ 9 d γ` over any cube family `ℱ` of measure `≥ ε / 10`. -/
private lemma gxsigma_g3_err_bound [Fintype F] [DecidableEq F] {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d)
    (hq : (11 * d) ^ 9 < Fintype.card F) {ε : ℝ}
    (hε : 10 ^ 7 * (d : ℝ) ^ 6 / (Fintype.card F : ℝ) ≤ ε)
    (f g : (Fin n → F) → F) (x : Fin n → F) (ℱ : Finset (cubesThrough F x))
    (hμℱ_lb : ε / 10 ≤ muThrough x ℱ)
    [Fintype {y : Fin n → F // y ≠ x}]
    [∀ C : cubesThrough F x,
      DecidablePred fun y : {y : Fin n → F // y ≠ x} ↦ y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1]
    (hdist :
      (#(Finset.univ.filter fun z : Fin n → F ↦ f z ≠ g z) : ℝ) /
        (Fintype.card (Fin n → F) : ℝ) ≤ 4 * (d : ℝ) * gamma d) :
    (∑ C ∈ ℱ, (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
        y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ)) /
      ((ℱ.card : ℝ) * ((Fintype.card F ^ 3 - 1 : ℕ) : ℝ)) ≤ 9 * (d : ℝ) * gamma d := by
  classical
  set q := Fintype.card F
  obtain ⟨hq_ge, hqR, hqposR, hdR, hγpos, -, hq3_gt1, hdB3⟩ := gxsigma_params hd hq
  have hεpos : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have hμℱ_pos : 0 < muThrough x ℱ := by linarith only [hεpos, hμℱ_lb]
  have hℱ_ne : ℱ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have h0 : muThrough x ℱ = 0 := by rw [muThrough_eq, hemp]; simp
    linarith only [hμℱ_pos, h0]
  obtain ⟨hreg3, hsv3⟩ := secondSingularValue_G3 (F := F) (m := n) (by omega) x
  have hdA3 : 0 < Fintype.card (LinSubspace F (Fin (n - 1) → F) 2) :=
    card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
  have hqn_card : Fintype.card (Fin n → F) = q ^ n := by rw [Fintype.card_fun, Fintype.card_fin]
  have hcard_punc : Fintype.card {y : Fin n → F // y ≠ x} = q ^ n - 1 := by
    have hc := Fintype.card_subtype_compl (fun y : Fin n → F ↦ y = x)
    have h1 : Fintype.card {y : Fin n → F // y = x} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨x, rfl⟩, fun ⟨_, hy⟩ ↦ Subtype.ext hy⟩
    rw [hc, hqn_card, h1]
  have hqn_ge2 : 2 ≤ q ^ n := by
    calc 2 ≤ q ^ 1 := by rw [pow_one]; omega
      _ ≤ q ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have hAerr_le : (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦ f y.1 ≠ g y.1) : ℝ) /
      (Fintype.card {y : Fin n → F // y ≠ x} : ℝ) ≤ 8 * (d : ℝ) * gamma d := by
    have hsub : #(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦ f y.1 ≠ g y.1) ≤
        #(Finset.univ.filter fun z : Fin n → F ↦ f z ≠ g z) :=
      Finset.card_le_card_of_injOn Subtype.val
        (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
    have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
    have hdist' : (#(Finset.univ.filter fun z : Fin n → F ↦ f z ≠ g z) : ℝ) ≤
        4 * (d : ℝ) * gamma d * (q : ℝ) ^ n := by
      have hcast : (Fintype.card (Fin n → F) : ℝ) = (q : ℝ) ^ n := by rw [hqn_card]; push_cast; rfl
      have hd1 : (#(Finset.univ.filter fun z : Fin n → F ↦ f z ≠ g z) : ℝ) / (q : ℝ) ^ n ≤
          4 * (d : ℝ) * gamma d := by rw [← hcast]; convert hdist using 2
      exact (div_le_iff₀ hqn_pos).mp hd1
    have hden_ratio : (q : ℝ) ^ n ≤ 2 * (Fintype.card {y : Fin n → F // y ≠ x} : ℝ) := by
      rw [hcard_punc, Nat.cast_sub (by omega : 1 ≤ q ^ n), Nat.cast_pow, Nat.cast_one]
      have : (2 : ℝ) ≤ (q : ℝ) ^ n := by exact_mod_cast hqn_ge2
      linarith only [this]
    have hpunc_pos : (0 : ℝ) < (Fintype.card {y : Fin n → F // y ≠ x} : ℝ) := by
      rw [hcard_punc]
      exact_mod_cast (by omega : 0 < q ^ n - 1)
    rw [div_le_iff₀ hpunc_pos]
    have hsub' : (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦ f y.1 ≠ g y.1) : ℝ) ≤
        (#(Finset.univ.filter fun z : Fin n → F ↦ f z ≠ g z) : ℝ) := by exact_mod_cast hsub
    have hsubR : (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦ f y.1 ≠ g y.1) : ℝ) ≤
        4 * (d : ℝ) * gamma d * (q : ℝ) ^ n := hsub'.trans hdist'
    calc
      (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦ f y.1 ≠ g y.1) : ℝ)
          ≤ 4 * (d : ℝ) * gamma d * (q : ℝ) ^ n := hsubR
      _ ≤ 4 * (d : ℝ) * gamma d * (2 * (Fintype.card {y : Fin n → F // y ≠ x} : ℝ)) :=
            mul_le_mul_of_nonneg_left hden_ratio (by positivity)
      _ = 8 * (d : ℝ) * gamma d * (Fintype.card {y : Fin n → F // y ≠ x} : ℝ) := by ring
  have hsamp3 := bipartite_edge_sampling hreg3 hdA3 hdB3 ℱ hℱ_ne
    (fun (y : {y : Fin n → F // y ≠ x}) (_ : cubesThrough F x) ↦ f y.1 ≠ g y.1)
  have hlam3 : (1 / (q : ℝ)) / Real.sqrt (muThrough x ℱ) ≤ gamma d := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hμℱ_pos)]
    have hsq : (1 / (q : ℝ)) ^ 2 ≤ (gamma d * Real.sqrt (muThrough x ℱ)) ^ 2 := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hμℱ_pos), gamma_eq]
      have hμlb : 10 ^ 6 * (d : ℝ) ^ 6 / (q : ℝ) ≤ muThrough x ℱ := by
        have h10 : 10 ^ 6 * (d : ℝ) ^ 6 / (q : ℝ) = (10 ^ 7 * (d : ℝ) ^ 6 / (q : ℝ)) / 10 := by
          ring
        linarith only [hε, hμℱ_lb, h10]
      have h1 : (1 / (1000 * (d : ℝ) ^ 3)) ^ 2 * (10 ^ 6 * (d : ℝ) ^ 6 / (q : ℝ)) =
        1 / (q : ℝ) := by
        field_simp; ring
      have h2 : 1 / (q : ℝ) ^ 2 ≤ 1 / (q : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hqposR]; nlinarith only [hqR]
      calc
        1 / (q : ℝ) ^ 2 ≤ 1 / (q : ℝ) := h2
        _ = (1 / (1000 * (d : ℝ) ^ 3)) ^ 2 * (10 ^ 6 * (d : ℝ) ^ 6 / (q : ℝ)) := h1.symm
        _ ≤ (1 / (1000 * (d : ℝ) ^ 3)) ^ 2 * muThrough x ℱ :=
              mul_le_mul_of_nonneg_left hμlb (by positivity)
    nlinarith only [hsq, mul_nonneg (le_of_lt hγpos) (Real.sqrt_nonneg (muThrough x ℱ)),
      div_nonneg zero_le_one (le_of_lt hqposR)]
  have habs := (le_abs_self _).trans hsamp3
  have hμℱ_cast : (ℱ.card : ℝ) / (Fintype.card (cubesThrough F x) : ℝ) = muThrough x ℱ :=
    (muThrough_eq x ℱ).symm
  rw [hμℱ_cast] at habs
  have hp2_le : (∑ y : {y : Fin n → F // y ≠ x},
        if #(ℱ.filter fun C ↦ y.1 ∈ C.1.carrier) = 0 then (0 : ℝ)
        else (#(ℱ.filter fun C ↦ y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) /
          (#(ℱ.filter fun C ↦ y.1 ∈ C.1.carrier) : ℝ)) /
      (Fintype.card {y : Fin n → F // y ≠ x} : ℝ) ≤ 8 * (d : ℝ) * gamma d := by
    refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) hAerr_le
    calc
      _ ≤ ∑ y : {y : Fin n → F // y ≠ x}, if f y.1 ≠ g y.1 then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            by_cases hy : f y.1 ≠ g y.1
            · simp only [eq_true hy, ↓reduceIte]
              split_ifs with h0
              · exact zero_le_one
              · have hpos : (0 : ℝ) < (#(ℱ.filter fun C ↦ y.1 ∈ C.1.carrier) : ℝ) := by
                  exact_mod_cast Nat.pos_of_ne_zero h0
                rw [div_le_one hpos]
                exact_mod_cast Finset.card_le_card fun C hC ↦ by
                  simp only [Finset.mem_filter] at hC ⊢; exact ⟨hC.1, hC.2.1⟩
            · simp only [eq_false hy, ↓reduceIte]
              split_ifs
              · exact le_rfl
              · simp
      _ = _ := by rw [Finset.sum_boole]
  have hlam_le : secondSingularValue (fun (y : {y : Fin n → F // y ≠ x}) (C : cubesThrough F x) ↦
        y.1 ∈ C.1.carrier) (Fintype.card (LinSubspace F (Fin (n - 1) → F) 2)) /
        Real.sqrt (muThrough x ℱ) ≤ gamma d :=
    le_trans (div_le_div_of_nonneg_right (le_of_lt hsv3) (Real.sqrt_nonneg _)) hlam3
  have hγ_le_dγ : gamma d ≤ (d : ℝ) * gamma d := by nlinarith only [hdR, hγpos]
  have hres := ((sub_le_iff_le_add.mp habs).trans (add_le_add hlam_le (by convert hp2_le))).trans
    (by linarith only [hγ_le_dγ] : gamma d + 8 * (d : ℝ) * gamma d ≤ 9 * (d : ℝ) * gamma d)
  convert hres

/-- **Lemma `lm: gxsigma` (`main4.tex:546-568`)**:
for every excellent pair `(x, σ)` (`6 ≤ n`, `1 ≤ d`, `(11 * d) ^ 9 < q`, `10^7 * d^6 / q ≤ ε`),
there exists a degree-`≤ d` polynomial `g ∈ Cslib.Code.reedMuller F n d` agreeing identically with
`T(C)` on at least a `1 - 2 * √(gamma d)` fraction of cubes `C ∈ C_{x,σ}`. -/
theorem gxsigma_exists [Fintype F] [DecidableEq F] {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d)
    (hq : (11 * d) ^ 9 < Fintype.card F) (T : CubesTable F n d) {ε : ℝ}
    (hε : 10 ^ 7 * (d : ℝ) ^ 6 / (Fintype.card F : ℝ) ≤ ε)
    (x : Fin n → F) (σ : F) (hex : IsExcellent T ε x σ)
    [∀ C : cubesThrough F x, Fintype C.1.carrier] :
    ∃ g : (Fin n → F) → F, g ∈ Cslib.Code.reedMuller F n d ∧
      (1 - 2 * Real.sqrt (gamma d)) * ((cubesWithVal T x σ).card : ℝ) ≤
        (#((cubesWithVal T x σ).filter fun C ↦ ∀ y : C.1.carrier, T.fn C.1 y = g y.1) : ℝ) := by
  classical
  set q := Fintype.card F
  obtain ⟨hq_ge, -, -, hdR, hγpos, -, -, hdB3⟩ := gxsigma_params hd hq
  have hεpos : 0 < ε := lt_of_lt_of_le (by positivity) hε
  obtain ⟨g, hg_rm, hdist⟩ := gxsigma_close hn hd hq T hε x σ hex
  refine ⟨g, hg_rm, ?_⟩
  set S := cubesWithVal T x σ
  set f := pluralityFun T x σ
  have hμS : ε / 5 ≤ muThrough x S := ((isExcellent_iff T ε x σ).mp hex).1
  have hS_ne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have h0 : muThrough x S = 0 := by rw [muThrough_eq, hemp]; simp
    linarith only [hεpos, hμS, h0]
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS_ne
  let ℱ := S.filter fun C ↦ cubeRelClose C.1 (T.fn C.1) (fun y ↦ f y.1) (Real.sqrt (gamma d))
  have hℱ_card : (1 - Real.sqrt (gamma d)) * (S.card : ℝ) ≤ (ℱ.card : ℝ) := by
    have h := gxsigma_close_cubes_card hd T hεpos x σ hex
    convert h using 2
  have hsqγ_lt_half : Real.sqrt (gamma d) ≤ 1 / 2 := by
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
    rw [gamma_eq]
    have : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hdR
    rw [div_le_iff₀ (by positivity)]; nlinarith only [this]
  have hℱ_ne : ℱ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hℱ_card
    nlinarith only [hℱ_card, hsqγ_lt_half, hSposR]
  have hℱposR : (0 : ℝ) < (ℱ.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hℱ_ne
  have hμℱ_lb : ε / 10 ≤ muThrough x ℱ := by
    rw [muThrough_eq]
    have hNCpos : (0 : ℝ) < (Fintype.card (cubesThrough F x) : ℝ) := by
      rw [Fintype.card_congr (affThroughEquivLin x 3)]
      exact_mod_cast card_linSubspace_pos (F := F) (V := Fin n → F) (k := 3)
        (by rw [Module.finrank_fin_fun]; omega)
    have hS_eq : (S.card : ℝ) / (Fintype.card (cubesThrough F x) : ℝ) = muThrough x S :=
      (muThrough_eq x S).symm
    calc
      ε / 10 = (1 / 2) * (ε / 5) := by ring
      _ ≤ (1 - Real.sqrt (gamma d)) * muThrough x S := by nlinarith only [hsqγ_lt_half, hμS, hεpos]
      _ = ((1 - Real.sqrt (gamma d)) * (S.card : ℝ)) / (Fintype.card (cubesThrough F x) : ℝ) := by
            rw [← hS_eq]; ring
      _ ≤ (ℱ.card : ℝ) / (Fintype.card (cubesThrough F x) : ℝ) :=
            div_le_div_of_nonneg_right hℱ_card (le_of_lt hNCpos)
  have hp1_le : (∑ C ∈ ℱ, (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
        y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ)) /
      ((ℱ.card : ℝ) * ((q ^ 3 - 1 : ℕ) : ℝ)) ≤ 9 * (d : ℝ) * gamma d := by
    have h := gxsigma_g3_err_bound hn hd hq hε f g x ℱ hμℱ_lb hdist
    convert h using 3
  let ℱgood := ℱ.filter fun C ↦
    (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
      y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) / ((q ^ 3 - 1 : ℕ) : ℝ) ≤
      9 * (d : ℝ) * Real.sqrt (gamma d)
  have hℱgood_card : (1 - Real.sqrt (gamma d)) * (ℱ.card : ℝ) ≤ (ℱgood.card : ℝ) := by
    let ℱbad := ℱ.filter fun C ↦
      9 * (d : ℝ) * Real.sqrt (gamma d) <
        (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
          y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) / ((q ^ 3 - 1 : ℕ) : ℝ)
    have hpart : (ℱgood.card : ℝ) + (ℱbad.card : ℝ) = (ℱ.card : ℝ) := by
      have h := Finset.card_filter_add_card_filter_not (s := ℱ) (fun C ↦
        (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
          y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) / ((q ^ 3 - 1 : ℕ) : ℝ) ≤
          9 * (d : ℝ) * Real.sqrt (gamma d))
      have hnat : ℱgood.card + ℱbad.card = ℱ.card := by simpa only [not_le, ℱgood, ℱbad] using h
      exact_mod_cast hnat
    have hq3pos : (0 : ℝ) < ((q ^ 3 - 1 : ℕ) : ℝ) := by exact_mod_cast hdB3
    have hmarkov : (ℱbad.card : ℝ) * (9 * (d : ℝ) * Real.sqrt (gamma d)) ≤
        (ℱ.card : ℝ) * (9 * (d : ℝ) * gamma d) := by
      calc
        (ℱbad.card : ℝ) * (9 * (d : ℝ) * Real.sqrt (gamma d))
            = ∑ _C ∈ ℱbad, 9 * (d : ℝ) * Real.sqrt (gamma d) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ C ∈ ℱbad, (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
              y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) / ((q ^ 3 - 1 : ℕ) : ℝ) :=
              Finset.sum_le_sum fun C hC ↦ le_of_lt (Finset.mem_filter.mp hC).2
        _ ≤ ∑ C ∈ ℱ, (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
              y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) / ((q ^ 3 - 1 : ℕ) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ ℱ) fun _ _ _ ↦ by
                positivity
        _ = (∑ C ∈ ℱ, (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
              y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ)) / ((q ^ 3 - 1 : ℕ) : ℝ) :=
              (Finset.sum_div _ _ _).symm
        _ ≤ (ℱ.card : ℝ) * (9 * (d : ℝ) * gamma d) := by
              have h1 := (div_le_iff₀ (mul_pos hℱposR hq3pos)).mp hp1_le
              rw [div_le_iff₀ hq3pos]; linarith only [h1]
    have hsq : Real.sqrt (gamma d) * Real.sqrt (gamma d) = gamma d :=
      Real.mul_self_sqrt (le_of_lt hγpos)
    have hbad_le : (ℱbad.card : ℝ) ≤ Real.sqrt (gamma d) * (ℱ.card : ℝ) := by
      have hpos : 0 < 9 * (d : ℝ) * Real.sqrt (gamma d) := by positivity
      have hrew : (ℱ.card : ℝ) * (9 * (d : ℝ) * gamma d) =
          (Real.sqrt (gamma d) * (ℱ.card : ℝ)) * (9 * (d : ℝ) * Real.sqrt (gamma d)) := by
        calc
          (ℱ.card : ℝ) * (9 * (d : ℝ) * gamma d)
              = (ℱ.card : ℝ) * (9 * (d : ℝ) * (Real.sqrt (gamma d) * Real.sqrt (gamma d))) := by
                rw [hsq]
          _ = (Real.sqrt (gamma d) * (ℱ.card : ℝ)) * (9 * (d : ℝ) * Real.sqrt (gamma d)) := by ring
      rw [hrew] at hmarkov
      exact le_of_mul_le_mul_right hmarkov hpos
    linarith only [hpart, hbad_le]
  have hℱgood_sub : ℱgood ⊆ S.filter fun C ↦ ∀ y : C.1.carrier, T.fn C.1 y = g y.1 := by
    intro C hC
    have hCℱ : C ∈ ℱ := (Finset.mem_filter.mp hC).1
    have hCS : C ∈ S := (Finset.mem_filter.mp hCℱ).1
    refine Finset.mem_filter.mpr ⟨hCS, gxsigma_cube_eq_of_close hd hq T f g hg_rm x C
      (Finset.mem_filter.mp hCℱ).2 (by convert (Finset.mem_filter.mp hC).2 using 2)⟩
  have hcard_le : (ℱgood.card : ℝ) ≤
      (#(S.filter fun C ↦ ∀ y : C.1.carrier, T.fn C.1 y = g y.1) : ℝ) := by
    exact_mod_cast Finset.card_le_card hℱgood_sub
  calc
    (1 - 2 * Real.sqrt (gamma d)) * (S.card : ℝ)
        ≤ (1 - Real.sqrt (gamma d)) ^ 2 * (S.card : ℝ) := by
          nlinarith only [sq_nonneg (Real.sqrt (gamma d)), hSposR]
    _ = (1 - Real.sqrt (gamma d)) * ((1 - Real.sqrt (gamma d)) * (S.card : ℝ)) := by ring
    _ ≤ (1 - Real.sqrt (gamma d)) * (ℱ.card : ℝ) :=
          mul_le_mul_of_nonneg_left hℱ_card (by linarith only [hsqγ_lt_half])
    _ ≤ (ℱgood.card : ℝ) := hℱgood_card
    _ ≤ (#(S.filter fun C ↦ ∀ y : C.1.carrier, T.fn C.1 y = g y.1) : ℝ) := hcard_le

/-- Canonical degree-`≤ d` local polynomial $g_{x,\sigma}$ (`main4.tex:570`). -/
noncomputable def localPoly [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) : (Fin n → F) → F := by
  classical
  exact if h : ∃ g : (Fin n → F) → F, g ∈ Cslib.Code.reedMuller F n d ∧
      (1 - 2 * Real.sqrt (gamma d)) * ((cubesWithVal T x σ).card : ℝ) ≤
        (#((cubesWithVal T x σ).filter fun C ↦ ∀ y : C.1.carrier, T.fn C.1 y = g y.1) : ℝ)
    then h.choose else 0

/-- The agreeing family $\mathcal{F}_{x,\sigma} = \{C \in \mathcal{C}_{x,\sigma} \mid
T(C) = g_{x,\sigma}|_C\}$ (`main4.tex:570`). -/
noncomputable def agreeCubes [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) : Finset (cubesThrough F x) := by
  classical
  exact (cubesWithVal T x σ).filter fun C ↦ ∀ y : C.1.carrier, T.fn C.1 y = localPoly T x σ y.1

/-- The disagreeing family $\mathcal{D}_{x,\sigma} = \mathcal{C}_{x,\sigma} \setminus
\mathcal{F}_{x,\sigma}$ (`main4.tex:570`). -/
noncomputable def disagreeCubes [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) : Finset (cubesThrough F x) := by
  classical
  exact cubesWithVal T x σ \ agreeCubes T x σ

/-- Membership characterization for `agreeCubes T x σ`. -/
theorem mem_agreeCubes [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) (C : cubesThrough F x) :
    C ∈ agreeCubes T x σ ↔
      C ∈ cubesWithVal T x σ ∧ ∀ y : C.1.carrier, T.fn C.1 y = localPoly T x σ y.1 := by
  classical
  unfold agreeCubes
  simp

/-- Membership characterization for `disagreeCubes T x σ`. -/
theorem mem_disagreeCubes [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) (C : cubesThrough F x) :
    C ∈ disagreeCubes T x σ ↔ C ∈ cubesWithVal T x σ ∧ C ∉ agreeCubes T x σ := by
  classical
  unfold disagreeCubes
  simp

/-- `agreeCubes T x σ` is a subset of `cubesWithVal T x σ`. -/
theorem agreeCubes_subset [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) : agreeCubes T x σ ⊆ cubesWithVal T x σ := fun C hC ↦
  ((mem_agreeCubes T x σ C).mp hC).1

/-- `disagreeCubes T x σ` is a subset of `cubesWithVal T x σ`. -/
theorem disagreeCubes_subset [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) : disagreeCubes T x σ ⊆ cubesWithVal T x σ := fun C hC ↦
  ((mem_disagreeCubes T x σ C).mp hC).1

/-- `agreeCubes T x σ` and `disagreeCubes T x σ` are disjoint. -/
theorem disjoint_agreeCubes_disagreeCubes [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) : Disjoint (agreeCubes T x σ) (disagreeCubes T x σ) := by
  rw [Finset.disjoint_left]
  intro C h1 h2
  exact ((mem_disagreeCubes T x σ C).mp h2).2 h1

/-- `agreeCubes T x σ ∪ disagreeCubes T x σ = cubesWithVal T x σ`. -/
theorem agreeCubes_union_disagreeCubes [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) [DecidableEq (cubesThrough F x)] :
    agreeCubes T x σ ∪ disagreeCubes T x σ = cubesWithVal T x σ := by
  classical
  ext C
  simp only [Finset.mem_union, mem_agreeCubes, mem_disagreeCubes]
  tauto

/-- For every excellent `(x, σ)`, `localPoly T x σ ∈ Cslib.Code.reedMuller F n d` and
`muThrough x (agreeCubes T x σ) ≥ (1 - 2 * √(gamma d)) * muThrough x (cubesWithVal T x σ)`. -/
theorem localPoly_spec [Fintype F] {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d)
    (hq : (11 * d) ^ 9 < Fintype.card F) (T : CubesTable F n d) {ε : ℝ}
    (hε : 10 ^ 7 * (d : ℝ) ^ 6 / (Fintype.card F : ℝ) ≤ ε)
    (x : Fin n → F) (σ : F) (hex : IsExcellent T ε x σ) :
    localPoly T x σ ∈ Cslib.Code.reedMuller F n d ∧
    (1 - 2 * Real.sqrt (gamma d)) * muThrough x (cubesWithVal T x σ) ≤
      muThrough x (agreeCubes T x σ) := by
  classical
  have hex_g := gxsigma_exists hn hd hq T hε x σ hex
  have hpoly : localPoly T x σ = hex_g.choose := by
    unfold localPoly
    simp only [hex_g, ↓reduceDIte]
  have hspec := hex_g.choose_spec
  refine ⟨hpoly ▸ hspec.1, ?_⟩
  rw [muThrough_eq, muThrough_eq]
  have hNCpos : (0 : ℝ) < (Fintype.card (cubesThrough F x) : ℝ) := by
    rw [Fintype.card_congr (affThroughEquivLin x 3)]
    exact_mod_cast card_linSubspace_pos (F := F) (V := Fin n → F) (k := 3)
      (by rw [Module.finrank_fin_fun]; omega)
  have hcard : (#((cubesWithVal T x σ).filter fun C ↦
      ∀ y : C.1.carrier, T.fn C.1 y = hex_g.choose y.1) : ℝ) = ((agreeCubes T x σ).card : ℝ) :=
    congrArg Nat.cast (congrArg Finset.card (by
      ext C; simp only [Finset.mem_filter, mem_agreeCubes, hpoly]))
  rw [← mul_div_assoc, ← hcard]
  exact div_le_div_of_nonneg_right hspec.2 (le_of_lt hNCpos)

/-- **Measure ratio of $\mathcal{D}_{x,\sigma}$ to $\mathcal{F}_{x,\sigma}$ (`main4.tex:570`)**:
for every excellent `(x, σ)`, `μ_x(D_{x,σ}) ≤ √(5 * gamma d) * μ_x(F_{x,σ})`. -/
theorem mu_disagreeCubes_le [Fintype F] {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d)
    (hq : (11 * d) ^ 9 < Fintype.card F) (T : CubesTable F n d) {ε : ℝ}
    (hε : 10 ^ 7 * (d : ℝ) ^ 6 / (Fintype.card F : ℝ) ≤ ε)
    (x : Fin n → F) (σ : F) (hex : IsExcellent T ε x σ) :
    muThrough x (disagreeCubes T x σ) ≤
      Real.sqrt (5 * gamma d) * muThrough x (agreeCubes T x σ) := by
  classical
  have hγpos : 0 < gamma d := gamma_pos hd
  have hμF_ge := (localPoly_spec hn hd hq T hε x σ hex).2
  have hsum : muThrough x (agreeCubes T x σ) + muThrough x (disagreeCubes T x σ) =
      muThrough x (cubesWithVal T x σ) := by
    rw [muThrough_eq, muThrough_eq, muThrough_eq, ← add_div]
    congr 1
    have hcard := Finset.card_union_of_disjoint (disjoint_agreeCubes_disagreeCubes T x σ)
    rw [agreeCubes_union_disagreeCubes T x σ] at hcard
    exact_mod_cast hcard.symm
  have hμS_nn : 0 ≤ muThrough x (cubesWithVal T x σ) := by rw [muThrough_eq]; positivity
  have hμD_le : muThrough x (disagreeCubes T x σ) ≤
      2 * Real.sqrt (gamma d) * muThrough x (cubesWithVal T x σ) := by linarith
  have hsq5 : Real.sqrt (5 * gamma d) = Real.sqrt 5 * Real.sqrt (gamma d) :=
    Real.sqrt_mul (by norm_num) (gamma d)
  have hsqγ_le : Real.sqrt (gamma d) ≤ 1 / 30 := by
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
    rw [gamma_eq]
    have : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hd)
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h2_le_sq5 : 2 ≤ Real.sqrt 5 * (1 - 2 * Real.sqrt (gamma d)) := by
    have h1 : (2 : ℝ) ^ 2 ≤ (Real.sqrt 5 * (1 - 2 * Real.sqrt (gamma d))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith
    have hnn : 0 ≤ Real.sqrt 5 * (1 - 2 * Real.sqrt (gamma d)) :=
      mul_nonneg (Real.sqrt_nonneg _) (by linarith)
    nlinarith
  have hratio : 2 * Real.sqrt (gamma d) ≤
      Real.sqrt (5 * gamma d) * (1 - 2 * Real.sqrt (gamma d)) := by
    rw [hsq5]
    have hsqγ_nn : 0 ≤ Real.sqrt (gamma d) := Real.sqrt_nonneg _
    nlinarith
  calc
    muThrough x (disagreeCubes T x σ)
        ≤ 2 * Real.sqrt (gamma d) * muThrough x (cubesWithVal T x σ) := hμD_le
    _ ≤ (Real.sqrt (5 * gamma d) * (1 - 2 * Real.sqrt (gamma d))) *
          muThrough x (cubesWithVal T x σ) :=
          mul_le_mul_of_nonneg_right hratio hμS_nn
    _ = Real.sqrt (5 * gamma d) *
          ((1 - 2 * Real.sqrt (gamma d)) * muThrough x (cubesWithVal T x σ)) := by ring
    _ ≤ Real.sqrt (5 * gamma d) * muThrough x (agreeCubes T x σ) :=
          mul_le_mul_of_nonneg_left hμF_ge (Real.sqrt_nonneg _)

end LocalPolySection

end Papers.arxiv_2211_09341
