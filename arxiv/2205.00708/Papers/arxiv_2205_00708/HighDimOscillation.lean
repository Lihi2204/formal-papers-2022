module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pandelis Dodos, Konstantinos Tyros,
   "Anticoncentration and Berry–Esseen bounds for random tensors", arXiv:2205.00708,
   https://arxiv.org/abs/2205.00708, DOI: https://doi.org/10.1007/s00440-023-01211-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.TensorConditionalLaw
public import Papers.arxiv_2205_00708.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Integration

/-!
# High-Dimensional Oscillation Bounds for Exchangeable Random Tensors

Fourth-moment and third-moment upper bounds on the oscillation parameter `tensorOsc` of
high-dimensional (`1 ≤ d`, `4 * d ≤ n`) exchangeable random tensors, covering bounded fourth
moments, dissociated random tensors, and dissociated `[4d - 2]`-subtensors (`arXiv:2205.00708v3`),
proved under standard Lean axioms. Mixture bounds and the concrete non-vacuity witness are in
`Papers.«arxiv-2205.00708».HighDimMixture`.

## Main declarations

- Fourth-moment oscillation bounds: `tensorOsc_le_of_fourth_moment` (Fact `f12.6`, `(e12.20)`),
  `tensorOsc_le_of_fourth_moment_one` (`(e3.8)`).
- Dissociated and subtensor-dissociated third-moment bounds: `tensorOsc_le_of_indep_pc`,
  `tensorOsc_le_of_dissociated_subtensor` (Remark `r12.8`), `tensorOsc_le_of_dissociated`
  (Proposition `p12.7` part (1), `(e12.21)`), `tensorOsc_le_of_dissociated_of_vanishingDiag`
  (`(e3.9)`), and `counterexample_p12_7_nonvanishing_diag`.

## Source correspondence

- `Tensors-v3.tex`:
  - `\label{subsec3.2}` (`\label{e3.7}`, `\label{e3.8}`, `\label{e3.9}`).
  - `\label{subsec12.2}`: Fact `\label{f12.6}` (`\label{e12.20}`), Proposition `\label{p12.7}`
    part (1) (`\label{e12.21}`, `\label{e12.23}`–`\label{e12.31}`), Remark `\label{r12.8}`.

## Formalization notes

- In Proposition `\label{p12.7}` (`\label{e12.21}`, `\label{e12.22}`), the proof (line 2837) uses
  `E[|X_i X_p|] ≤ K^{2/3}` for all `i, p ∈ [n]^d` where `K = E[|X_{(1,...,d)}|^3]`. Without
  vanishing diagonal (assumption `(\mathcal{A}2)`, as stated in Section `\label{subsubsec3.2.2}`
  and used in Corollary `\label{c12.9}`) or the uniform bound `∀ i, E[|X_i|^3] ≤ K`, the
  deterministic diagonal tensor `X_{(a,a)} = n^2` (`d = 2`, `n ≥ 8`) is exchangeable, symmetric,
  and dissociated yet violates `\label{e12.21}` (see `counterexample_p12_7_nonvanishing_diag`).
-/

public section

open MeasureTheory Finset
open scoped BigOperators ENNReal ProbabilityTheory

namespace Papers.arxiv_2205_00708

open ProbabilityTheory

/-! ## Combinatorial Fiber Counting and Exchangeability Invariance -/

section CombinatoricsAndExchangeability

variable {n d : ℕ}

private def sliceFinset (hd : 1 ≤ d) (j : Fin n) : Finset (Fin d → Fin n) :=
  Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j)

private def sliceTail (hd : 1 ≤ d) (i : Fin d → Fin n) : Fin (d - 1) → Fin n :=
  fun r ↦ i ⟨r.1 + 1, by omega⟩

private lemma eq_of_sliceTail_eq (hd : 1 ≤ d) {j : Fin n} {a b : Fin d → Fin n}
    (ha : a ∈ sliceFinset hd j) (hb : b ∈ sliceFinset hd j) (h : sliceTail hd a = sliceTail hd b) :
    a = b := funext fun r ↦ by
  by_cases hr : r.1 = 0
  · rw [show r = ⟨0, hd⟩ from Fin.ext hr, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
  · have hk := congrFun h ⟨r.1 - 1, by omega⟩
    dsimp only [sliceTail] at hk
    rw [show r = ⟨r.1 - 1 + 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hk

private lemma card_sliceFinset (hd : 1 ≤ d) (j : Fin n) :
    (sliceFinset hd j).card = n ^ (d - 1) := by
  let e : ↥(sliceFinset hd j) ≃ (Fin (d - 1) → Fin n) :=
    { toFun := fun i ↦ sliceTail hd i.1
      invFun := fun u ↦ ⟨fun r ↦ if h : r.1 = 0 then j else u ⟨r.1 - 1, by omega⟩, by
        simp [sliceFinset]⟩
      left_inv := fun i ↦ Subtype.ext (eq_of_sliceTail_eq hd (by simp [sliceFinset]) i.2
        (funext fun r ↦ by
          have hne : r.1 + 1 ≠ 0 := by omega
          simp only [sliceTail, hne, ↓reduceDIte]; exact congrArg i.1 (Fin.ext (by simp))))
      right_inv := fun u ↦ funext fun r ↦ by
        have hne : r.1 + 1 ≠ 0 := by omega
        simp only [sliceTail, hne, ↓reduceDIte]; exact congrArg u (Fin.ext (by simp)) }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] : (s.filter p).card + (s.filter fun x ↦ ¬p x).card = s.card := by
  simpa using Finset.sum_filter_add_sum_filter_not s p (fun _ ↦ (1 : ℕ))

private lemma card_not_inj_append_div_le (hn : 1 ≤ n) {m : ℕ} (k : ℕ) {p : Fin m → Fin n}
    (hp : Function.Injective p) :
    ((Finset.univ.filter (fun u : Fin k → Fin n ↦
        ¬Function.Injective (Fin.append p u))).card : ℝ) / (n : ℝ) ^ k
      ≤ ((m : ℝ) * (k : ℝ) + (k : ℝ) * ((k : ℝ) - 1) / 2) / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  induction k with
  | zero =>
    have hempty : Finset.univ.filter
        (fun u : Fin 0 → Fin n ↦ ¬Function.Injective (Fin.append p u)) = ∅ := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_not]
      intro a b hab
      rw [show a = Fin.castAdd 0 ⟨a.1, by omega⟩ from Fin.ext rfl,
        show b = Fin.castAdd 0 ⟨b.1, by omega⟩ from Fin.ext rfl,
        Fin.append_left, Fin.append_left] at hab
      exact Fin.ext (by simpa using congrArg Fin.val (hp hab))
    rw [hempty]; simp
  | succ r ih =>
    let BadNext := Finset.univ.filter (fun u : Fin (r + 1) → Fin n ↦
      ¬Function.Injective (Fin.append p u))
    let BadInit := Finset.univ.filter (fun u : Fin r → Fin n ↦
      ¬Function.Injective (Fin.append p u))
    let T₁ := BadNext.filter (fun u ↦ ¬Function.Injective (Fin.append p (Fin.init u)))
    let T₂ := BadNext.filter (fun u ↦ Function.Injective (Fin.append p (Fin.init u)))
    have hsplit : T₂.card + T₁.card = BadNext.card :=
      card_filter_add_card_filter_not BadNext
        (fun u ↦ Function.Injective (Fin.append p (Fin.init u)))
    have hT₁ : T₁.card ≤ BadInit.card * n := by
      simpa [Finset.card_product] using Finset.card_le_card_of_injOn
        (s := T₁) (t := BadInit ×ˢ (Finset.univ : Finset (Fin n)))
        (fun u ↦ (Fin.init u, u (Fin.last r)))
        (fun u hu ↦ Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ funext fun x ↦ Fin.lastCases (congrArg Prod.snd h)
          (fun y ↦ congrFun (congrArg Prod.fst h) y) x)
    have hT₂ : T₂.card ≤ (m + r) * n ^ r := by
      let S := (Finset.univ : Finset (Fin (m + r))).biUnion fun a ↦
        Finset.univ.filter (fun u : Fin (r + 1) → Fin n ↦
          u (Fin.last r) = Fin.append p (Fin.init u) a)
      have hsub : T₂ ⊆ S := by
        intro u hu
        obtain ⟨huB, hinit⟩ := Finset.mem_filter.mp hu
        have hni := (Finset.mem_filter.mp huB).2
        rw [Function.Injective] at hni; push Not at hni
        obtain ⟨x, y, hxy, hne⟩ := hni
        have hlt_eq : ∀ z : Fin (m + (r + 1)), (hz : z.1 < m + r) →
            Fin.append p u z = Fin.append p (Fin.init u) ⟨z.1, hz⟩ := fun z hz ↦ by
          by_cases hzm : z.1 < m
          · calc Fin.append p u z
                = Fin.append p u (Fin.castAdd (r + 1) ⟨z.1, hzm⟩) :=
                  congrArg (Fin.append p u) (Fin.ext rfl)
              _ = p ⟨z.1, hzm⟩ := Fin.append_left _ _ _
              _ = Fin.append p (Fin.init u) (Fin.castAdd r ⟨z.1, hzm⟩) :=
                  (Fin.append_left _ _ _).symm
              _ = Fin.append p (Fin.init u) ⟨z.1, hz⟩ :=
                  congrArg (Fin.append p (Fin.init u)) (Fin.ext rfl)
          · calc Fin.append p u z
                = Fin.append p u (Fin.natAdd m ⟨z.1 - m, by omega⟩) :=
                  congrArg (Fin.append p u) (Fin.ext (by dsimp; omega))
              _ = u ⟨z.1 - m, by omega⟩ := Fin.append_right _ _ _
              _ = Fin.init u ⟨z.1 - m, by omega⟩ := rfl
              _ = Fin.append p (Fin.init u) (Fin.natAdd m ⟨z.1 - m, by omega⟩) :=
                  (Fin.append_right _ _ _).symm
              _ = Fin.append p (Fin.init u) ⟨z.1, hz⟩ :=
                  congrArg (Fin.append p (Fin.init u)) (Fin.ext (by dsimp; omega))
        have heq_last : ∀ z : Fin (m + (r + 1)), z.1 = m + r →
            Fin.append p u z = u (Fin.last r) := fun z hz ↦
          (congrArg (Fin.append p u) (Fin.ext (by dsimp; omega) :
            z = Fin.natAdd m (Fin.last r))).trans (Fin.append_right _ _ _)
        by_cases hx : x.1 = m + r <;> by_cases hy : y.1 = m + r
        · exact (hne (Fin.ext (by omega))).elim
        · have hy' : y.1 < m + r := by omega
          rw [heq_last x hx, hlt_eq y hy'] at hxy
          exact Finset.mem_biUnion.mpr ⟨⟨y.1, hy'⟩, Finset.mem_univ _, by simp [hxy]⟩
        · have hx' : x.1 < m + r := by omega
          rw [hlt_eq x hx', heq_last y hy] at hxy
          exact Finset.mem_biUnion.mpr ⟨⟨x.1, hx'⟩, Finset.mem_univ _, by simp [hxy.symm]⟩
        · have hx' : x.1 < m + r := by omega
          have hy' : y.1 < m + r := by omega
          rw [hlt_eq x hx', hlt_eq y hy'] at hxy
          exact (hne (Fin.ext (by simpa using congrArg Fin.val (hinit hxy)))).elim
      have hcard_a : ∀ a : Fin (m + r), (Finset.univ.filter (fun u : Fin (r + 1) → Fin n ↦
          u (Fin.last r) = Fin.append p (Fin.init u) a)).card ≤ n ^ r := fun a ↦ by
        simpa [Fintype.card_fun] using Finset.card_le_card_of_injOn
          (s := Finset.univ.filter (fun u : Fin (r + 1) → Fin n ↦
            u (Fin.last r) = Fin.append p (Fin.init u) a))
          (t := (Finset.univ : Finset (Fin r → Fin n))) Fin.init (fun _ _ ↦ Finset.mem_univ _)
          (fun u₁ hu₁ u₂ hu₂ h ↦ funext fun x ↦ Fin.lastCases
            (by rw [(Finset.mem_filter.mp hu₁).2, (Finset.mem_filter.mp hu₂).2, h])
            (fun y ↦ congrFun h y) x)
      calc T₂.card ≤ S.card := Finset.card_le_card hsub
        _ ≤ ∑ a : Fin (m + r), (Finset.univ.filter (fun u : Fin (r + 1) → Fin n ↦
              u (Fin.last r) = Fin.append p (Fin.init u) a)).card := Finset.card_biUnion_le
        _ ≤ ∑ _a : Fin (m + r), n ^ r := Finset.sum_le_sum fun a _ ↦ hcard_a a
        _ = (m + r) * n ^ r := by simp
    have hcard_r : (BadNext.card : ℝ) ≤ (BadInit.card : ℝ) * (n : ℝ) +
        ((m : ℝ) + (r : ℝ)) * (n : ℝ) ^ r := by
      exact_mod_cast (show BadNext.card ≤ BadInit.card * n + (m + r) * n ^ r by omega)
    have hdiv : (BadNext.card : ℝ) / (n : ℝ) ^ (r + 1) ≤
        (BadInit.card : ℝ) / (n : ℝ) ^ r + ((m : ℝ) + (r : ℝ)) / (n : ℝ) := by
      rw [pow_succ, div_le_iff₀ (by positivity)]
      exact hcard_r.trans_eq (by field_simp [hn_pos.ne'])
    exact hdiv.trans ((add_le_add ih le_rfl).trans_eq (by push_cast; ring))

private def pairFreeCoords (hd : 1 ≤ d) (i₁ i₂ : Fin d → Fin n) :
    Fin ((d - 1) + (d - 1)) → Fin n :=
  Fin.append (sliceTail hd i₁) (sliceTail hd i₂)

private def IsGenericPair (hd : 1 ≤ d) (j : Fin n) (i₁ i₂ : Fin d → Fin n) : Prop :=
  Function.Injective (Fin.append (![j] : Fin 1 → Fin n) (pairFreeCoords hd i₁ i₂))

private lemma exists_perm_of_isGenericPair (hd : 1 ≤ d) (h2 : 2 * d ≤ n) {j : Fin n}
    {i₁ i₂ : Fin d → Fin n} (hi₁ : i₁ ∈ sliceFinset hd j) (hi₂ : i₂ ∈ sliceFinset hd j)
    (hgen : IsGenericPair hd j i₁ i₂) :
    ∃ π : Equiv.Perm (Fin n),
      π ∘ canonIdx₀ h2 = i₁ ∧ π ∘ canonOverlapIdx h2 1 hd = i₂ := by
  let g : Fin (1 + ((d - 1) + (d - 1))) → Fin n := fun k ↦ ⟨k.1, by omega⟩
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair g
    (Fin.append (![j] : Fin 1 → Fin n) (pairFreeCoords hd i₁ i₂))
    (fun _ _ h ↦ Fin.ext (by simpa [g] using congrArg Fin.val h)) hgen
  refine ⟨π, funext fun r ↦ ?_, funext fun r ↦ ?_⟩
  · by_cases hr : r.1 = 0
    · change π (canonIdx₀ h2 r) = i₁ r
      rw [show canonIdx₀ h2 r = g (Fin.castAdd _ 0) from Fin.ext (by simp [g, hr]), hπ,
        Fin.append_left, show r = ⟨0, hd⟩ from Fin.ext hr]
      exact ((Finset.mem_filter.mp hi₁).2).symm
    · change π (canonIdx₀ h2 r) = i₁ r
      rw [show canonIdx₀ h2 r = g (Fin.natAdd 1 (Fin.castAdd (d - 1) ⟨r.1 - 1, by omega⟩)) from
        Fin.ext (by rw [canonIdx₀_apply]; dsimp [g]; omega), hπ, Fin.append_right, pairFreeCoords,
        Fin.append_left]; exact congrArg i₁ (Fin.ext (by dsimp; omega))
  · by_cases hr : r.1 = 0
    · change π (canonOverlapIdx h2 1 hd r) = i₂ r
      rw [show canonOverlapIdx h2 1 hd r = g (Fin.castAdd _ 0) from
        Fin.ext (by rw [canonOverlapIdx_apply_lt h2 1 hd (by omega)]; dsimp [g]; omega), hπ,
        Fin.append_left, show r = ⟨0, hd⟩ from Fin.ext hr]
      exact ((Finset.mem_filter.mp hi₂).2).symm
    · change π (canonOverlapIdx h2 1 hd r) = i₂ r
      rw [show canonOverlapIdx h2 1 hd r = g (Fin.natAdd 1 (Fin.natAdd (d - 1) ⟨r.1 - 1, by omega⟩))
        from Fin.ext (by rw [canonOverlapIdx_apply_ge h2 1 hd (by omega)]; dsimp [g]; omega),
        hπ, Fin.append_right, pairFreeCoords, Fin.append_right]
      exact congrArg i₂ (Fin.ext (by dsimp; omega))

private lemma card_nonGenericPair_div_le (hd : 1 ≤ d) (hn : 1 ≤ n) (j : Fin n)
    [DecidablePred (fun p : (Fin d → Fin n) × (Fin d → Fin n) ↦ IsGenericPair hd j p.1 p.2)] :
    (((sliceFinset hd j ×ˢ sliceFinset hd j).filter
        (fun p : (Fin d → Fin n) × (Fin d → Fin n) ↦ ¬IsGenericPair hd j p.1 p.2)).card : ℝ) /
      (n : ℝ) ^ (2 * d - 2) ≤ 2 * (d : ℝ) ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_le : ((sliceFinset hd j ×ˢ sliceFinset hd j).filter
      (fun p : (Fin d → Fin n) × (Fin d → Fin n) ↦ ¬IsGenericPair hd j p.1 p.2)).card ≤
      (Finset.univ.filter (fun u : Fin ((d - 1) + (d - 1)) → Fin n ↦
        ¬Function.Injective (Fin.append (![j] : Fin 1 → Fin n) u))).card := by
    refine Finset.card_le_card_of_injOn
      (fun p : (Fin d → Fin n) × (Fin d → Fin n) ↦ pairFreeCoords hd p.1 p.2)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩) ?_
    intro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb h
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp ha).1
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hb).1
    refine Prod.ext (eq_of_sliceTail_eq hd ha₁ hb₁ (funext fun r ↦ ?_))
      (eq_of_sliceTail_eq hd ha₂ hb₂ (funext fun r ↦ ?_))
    · have h' := congrFun h (Fin.castAdd (d - 1) r)
      dsimp only [pairFreeCoords] at h'
      rwa [Fin.append_left, Fin.append_left] at h'
    · have h' := congrFun h (Fin.natAdd (d - 1) r)
      dsimp only [pairFreeCoords] at h'
      rwa [Fin.append_right, Fin.append_right] at h'
  have hp_inj : Function.Injective (![j] : Fin 1 → Fin n) := fun a b _ ↦ Subsingleton.elim a b
  rw [show 2 * d - 2 = (d - 1) + (d - 1) by omega]
  have h1 := div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le)
    (pow_nonneg hn_pos.le ((d - 1) + (d - 1)))
  have h2 := card_not_inj_append_div_le hn ((d - 1) + (d - 1)) hp_inj
  have hcoeff : ((1 : ℝ) * (((d - 1) + (d - 1) : ℕ) : ℝ) +
      (((d - 1) + (d - 1) : ℕ) : ℝ) * ((((d - 1) + (d - 1) : ℕ) : ℝ) - 1) / 2) ≤
      2 * (d : ℝ) ^ 2 := by
    have hd_cast : (((d - 1) + (d - 1) : ℕ) : ℝ) = 2 * (d : ℝ) - 2 := by
      push_cast; rw [Nat.cast_sub hd]; push_cast; ring
    have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [hd_cast]; nlinarith
  exact h1.trans (h2.trans (div_le_div_of_nonneg_right (by simpa using hcoeff) hn_pos.le))

private def quadFreeCoords (hd : 1 ≤ d) (i₁ i₂ i₃ i₄ : Fin d → Fin n) :
    Fin (((d - 1) + (d - 1)) + ((d - 1) + (d - 1))) → Fin n :=
  Fin.append (pairFreeCoords hd i₁ i₂) (pairFreeCoords hd i₃ i₄)

private def IsGenericQuad (hd : 1 ≤ d) (j₁ j₂ : Fin n) (i₁ i₂ i₃ i₄ : Fin d → Fin n) : Prop :=
  Function.Injective (Fin.append (![j₁, j₂] : Fin 2 → Fin n) (quadFreeCoords hd i₁ i₂ i₃ i₄))

private lemma exists_perm_of_isGenericQuad (hd : 1 ≤ d) (h4 : 4 * d ≤ n) {j₁ j₂ : Fin n}
    {i₁ i₂ i₃ i₄ : Fin d → Fin n} (hi₁ : i₁ ∈ sliceFinset hd j₁) (hi₂ : i₂ ∈ sliceFinset hd j₁)
    (hi₃ : i₃ ∈ sliceFinset hd j₂) (hi₄ : i₄ ∈ sliceFinset hd j₂)
    (hgen : IsGenericQuad hd j₁ j₂ i₁ i₂ i₃ i₄) :
    ∃ π : Equiv.Perm (Fin n),
      π ∘ pcIdx₁ hd h4 = i₁ ∧ π ∘ pcIdx₂ hd h4 = i₂ ∧
      π ∘ pcIdx₃ hd h4 = i₃ ∧ π ∘ pcIdx₄ hd h4 = i₄ := by
  let gval (k : ℕ) : ℕ :=
    if k = 0 then 0 else if k = 1 then 2 * d - 1 else if k < 2 * d then k - 1 else k
  let g : Fin (2 + (((d - 1) + (d - 1)) + ((d - 1) + (d - 1)))) → Fin n :=
    fun k ↦ ⟨gval k.1, by dsimp [gval]; split_ifs <;> omega⟩
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    have hv : gval a.1 = gval b.1 := congrArg Fin.val hab
    dsimp only [gval] at hv; split_ifs at hv <;> exact Fin.ext (by omega)
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair g
    (Fin.append (![j₁, j₂] : Fin 2 → Fin n) (quadFreeCoords hd i₁ i₂ i₃ i₄)) hg_inj hgen
  refine ⟨π, funext fun r ↦ ?_, funext fun r ↦ ?_, funext fun r ↦ ?_, funext fun r ↦ ?_⟩
  · by_cases hr : r.1 = 0
    · change π (pcIdx₁ hd h4 r) = i₁ r
      rw [show pcIdx₁ hd h4 r = g (Fin.castAdd _ 0) from Fin.ext (by simp [g, gval, hr]), hπ,
        Fin.append_left, show r = ⟨0, hd⟩ from Fin.ext hr]
      exact ((Finset.mem_filter.mp hi₁).2).symm
    · change π (pcIdx₁ hd h4 r) = i₁ r
      rw [show pcIdx₁ hd h4 r = g (Fin.natAdd 2 (Fin.castAdd _ (Fin.castAdd _ ⟨r.1 - 1, by omega⟩)))
        from Fin.ext (by rw [pcIdx₁_apply]; dsimp [g, gval]; split_ifs <;> omega), hπ,
        Fin.append_right, quadFreeCoords, Fin.append_left, pairFreeCoords, Fin.append_left]
      exact congrArg i₁ (Fin.ext (by dsimp; omega))
  · by_cases hr : r.1 = 0
    · change π (pcIdx₂ hd h4 r) = i₂ r
      rw [show pcIdx₂ hd h4 r = g (Fin.castAdd _ 0) from
        Fin.ext (by rw [pcIdx₂_apply_zero hd h4 hr]; simp [g, gval]), hπ, Fin.append_left,
        show r = ⟨0, hd⟩ from Fin.ext hr]; exact ((Finset.mem_filter.mp hi₂).2).symm
    · change π (pcIdx₂ hd h4 r) = i₂ r
      rw [show pcIdx₂ hd h4 r = g (Fin.natAdd 2 (Fin.castAdd _ (Fin.natAdd _ ⟨r.1 - 1, by omega⟩)))
        from Fin.ext (by rw [pcIdx₂_apply_pos hd h4 hr]; dsimp [g, gval]; split_ifs <;> omega), hπ,
        Fin.append_right, quadFreeCoords, Fin.append_left, pairFreeCoords, Fin.append_right]
      exact congrArg i₂ (Fin.ext (by dsimp; omega))
  · by_cases hr : r.1 = 0
    · change π (pcIdx₃ hd h4 r) = i₃ r
      rw [show pcIdx₃ hd h4 r = g (Fin.castAdd _ 1) from
        Fin.ext (by rw [pcIdx₃_apply]; simp [g, gval, hr]),
        hπ, Fin.append_left, show r = ⟨0, hd⟩ from Fin.ext hr]
      exact ((Finset.mem_filter.mp hi₃).2).symm
    · change π (pcIdx₃ hd h4 r) = i₃ r
      rw [show pcIdx₃ hd h4 r = g (Fin.natAdd 2 (Fin.natAdd _ (Fin.castAdd _ ⟨r.1 - 1, by omega⟩)))
        from Fin.ext (by rw [pcIdx₃_apply]; dsimp [g, gval]; split_ifs <;> omega), hπ,
        Fin.append_right, quadFreeCoords, Fin.append_right, pairFreeCoords, Fin.append_left]
      exact congrArg i₃ (Fin.ext (by dsimp; omega))
  · by_cases hr : r.1 = 0
    · change π (pcIdx₄ hd h4 r) = i₄ r
      rw [show pcIdx₄ hd h4 r = g (Fin.castAdd _ 1) from
        Fin.ext (by rw [pcIdx₄_apply_zero hd h4 hr]; simp [g, gval]), hπ, Fin.append_left,
        show r = ⟨0, hd⟩ from Fin.ext hr]; exact ((Finset.mem_filter.mp hi₄).2).symm
    · change π (pcIdx₄ hd h4 r) = i₄ r
      rw [show pcIdx₄ hd h4 r = g (Fin.natAdd 2 (Fin.natAdd _ (Fin.natAdd _ ⟨r.1 - 1, by omega⟩)))
        from Fin.ext (by rw [pcIdx₄_apply_pos hd h4 hr]; dsimp [g, gval]; split_ifs <;> omega), hπ,
        Fin.append_right, quadFreeCoords, Fin.append_right, pairFreeCoords, Fin.append_right]
      exact congrArg i₄ (Fin.ext (by dsimp; omega))

private lemma card_nonGenericQuad_div_le (hd : 1 ≤ d) (hn : 1 ≤ n) {j₁ j₂ : Fin n} (hj : j₁ ≠ j₂)
    [DecidablePred (fun q :
      ((Fin d → Fin n) × (Fin d → Fin n)) × ((Fin d → Fin n) × (Fin d → Fin n)) ↦
        IsGenericQuad hd j₁ j₂ q.1.1 q.1.2 q.2.1 q.2.2)] :
    ((((sliceFinset hd j₁ ×ˢ sliceFinset hd j₁) ×ˢ
        (sliceFinset hd j₂ ×ˢ sliceFinset hd j₂)).filter
          (fun q : ((Fin d → Fin n) × (Fin d → Fin n)) × ((Fin d → Fin n) × (Fin d → Fin n)) ↦
            ¬IsGenericQuad hd j₁ j₂ q.1.1 q.1.2 q.2.1 q.2.2)).card : ℝ) /
      (n : ℝ) ^ (4 * d - 4) ≤ 8 * (d : ℝ) ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let Q := (sliceFinset hd j₁ ×ˢ sliceFinset hd j₁) ×ˢ (sliceFinset hd j₂ ×ˢ sliceFinset hd j₂)
  have hcard_le : (Q.filter (fun q ↦ ¬IsGenericQuad hd j₁ j₂ q.1.1 q.1.2 q.2.1 q.2.2)).card ≤
      (Finset.univ.filter (fun u : Fin (((d - 1) + (d - 1)) + ((d - 1) + (d - 1))) → Fin n ↦
        ¬Function.Injective (Fin.append (![j₁, j₂] : Fin 2 → Fin n) u))).card := by
    refine Finset.card_le_card_of_injOn
      (fun q : ((Fin d → Fin n) × (Fin d → Fin n)) × ((Fin d → Fin n) × (Fin d → Fin n)) ↦
        quadFreeCoords hd q.1.1 q.1.2 q.2.1 q.2.2)
      (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩) ?_
    intro ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩⟩ ha ⟨⟨b₁, b₂⟩, ⟨b₃, b₄⟩⟩ hb h
    obtain ⟨ha12, ha34⟩ := Finset.mem_product.mp (Finset.mem_filter.mp ha).1
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp ha12; obtain ⟨ha₃, ha₄⟩ := Finset.mem_product.mp ha34
    obtain ⟨hb12, hb34⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hb).1
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp hb12; obtain ⟨hb₃, hb₄⟩ := Finset.mem_product.mp hb34
    refine Prod.ext (Prod.ext (eq_of_sliceTail_eq hd ha₁ hb₁ (funext fun r ↦ ?_))
        (eq_of_sliceTail_eq hd ha₂ hb₂ (funext fun r ↦ ?_)))
      (Prod.ext (eq_of_sliceTail_eq hd ha₃ hb₃ (funext fun r ↦ ?_))
        (eq_of_sliceTail_eq hd ha₄ hb₄ (funext fun r ↦ ?_)))
    · have h' := congrFun h (Fin.castAdd _ (Fin.castAdd _ r))
      dsimp only [quadFreeCoords, pairFreeCoords] at h'
      rwa [Fin.append_left, Fin.append_left, Fin.append_left, Fin.append_left] at h'
    · have h' := congrFun h (Fin.castAdd _ (Fin.natAdd _ r))
      dsimp only [quadFreeCoords, pairFreeCoords] at h'
      rwa [Fin.append_left, Fin.append_left, Fin.append_right, Fin.append_right] at h'
    · have h' := congrFun h (Fin.natAdd _ (Fin.castAdd _ r))
      dsimp only [quadFreeCoords, pairFreeCoords] at h'
      rwa [Fin.append_right, Fin.append_right, Fin.append_left, Fin.append_left] at h'
    · have h' := congrFun h (Fin.natAdd _ (Fin.natAdd _ r))
      dsimp only [quadFreeCoords, pairFreeCoords] at h'
      rwa [Fin.append_right, Fin.append_right, Fin.append_right, Fin.append_right] at h'
  have hp_inj : Function.Injective (![j₁, j₂] : Fin 2 → Fin n) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [hj, hj.symm] at hab ⊢
  rw [show 4 * d - 4 = ((d - 1) + (d - 1)) + ((d - 1) + (d - 1)) by omega]
  have h1 := div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le)
    (pow_nonneg hn_pos.le (((d - 1) + (d - 1)) + ((d - 1) + (d - 1))))
  have h2 := card_not_inj_append_div_le hn (((d - 1) + (d - 1)) + ((d - 1) + (d - 1))) hp_inj
  have hcoeff : ((2 : ℝ) * ((((d - 1) + (d - 1)) + ((d - 1) + (d - 1)) : ℕ) : ℝ) +
      ((((d - 1) + (d - 1)) + ((d - 1) + (d - 1)) : ℕ) : ℝ) *
        (((((d - 1) + (d - 1)) + ((d - 1) + (d - 1)) : ℕ) : ℝ) - 1) / 2) ≤ 8 * (d : ℝ) ^ 2 := by
    have hd_cast : ((((d - 1) + (d - 1)) + ((d - 1) + (d - 1)) : ℕ) : ℝ) = 4 * (d : ℝ) - 4 := by
      push_cast; rw [Nat.cast_sub hd]; push_cast; ring
    have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [hd_cast]; nlinarith
  exact h1.trans (h2.trans (div_le_div_of_nonneg_right (by simpa using hcoeff) hn_pos.le))

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma identDistrib_of_perm {P : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ}
    (hmeas : ∀ i, AEMeasurable (X i) P) (hExch : IsExchangeableFinTensor P X)
    (π : Equiv.Perm (Fin n)) :
    IdentDistrib (fun ω (i : Fin d → Fin n) ↦ X (π ∘ i) ω)
      (fun ω (i : Fin d → Fin n) ↦ X i ω) P P :=
  ⟨AEMeasurable.of_eval fun i ↦ hmeas (π ∘ i), AEMeasurable.of_eval hmeas, hExch π⟩

private lemma identDistrib_entry_of_injective (h2 : 2 * d ≤ n) {P : Measure Ω}
    {X : (Fin d → Fin n) → Ω → ℝ} (hmeas : ∀ i, AEMeasurable (X i) P)
    (hExch : IsExchangeableFinTensor P X) {i : Fin d → Fin n} (hi : Function.Injective i) :
    IdentDistrib (X i) (X (canonIdx₀ h2)) P P := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (canonIdx₀ h2) i (injective_canonIdx₀ h2) hi
  have h := (identDistrib_of_perm hmeas hExch π).comp (measurable_pi_apply (canonIdx₀ h2))
  change IdentDistrib (fun ω ↦ X (π ∘ canonIdx₀ h2) ω) (X (canonIdx₀ h2)) P P at h
  rwa [show π ∘ canonIdx₀ h2 = i from funext hπ] at h

private lemma integral_fn_pair_eq_of_perm {P : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ}
    (hmeas : ∀ i, AEMeasurable (X i) P) (hExch : IsExchangeableFinTensor P X)
    {π : Equiv.Perm (Fin n)} {i₁ i₂ j₁ j₂ : Fin d → Fin n}
    (h1 : π ∘ i₁ = j₁) (h2 : π ∘ i₂ = j₂) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    (∫ ω, φ (X j₁ ω) * φ (X j₂ ω) ∂P) = ∫ ω, φ (X i₁ ω) * φ (X i₂ ω) ∂P := by
  have h := ((identDistrib_of_perm hmeas hExch π).comp
    ((hφ.comp (measurable_pi_apply i₁)).mul (hφ.comp (measurable_pi_apply i₂)))).integral_eq
  change (∫ ω, φ (X (π ∘ i₁) ω) * φ (X (π ∘ i₂) ω) ∂P) = _ at h; rwa [h1, h2] at h

private lemma integral_fn_quad_eq_of_perm {P : Measure Ω} {X : (Fin d → Fin n) → Ω → ℝ}
    (hmeas : ∀ i, AEMeasurable (X i) P) (hExch : IsExchangeableFinTensor P X)
    {π : Equiv.Perm (Fin n)} {i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Fin d → Fin n}
    (h1 : π ∘ i₁ = j₁) (h2 : π ∘ i₂ = j₂) (h3 : π ∘ i₃ = j₃) (h4 : π ∘ i₄ = j₄)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    (∫ ω, φ (X j₁ ω) * φ (X j₂ ω) * φ (X j₃ ω) * φ (X j₄ ω) ∂P) =
      ∫ ω, φ (X i₁ ω) * φ (X i₂ ω) * φ (X i₃ ω) * φ (X i₄ ω) ∂P := by
  have h := ((identDistrib_of_perm hmeas hExch π).comp
    ((((hφ.comp (measurable_pi_apply i₁)).mul (hφ.comp (measurable_pi_apply i₂))).mul
      (hφ.comp (measurable_pi_apply i₃))).mul (hφ.comp (measurable_pi_apply i₄)))).integral_eq
  change (∫ ω, φ (X (π ∘ i₁) ω) * φ (X (π ∘ i₂) ω) * φ (X (π ∘ i₃) ω) * φ (X (π ∘ i₄) ω) ∂P) = _
    at h
  rwa [h1, h2, h3, h4] at h

private lemma pcIdx₂_eq_canonOverlapIdx (hd : 1 ≤ d) (h4 : 4 * d ≤ n) :
    pcIdx₂ hd h4 = canonOverlapIdx (by omega : 2 * d ≤ n) 1 hd := funext fun r ↦ by
  by_cases hr : r.1 = 0
  · exact Fin.ext (by
      rw [pcIdx₂_apply_zero hd h4 hr, canonOverlapIdx_apply_lt _ 1 hd (by omega)]; exact hr.symm)
  · exact Fin.ext (by rw [pcIdx₂_apply_pos hd h4 hr, canonOverlapIdx_apply_ge _ 1 hd (by omega)])

private lemma exists_perm_pcIdx₁₂_to_pcIdx₃₄ (hd : 1 ≤ d) (h4 : 4 * d ≤ n) :
    ∃ π : Equiv.Perm (Fin n),
      π ∘ pcIdx₁ hd h4 = pcIdx₃ hd h4 ∧ π ∘ pcIdx₂ hd h4 = pcIdx₄ hd h4 := by
  let g : Fin (2 * d - 1) → Fin n := fun k ↦ ⟨k.1, by omega⟩
  let f : Fin (2 * d - 1) → Fin n := fun k ↦ ⟨2 * d - 1 + k.1, by omega⟩
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair g f
    (fun _ _ h ↦ Fin.ext (by simpa [g] using congrArg Fin.val h))
    (fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; simp only [f] at hv; omega))
  refine ⟨π, funext fun r ↦ ?_, funext fun r ↦ ?_⟩
  · change π (g ⟨r.1, by omega⟩) = pcIdx₃ hd h4 r
    rw [hπ]; exact Fin.ext (by simp [f, pcIdx₃_apply])
  · by_cases hr : r.1 = 0
    · change π (pcIdx₂ hd h4 r) = pcIdx₄ hd h4 r
      rw [show pcIdx₂ hd h4 r = g ⟨0, by omega⟩ from Fin.ext (by rw [pcIdx₂_apply_zero hd h4 hr]),
        hπ]; exact Fin.ext (by rw [pcIdx₄_apply_zero hd h4 hr]; simp [f])
    · change π (pcIdx₂ hd h4 r) = pcIdx₄ hd h4 r
      rw [show pcIdx₂ hd h4 r = g ⟨d + r.1 - 1, by omega⟩ from
        Fin.ext (by rw [pcIdx₂_apply_pos hd h4 hr]), hπ]
      exact Fin.ext (by rw [pcIdx₄_apply_pos hd h4 hr]; simp only [f]; omega)

end CombinatoricsAndExchangeability

/-! ## Shared Analytic Helpers and Fact `f12.6` (Fourth-Moment Bound) -/

section FourthMomentBound

variable {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma integral_abs_le_sqrt_integral_sq {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf2 : MemLp f 2 P) : ∫ ω, |f ω| ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)]; refine Real.sqrt_le_sqrt ?_
  let m : ℝ := ∫ ω, |f ω| ∂P
  have hsq : Integrable (fun ω ↦ f ω ^ 2) P := hf2.integrable_sq
  have h2m : Integrable (fun ω ↦ 2 * m * |f ω|) P := (hf2.integrable one_le_two).abs.const_mul _
  have hnn : 0 ≤ ∫ ω, (|f ω| - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      rw [show (|f ω| - m) ^ 2 = (f ω ^ 2 - 2 * m * |f ω|) + m ^ 2 by rw [← sq_abs (f ω)]; ring]),
    integral_add (f := fun ω ↦ f ω ^ 2 - 2 * m * |f ω|) (g := fun _ ↦ m ^ 2)
      (hsq.sub h2m) (integrable_const _),
    integral_sub (f := fun ω ↦ f ω ^ 2) (g := fun ω ↦ 2 * m * |f ω|) hsq h2m,
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
  change m ^ 2 ≤ _; linarith

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.mpr ⟨by positivity,
    by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

private lemma abs_mul_four_le_avg_pow_four (a b c e : ℝ) :
    |a * b * c * e| ≤ (a ^ 4 + b ^ 4 + c ^ 4 + e ^ 4) / 4 := by
  have h1 : 2 * (a ^ 2 * b ^ 2) ≤ a ^ 4 + b ^ 4 := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  have h2 : 2 * (c ^ 2 * e ^ 2) ≤ c ^ 4 + e ^ 4 := by nlinarith [sq_nonneg (c ^ 2 - e ^ 2)]
  have h3 : 2 * (|a * b| * |c * e|) ≤ (a * b) ^ 2 + (c * e) ^ 2 := by
    nlinarith [sq_nonneg (|a * b| - |c * e|), sq_abs (a * b), sq_abs (c * e)]
  rw [show a * b * c * e = (a * b) * (c * e) by ring, abs_mul]; nlinarith

private lemma integrable_pow_four_of_memLp_four {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 4 P) :
    Integrable (fun ω ↦ f ω ^ 4) P :=
  (hf.integrable_norm_pow (by norm_num)).congr (Filter.Eventually.of_forall fun ω ↦ by
    dsimp only; rw [Real.norm_eq_abs, show |f ω| ^ 4 = (|f ω| ^ 2) ^ 2 by ring, sq_abs]; ring)

private lemma memLp_pow_two_of_memLp_four {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 4 P) :
    MemLp (fun ω ↦ f ω ^ 2) 2 P :=
  (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.pow 2)).mpr
    ((integrable_pow_four_of_memLp_four hf).congr
      (Filter.Eventually.of_forall fun ω ↦ by change f ω ^ 4 = (f ω ^ 2) ^ 2; ring))

private lemma integrable_mul_four_of_memLp_four {P : Measure Ω} {f₁ f₂ f₃ f₄ : Ω → ℝ}
    (h1 : MemLp f₁ 4 P) (h2 : MemLp f₂ 4 P) (h3 : MemLp f₃ 4 P) (h4 : MemLp f₄ 4 P) :
    Integrable (fun ω ↦ f₁ ω * f₂ ω * f₃ ω * f₄ ω) P := by
  have mk2 : ∀ {u v : Ω → ℝ}, MemLp u 4 P → MemLp v 4 P → MemLp (fun ω ↦ u ω * v ω) 2 P :=
    fun {u v} hu hv ↦ (memLp_two_iff_integrable_sq
      (hu.aestronglyMeasurable.mul hv.aestronglyMeasurable)).mpr
        (((memLp_pow_two_of_memLp_four hu).integrable_mul
          (memLp_pow_two_of_memLp_four hv)).congr (Filter.Eventually.of_forall fun ω ↦ by
            change u ω ^ 2 * v ω ^ 2 = (u ω * v ω) ^ 2; ring))
  exact ((mk2 h1 h2).integrable_mul (mk2 h3 h4)).congr (Filter.Eventually.of_forall fun ω ↦ by
    change (f₁ ω * f₂ ω) * (f₃ ω * f₄ ω) = _; ring)

private lemma integral_mul_four_abs_le {P : Measure Ω} {f₁ f₂ f₃ f₄ : Ω → ℝ}
    (h1 : MemLp f₁ 4 P) (h2 : MemLp f₂ 4 P) (h3 : MemLp f₃ 4 P) (h4 : MemLp f₄ 4 P) {M : ℝ}
    (hm1 : ∫ ω, f₁ ω ^ 4 ∂P ≤ M) (hm2 : ∫ ω, f₂ ω ^ 4 ∂P ≤ M)
    (hm3 : ∫ ω, f₃ ω ^ 4 ∂P ≤ M) (hm4 : ∫ ω, f₄ ω ^ 4 ∂P ≤ M) :
    |∫ ω, f₁ ω * f₂ ω * f₃ ω * f₄ ω ∂P| ≤ M := by
  have hi1 := integrable_pow_four_of_memLp_four h1; have hi2 := integrable_pow_four_of_memLp_four h2
  have hi3 := integrable_pow_four_of_memLp_four h3; have hi4 := integrable_pow_four_of_memLp_four h4
  have hi12 : Integrable (fun ω ↦ f₁ ω ^ 4 + f₂ ω ^ 4) P := hi1.add hi2
  have hi123 : Integrable (fun ω ↦ f₁ ω ^ 4 + f₂ ω ^ 4 + f₃ ω ^ 4) P := hi12.add hi3
  calc |∫ ω, f₁ ω * f₂ ω * f₃ ω * f₄ ω ∂P|
      ≤ ∫ ω, |f₁ ω * f₂ ω * f₃ ω * f₄ ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (f₁ ω ^ 4 + f₂ ω ^ 4 + f₃ ω ^ 4 + f₄ ω ^ 4) / 4 ∂P :=
        integral_mono (integrable_mul_four_of_memLp_four h1 h2 h3 h4).abs
          ((hi123.add hi4).div_const 4) fun _ ↦ abs_mul_four_le_avg_pow_four _ _ _ _
    _ = ((∫ ω, f₁ ω ^ 4 ∂P) + (∫ ω, f₂ ω ^ 4 ∂P) +
          (∫ ω, f₃ ω ^ 4 ∂P) + (∫ ω, f₄ ω ^ 4 ∂P)) / 4 := by
        rw [integral_div, integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2]
    _ ≤ M := by linarith

private lemma avg_filter_sub_le {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (f : ι → ℝ) {N c Mgen Mbad α : ℝ} (hN : 0 < N) (hcard : (s.card : ℝ) = N)
    (hMgen_nn : 0 ≤ Mgen) (hMbad_nn : 0 ≤ Mbad) (hMgen : |c| ≤ Mgen)
    (hgen : ∀ x ∈ s, p x → f x = c) (hbad : ∀ x ∈ s, ¬p x → |f x| ≤ Mbad)
    (hα : ((s.filter fun x ↦ ¬p x).card : ℝ) / N ≤ α) :
    |(1 / N) * (∑ x ∈ s, f x) - c| ≤ α * (Mgen + Mbad) := by
  let sG := s.filter p; let sB := s.filter fun x ↦ ¬p x
  have hpart : (sG.card : ℝ) + (sB.card : ℝ) = N := by
    rw [← hcard]; exact_mod_cast card_filter_add_card_filter_not s p
  have hG : ∑ x ∈ sG, f x = (sG.card : ℝ) * c := by
    rw [Finset.sum_congr rfl fun x hx ↦ hgen x (Finset.mem_filter.mp hx).1
      (Finset.mem_filter.mp hx).2, Finset.sum_const, nsmul_eq_mul]
  have hB : |∑ x ∈ sB, f x| ≤ (sB.card : ℝ) * Mbad :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x hx ↦
      hbad x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hdiff : (1 / N) * (∑ x ∈ s, f x) - c =
      -((sB.card : ℝ) / N) * c + (1 / N) * ∑ x ∈ sB, f x := by
    rw [← Finset.sum_filter_add_sum_filter_not s p, hG,
      show (sG.card : ℝ) = N - (sB.card : ℝ) by linarith]; field_simp [hN.ne']; ring
  have hα_nn : 0 ≤ (sB.card : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hN.le
  rw [hdiff]
  calc _ ≤ |-((sB.card : ℝ) / N) * c| + |(1 / N) * ∑ x ∈ sB, f x| := abs_add_le _ _
    _ = ((sB.card : ℝ) / N) * |c| + (1 / N) * |∑ x ∈ sB, f x| := by
        simp only [abs_mul, abs_neg, abs_of_nonneg hα_nn, abs_of_nonneg (by positivity : 0 ≤ 1 / N)]
    _ ≤ ((sB.card : ℝ) / N) * Mgen + (1 / N) * ((sB.card : ℝ) * Mbad) :=
        add_le_add (mul_le_mul_of_nonneg_left hMgen hα_nn)
          (mul_le_mul_of_nonneg_left hB (by positivity))
    _ = ((sB.card : ℝ) / N) * (Mgen + Mbad) := by ring
    _ ≤ α * (Mgen + Mbad) := mul_le_mul_of_nonneg_right hα (add_nonneg hMgen_nn hMbad_nn)

private lemma integral_avgSq_sub_sq_le (hn : 1 ≤ n) {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Fin n → Ω → ℝ} (hY4 : ∀ j, MemLp (Y j) 4 P) {δ D M_off E_lin : ℝ}
    (hMoff_nn : 0 ≤ M_off)
    (hD : ∀ j, ∫ ω, Y j ω ^ 2 * Y j ω ^ 2 ∂P ≤ D)
    (hOff : ∀ j₁ j₂, j₁ ≠ j₂ → ∫ ω, Y j₁ ω ^ 2 * Y j₂ ω ^ 2 ∂P - δ ^ 2 ≤ M_off)
    (hLin : ∀ j, |∫ ω, Y j ω ^ 2 ∂P - δ| ≤ E_lin) :
    ∫ ω, ((1 / (n : ℝ)) * (∑ j : Fin n, Y j ω ^ 2) - δ) ^ 2 ∂P ≤
      D / (n : ℝ) + M_off + 2 * |δ| * E_lin := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hY2 : ∀ j, MemLp (fun ω ↦ Y j ω ^ 2) 2 P := fun j ↦ memLp_pow_two_of_memLp_four (hY4 j)
  let S : Ω → ℝ := fun ω ↦ ∑ j : Fin n, Y j ω ^ 2
  have hS2 : MemLp S 2 P := memLp_finsetSum Finset.univ fun j _ ↦ hY2 j
  have hq1 : Integrable (fun ω ↦ (1 / (n : ℝ) ^ 2) * S ω ^ 2) P := hS2.integrable_sq.const_mul _
  have hq2 : Integrable (fun ω ↦ (2 * δ / (n : ℝ)) * S ω) P :=
    (hS2.integrable one_le_two).const_mul _
  have hexp : ∫ ω, ((1 / (n : ℝ)) * S ω - δ) ^ 2 ∂P =
      (1 / (n : ℝ) ^ 2) * (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∫ ω, Y j₁ ω ^ 2 * Y j₂ ω ^ 2 ∂P) +
        δ ^ 2 - 2 * δ * ((1 / (n : ℝ)) * ∑ j : Fin n, ∫ ω, Y j ω ^ 2 ∂P) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ show
        ((1 / (n : ℝ)) * S ω - δ) ^ 2 =
          ((1 / (n : ℝ) ^ 2) * S ω ^ 2 - (2 * δ / (n : ℝ)) * S ω) + δ ^ 2 by ring),
      integral_add (f := fun ω ↦ (1 / (n : ℝ) ^ 2) * S ω ^ 2 - (2 * δ / (n : ℝ)) * S ω)
        (g := fun _ ↦ δ ^ 2) (hq1.sub hq2) (integrable_const _),
      integral_sub (f := fun ω ↦ (1 / (n : ℝ) ^ 2) * S ω ^ 2)
        (g := fun ω ↦ (2 * δ / (n : ℝ)) * S ω) hq1 hq2,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    have hS_int : ∫ ω, S ω ∂P = ∑ j : Fin n, ∫ ω, Y j ω ^ 2 ∂P :=
      integral_finsetSum Finset.univ fun j _ ↦ (hY2 j).integrable one_le_two
    have hmul : ∀ j₁ j₂ : Fin n, Integrable (fun ω ↦ Y j₁ ω ^ 2 * Y j₂ ω ^ 2) P :=
      fun j₁ j₂ ↦ (hY2 j₁).integrable_mul (hY2 j₂)
    have hS2_int : ∫ ω, S ω ^ 2 ∂P =
        ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∫ ω, Y j₁ ω ^ 2 * Y j₂ ω ^ 2 ∂P := by
      rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ show
          S ω ^ 2 = ∑ j₁ : Fin n, ∑ j₂ : Fin n, Y j₁ ω ^ 2 * Y j₂ ω ^ 2 by
          dsimp only [S]; rw [sq, Finset.sum_mul_sum]),
        integral_finsetSum Finset.univ fun j₁ _ ↦
          integrable_finsetSum Finset.univ fun j₂ _ ↦ hmul j₁ j₂]
      exact Finset.sum_congr rfl fun j₁ _ ↦ integral_finsetSum Finset.univ fun j₂ _ ↦ hmul j₁ j₂
    rw [hS_int, hS2_int]; ring
  have hdouble : (1 / (n : ℝ) ^ 2) *
      (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∫ ω, Y j₁ ω ^ 2 * Y j₂ ω ^ 2 ∂P) ≤
      D / (n : ℝ) + δ ^ 2 + M_off := by
    have hrow : ∀ j₁ : Fin n, (∑ j₂ : Fin n, ∫ ω, Y j₁ ω ^ 2 * Y j₂ ω ^ 2 ∂P) ≤
        D + ((n : ℝ) - 1) * (δ ^ 2 + M_off) := fun j₁ ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
      refine add_le_add (hD j₁) ((Finset.sum_le_sum (g := fun _ ↦ δ ^ 2 + M_off) fun j₂ hj₂ ↦ by
        linarith [hOff j₁ j₂ (Finset.ne_of_mem_erase hj₂).symm]).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
    have hsum := (Finset.sum_le_sum fun j₁ (_ : j₁ ∈ Finset.univ) ↦ hrow j₁).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    calc (1 / (n : ℝ) ^ 2) * _
        ≤ (1 / (n : ℝ) ^ 2) * ((n : ℝ) * (D + ((n : ℝ) - 1) * (δ ^ 2 + M_off))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = D / (n : ℝ) + δ ^ 2 + M_off - (δ ^ 2 + M_off) / (n : ℝ) := by
          field_simp [hn_pos.ne']; ring
      _ ≤ D / (n : ℝ) + δ ^ 2 + M_off := by
          linarith [div_nonneg (add_nonneg (sq_nonneg δ) hMoff_nn) hn_pos.le]
  have hlin : -2 * δ * ((1 / (n : ℝ)) * ∑ j : Fin n, ∫ ω, Y j ω ^ 2 ∂P) ≤
      -2 * δ ^ 2 + 2 * |δ| * E_lin := by
    have havg : |(1 / (n : ℝ)) * (∑ j : Fin n, ∫ ω, Y j ω ^ 2 ∂P) - δ| ≤ E_lin := by
      rw [show (1 / (n : ℝ)) * (∑ j : Fin n, ∫ ω, Y j ω ^ 2 ∂P) - δ =
          (1 / (n : ℝ)) * ∑ j : Fin n, (∫ ω, Y j ω ^ 2 ∂P - δ) by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; field_simp [hn_pos.ne'], abs_mul, abs_of_nonneg (by positivity)]
      calc _ ≤ (1 / (n : ℝ)) * ∑ _j : Fin n, E_lin :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ ↦ hLin j)) (by positivity)
        _ = E_lin := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left havg (show 0 ≤ 2 * |δ| by positivity)
    have hneg := neg_le_abs (2 * δ * ((1 / (n : ℝ)) * (∑ j : Fin n, ∫ ω, Y j ω ^ 2 ∂P) - δ))
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hneg
    rw [show -2 * δ * ((1 / (n : ℝ)) * ∑ j : Fin n, ∫ ω, Y j ω ^ 2 ∂P) =
      -2 * δ ^ 2 - 2 * δ * ((1 / (n : ℝ)) * (∑ j : Fin n, ∫ ω, Y j ω ^ 2 ∂P) - δ) by ring]
    linarith
  change ∫ ω, ((1 / (n : ℝ)) * S ω - δ) ^ 2 ∂P ≤ _; rw [hexp]; linarith

private lemma sliceAvg_sq_integral_expand (hd : 1 ≤ d) {P : Measure Ω}
    {G : (Fin d → Fin n) → Ω → ℝ} (hG2 : ∀ i, MemLp (G i) 2 P) (j : Fin n) :
    ∫ ω, ((1 / (n : ℝ) ^ (d - 1)) * ∑ i ∈ sliceFinset hd j, G i ω) ^ 2 ∂P =
      (1 / (n : ℝ) ^ (2 * d - 2)) *
        ∑ p ∈ sliceFinset hd j ×ˢ sliceFinset hd j, ∫ ω, G p.1 ω * G p.2 ω ∂P := by
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      rw [mul_pow, one_div_pow, ← pow_mul, show (d - 1) * 2 = 2 * d - 2 by omega, sq,
        Finset.sum_mul_sum, ← Finset.sum_product']), integral_const_mul,
    integral_finsetSum _ fun p _ ↦ (hG2 p.1).integrable_mul (hG2 p.2)]

private lemma sliceAvg_quad_integral_expand (hd : 1 ≤ d) {P : Measure Ω}
    {G : (Fin d → Fin n) → Ω → ℝ} (hG4 : ∀ i, MemLp (G i) 4 P) (j₁ j₂ : Fin n) :
    ∫ ω, ((1 / (n : ℝ) ^ (d - 1)) * ∑ i ∈ sliceFinset hd j₁, G i ω) ^ 2 *
        ((1 / (n : ℝ) ^ (d - 1)) * ∑ i ∈ sliceFinset hd j₂, G i ω) ^ 2 ∂P =
      (1 / (n : ℝ) ^ (4 * d - 4)) *
        ∑ q ∈ (sliceFinset hd j₁ ×ˢ sliceFinset hd j₁) ×ˢ
          (sliceFinset hd j₂ ×ˢ sliceFinset hd j₂),
          ∫ ω, G q.1.1 ω * G q.1.2 ω * G q.2.1 ω * G q.2.2 ω ∂P := by
  have hpw : ∀ ω, ((1 / (n : ℝ) ^ (d - 1)) * ∑ i ∈ sliceFinset hd j₁, G i ω) ^ 2 *
        ((1 / (n : ℝ) ^ (d - 1)) * ∑ i ∈ sliceFinset hd j₂, G i ω) ^ 2 =
      (1 / (n : ℝ) ^ (4 * d - 4)) *
        ∑ q ∈ (sliceFinset hd j₁ ×ˢ sliceFinset hd j₁) ×ˢ
          (sliceFinset hd j₂ ×ˢ sliceFinset hd j₂),
          G q.1.1 ω * G q.1.2 ω * G q.2.1 ω * G q.2.2 ω := fun ω ↦ by
    have hcoeff : ((1 / (n : ℝ) ^ (d - 1)) ^ 2) * ((1 / (n : ℝ) ^ (d - 1)) ^ 2) =
        1 / (n : ℝ) ^ (4 * d - 4) := by
      simp only [one_div_pow, one_div_mul_one_div, ← pow_mul, ← pow_add]; congr 2; omega
    set c := (1 / (n : ℝ) ^ (d - 1)) ^ 2
    rw [mul_pow, mul_pow, show (c * (∑ i ∈ sliceFinset hd j₁, G i ω) ^ 2) *
        (c * (∑ i ∈ sliceFinset hd j₂, G i ω) ^ 2) =
        (c * c) * ((∑ i ∈ sliceFinset hd j₁, G i ω) ^ 2 *
          (∑ i ∈ sliceFinset hd j₂, G i ω) ^ 2) by ring, hcoeff]
    congr 1
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_product',
      ← Finset.sum_product', Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpw), integral_const_mul,
    integral_finsetSum _ fun q _ ↦
      integrable_mul_four_of_memLp_four (hG4 q.1.1) (hG4 q.1.2) (hG4 q.2.1) (hG4 q.2.2)]

private lemma sliceAvg_pow_four_le (hd : 1 ≤ d) (hn : 1 ≤ n) {P : Measure Ω}
    {G : (Fin d → Fin n) → Ω → ℝ} (hG4 : ∀ i, MemLp (G i) 4 P) {M : ℝ}
    (hM : ∀ i, ∫ ω, G i ω ^ 4 ∂P ≤ M) (j : Fin n) :
    ∫ ω, ((1 / (n : ℝ) ^ (d - 1)) * ∑ i ∈ sliceFinset hd j, G i ω) ^ 2 *
      ((1 / (n : ℝ) ^ (d - 1)) * ∑ i ∈ sliceFinset hd j, G i ω) ^ 2 ∂P ≤ M := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [sliceAvg_quad_integral_expand hd hG4 j j]
  have hcard : (((sliceFinset hd j ×ˢ sliceFinset hd j) ×ˢ
      (sliceFinset hd j ×ˢ sliceFinset hd j)).card : ℝ) = (n : ℝ) ^ (4 * d - 4) := by
    simp only [Finset.card_product, card_sliceFinset]; push_cast
    rw [← pow_add, ← pow_add]; congr 1; omega
  calc (1 / (n : ℝ) ^ (4 * d - 4)) * _
      ≤ (1 / (n : ℝ) ^ (4 * d - 4)) * ∑ _q ∈ (sliceFinset hd j ×ˢ sliceFinset hd j) ×ˢ
            (sliceFinset hd j ×ˢ sliceFinset hd j), M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ (le_abs_self _).trans
          (integral_mul_four_abs_le (hG4 q.1.1) (hG4 q.1.2) (hG4 q.2.1) (hG4 q.2.2)
            (hM q.1.1) (hM q.1.2) (hM q.2.1) (hM q.2.2))) (by positivity)
    _ = M := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; field_simp [(pow_pos hn_pos _).ne']

private lemma sliceAvg_sq_sub_le (hd : 1 ≤ d) (h2 : 2 * d ≤ n) {P : Measure Ω}
    {X : (Fin d → Fin n) → Ω → ℝ} (hmeas : ∀ i, AEMeasurable (X i) P)
    (hExch : IsExchangeableFinTensor P X) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hG2 : ∀ i, MemLp (fun ω ↦ φ (X i ω)) 2 P) {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ i₁ i₂, |∫ ω, φ (X i₁ ω) * φ (X i₂ ω) ∂P| ≤ M) (j : Fin n) :
    |∫ ω, ((1 / (n : ℝ) ^ (d - 1)) * ∑ i ∈ sliceFinset hd j, φ (X i ω)) ^ 2 ∂P -
        ∫ ω, φ (X (canonIdx₀ h2) ω) * φ (X (canonOverlapIdx h2 1 hd) ω) ∂P| ≤
      (4 * (d : ℝ) ^ 2 / (n : ℝ)) * M := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard : ((sliceFinset hd j ×ˢ sliceFinset hd j).card : ℝ) = (n : ℝ) ^ (2 * d - 2) := by
    simp only [Finset.card_product, card_sliceFinset]; push_cast; rw [← pow_add]; congr 1; omega
  rw [sliceAvg_sq_integral_expand hd hG2 j]
  refine (avg_filter_sub_le (sliceFinset hd j ×ˢ sliceFinset hd j)
    (fun p ↦ IsGenericPair hd j p.1 p.2) (fun p ↦ ∫ ω, φ (X p.1 ω) * φ (X p.2 ω) ∂P)
    (pow_pos hn_pos _) hcard hM_nn hM_nn (hM _ _) (fun p hp hgen ↦ ?_) (fun p _ _ ↦ hM p.1 p.2)
    (card_nonGenericPair_div_le hd (by omega) j)).trans_eq (by ring)
  obtain ⟨hi₁, hi₂⟩ := Finset.mem_product.mp hp
  obtain ⟨π, hπ1, hπ2⟩ := exists_perm_of_isGenericPair hd h2 hi₁ hi₂ hgen
  exact integral_fn_pair_eq_of_perm hmeas hExch hπ1 hπ2 hφ

private lemma sliceAvg_quad_sub_le (hd : 1 ≤ d) (h4 : 4 * d ≤ n) {P : Measure Ω}
    {X : (Fin d → Fin n) → Ω → ℝ} (hmeas : ∀ i, AEMeasurable (X i) P)
    (hExch : IsExchangeableFinTensor P X) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hG4 : ∀ i, MemLp (fun ω ↦ φ (X i ω)) 4 P) {Mgen Mbad : ℝ} (hMgen_nn : 0 ≤ Mgen)
    (hMbad_nn : 0 ≤ Mbad)
    (hMgen : |∫ ω, φ (X (pcIdx₁ hd h4) ω) * φ (X (pcIdx₂ hd h4) ω) *
        φ (X (pcIdx₃ hd h4) ω) * φ (X (pcIdx₄ hd h4) ω) ∂P| ≤ Mgen)
    (hMbad : ∀ i₁ i₂ i₃ i₄,
        |∫ ω, φ (X i₁ ω) * φ (X i₂ ω) * φ (X i₃ ω) * φ (X i₄ ω) ∂P| ≤ Mbad)
    {j₁ j₂ : Fin n} (hj : j₁ ≠ j₂) :
    |∫ ω, ((1 / (n : ℝ) ^ (d - 1)) * ∑ i ∈ sliceFinset hd j₁, φ (X i ω)) ^ 2 *
          ((1 / (n : ℝ) ^ (d - 1)) * ∑ i ∈ sliceFinset hd j₂, φ (X i ω)) ^ 2 ∂P -
        ∫ ω, φ (X (pcIdx₁ hd h4) ω) * φ (X (pcIdx₂ hd h4) ω) *
          φ (X (pcIdx₃ hd h4) ω) * φ (X (pcIdx₄ hd h4) ω) ∂P| ≤
      (8 * (d : ℝ) ^ 2 / (n : ℝ)) * (Mgen + Mbad) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard : (((sliceFinset hd j₁ ×ˢ sliceFinset hd j₁) ×ˢ
      (sliceFinset hd j₂ ×ˢ sliceFinset hd j₂)).card : ℝ) = (n : ℝ) ^ (4 * d - 4) := by
    simp only [Finset.card_product, card_sliceFinset]; push_cast
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [sliceAvg_quad_integral_expand hd hG4 j₁ j₂]
  refine avg_filter_sub_le
    ((sliceFinset hd j₁ ×ˢ sliceFinset hd j₁) ×ˢ (sliceFinset hd j₂ ×ˢ sliceFinset hd j₂))
    (fun q ↦ IsGenericQuad hd j₁ j₂ q.1.1 q.1.2 q.2.1 q.2.2)
    (fun q ↦ ∫ ω, φ (X q.1.1 ω) * φ (X q.1.2 ω) * φ (X q.2.1 ω) * φ (X q.2.2 ω) ∂P)
    (pow_pos hn_pos _) hcard hMgen_nn hMbad_nn hMgen (fun q hq hgen ↦ ?_)
    (fun q _ _ ↦ hMbad q.1.1 q.1.2 q.2.1 q.2.2) (card_nonGenericQuad_div_le hd (by omega) hj)
  obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hq
  obtain ⟨hi₁, hi₂⟩ := Finset.mem_product.mp hq₁; obtain ⟨hi₃, hi₄⟩ := Finset.mem_product.mp hq₂
  obtain ⟨π, hπ1, hπ2, hπ3, hπ4⟩ := exists_perm_of_isGenericQuad hd h4 hi₁ hi₂ hi₃ hi₄ hgen
  exact integral_fn_quad_eq_of_perm hmeas hExch hπ1 hπ2 hπ3 hπ4 hφ

/-- Fourth-moment oscillation bound: for `1 ≤ d`, `4 * d ≤ n`, and a random tensor `X` on a
probability space `(Ω, P)` satisfying `IsTensorA1`, `IsTensorA2`, and finite fourth moment
`MemLp (X (canonIdx₀ _)) 4 P`,
`tensorOsc hd _ P X ≤ √(tensorPC hd h4 P X) + (5 * d / √n) * √(|δ_1(X)| + E[X_{(0,...,d-1)}^4])`.
-/
theorem tensorOsc_le_of_fourth_moment (hd : 1 ≤ d) (h4 : 4 * d ≤ n) {P : Measure Ω}
    [IsProbabilityMeasure P] {X : (Fin d → Fin n) → Ω → ℝ}
    (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    (h4m : MemLp (X (canonIdx₀ (by omega : 2 * d ≤ n))) 4 P) :
    tensorOsc hd (by omega : 2 * d ≤ n) P X ≤
      Real.sqrt (tensorPC hd h4 P X) +
        (5 * (d : ℝ) / Real.sqrt (n : ℝ)) *
          Real.sqrt (|tensorDelta (by omega : 2 * d ≤ n) 1 hd P X| +
            ∫ ω, X (canonIdx₀ (by omega : 2 * d ≤ n)) ω ^ 4 ∂P) := by
  have h2 : 2 * d ≤ n := by omega
  have hn : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmeas : ∀ i, AEMeasurable (X i) P := fun i ↦ (hA1 i).1
  set M4 : ℝ := ∫ ω, X (canonIdx₀ h2) ω ^ 4 ∂P
  have hM4_nn : 0 ≤ M4 := integral_nonneg fun _ ↦ by positivity
  set δ₁ : ℝ := tensorDelta h2 1 hd P X
  set c4 : ℝ := ∫ ω, X (pcIdx₁ hd h4) ω * X (pcIdx₂ hd h4) ω *
    X (pcIdx₃ hd h4) ω * X (pcIdx₄ hd h4) ω ∂P
  have hX4 : ∀ i : Fin d → Fin n, MemLp (X i) 4 P := fun i ↦ by
    by_cases hi : Function.Injective i
    · exact (identDistrib_entry_of_injective h2 hmeas hA2.2.1 hi).memLp_iff.mpr h4m
    · rw [show X i = 0 from funext fun ω ↦ hA2.2.2 ω i hi]; exact memLp_const 0
  have hM4_le : ∀ i : Fin d → Fin n, ∫ ω, X i ω ^ 4 ∂P ≤ M4 := fun i ↦ by
    by_cases hi : Function.Injective i
    · exact le_of_eq (((identDistrib_entry_of_injective h2 hmeas hA2.2.1 hi).comp
        (measurable_id.pow_const 4)).integral_eq)
    · rw [show X i = 0 from funext fun ω ↦ hA2.2.2 ω i hi]; simp [hM4_nn]
  have hquad_abs : ∀ i₁ i₂ i₃ i₄, |∫ ω, X i₁ ω * X i₂ ω * X i₃ ω * X i₄ ω ∂P| ≤ M4 :=
    fun i₁ i₂ i₃ i₄ ↦ integral_mul_four_abs_le (hX4 i₁) (hX4 i₂) (hX4 i₃) (hX4 i₄)
      (hM4_le i₁) (hM4_le i₂) (hM4_le i₃) (hM4_le i₄)
  have hpair_abs : ∀ i₁ i₂, |∫ ω, X i₁ ω * X i₂ ω ∂P| ≤ 1 := fun i₁ i₂ ↦ by
    have h1 := (hA1.memLp_two i₁).integrable_sq; have h2i := (hA1.memLp_two i₂).integrable_sq
    calc |∫ ω, X i₁ ω * X i₂ ω ∂P| ≤ ∫ ω, |X i₁ ω * X i₂ ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (X i₁ ω ^ 2 + X i₂ ω ^ 2) / 2 ∂P :=
          integral_mono (hA1.integrable_mul i₁ i₂).abs ((h1.add h2i).div_const 2) fun ω ↦ by
            rw [abs_mul]; nlinarith [sq_nonneg (|X i₁ ω| - |X i₂ ω|), sq_abs (X i₁ ω),
              sq_abs (X i₂ ω)]
      _ = ((∫ ω, X i₁ ω ^ 2 ∂P) + (∫ ω, X i₂ ω ^ 2 ∂P)) / 2 := by
          rw [integral_div, integral_add h1 h2i]
      _ ≤ 1 := by linarith [(hA1 i₁).2.2.1, (hA1 i₂).2.2.1]
  let Y : Fin n → Ω → ℝ := fun j ω ↦ (1 / (n : ℝ) ^ (d - 1)) * ∑ i ∈ sliceFinset hd j, X i ω
  have hY4 : ∀ j, MemLp (Y j) 4 P := fun j ↦
    (memLp_finsetSum (sliceFinset hd j) fun i _ ↦ hX4 i).const_mul _
  have hL2_step := integral_avgSq_sub_sq_le hn hY4 (δ := δ₁) (D := M4)
    (M_off := tensorPC hd h4 P X + (16 * (d : ℝ) ^ 2 / (n : ℝ)) * M4)
    (E_lin := 4 * (d : ℝ) ^ 2 / (n : ℝ))
    (add_nonneg (tensorPC_nonneg hd h4 P X) (by positivity))
    (fun j ↦ sliceAvg_pow_four_le hd hn hX4 hM4_le j)
    (fun j₁ j₂ hj ↦ by
      have hq := (le_abs_self _).trans (sliceAvg_quad_sub_le hd h4 hmeas hA2.2.1 measurable_id hX4
        hM4_nn hM4_nn (hquad_abs _ _ _ _) hquad_abs hj)
      change (∫ ω, Y j₁ ω ^ 2 * Y j₂ ω ^ 2 ∂P) - c4 ≤
        (8 * (d : ℝ) ^ 2 / (n : ℝ)) * (M4 + M4) at hq
      have hpc : c4 - δ₁ ^ 2 ≤ tensorPC hd h4 P X := le_abs_self (c4 - δ₁ ^ 2)
      linarith [show (8 * (d : ℝ) ^ 2 / (n : ℝ)) * (M4 + M4) = (16 * (d : ℝ) ^ 2 / (n : ℝ)) * M4
        by ring])
    (fun j ↦ by
      simpa [Y, δ₁, tensorDelta_def] using sliceAvg_sq_sub_le hd h2 hmeas hA2.2.1 measurable_id
        (fun i ↦ hA1.memLp_two i) zero_le_one hpair_abs j)
  have hL2 : ∫ ω, ((1 / (n : ℝ)) * (∑ j : Fin n, Y j ω ^ 2) - δ₁) ^ 2 ∂P ≤
      tensorPC hd h4 P X + (25 * (d : ℝ) ^ 2 / (n : ℝ)) * (|δ₁| + M4) := by
    have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hM := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (show 1 + 16 * (d : ℝ) ^ 2 ≤ 25 * (d : ℝ) ^ 2 by nlinarith) hn_pos.le) hM4_nn
    have hD := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (show 8 * (d : ℝ) ^ 2 ≤ 25 * (d : ℝ) ^ 2 by nlinarith) hn_pos.le) (abs_nonneg δ₁)
    linarith [show M4 / (n : ℝ) + (tensorPC hd h4 P X + (16 * (d : ℝ) ^ 2 / (n : ℝ)) * M4) +
      2 * |δ₁| * (4 * (d : ℝ) ^ 2 / (n : ℝ)) = tensorPC hd h4 P X +
      ((1 + 16 * (d : ℝ) ^ 2) / (n : ℝ)) * M4 + (8 * (d : ℝ) ^ 2 / (n : ℝ)) * |δ₁| by ring]
  have hZ2 : MemLp (fun ω ↦ (1 / (n : ℝ)) * (∑ j : Fin n, Y j ω ^ 2) - δ₁) 2 P :=
    ((memLp_finsetSum Finset.univ fun j _ ↦ memLp_pow_two_of_memLp_four (hY4 j)).const_mul _).sub
      (memLp_const δ₁)
  have hsqrt : Real.sqrt ((25 * (d : ℝ) ^ 2 / (n : ℝ)) * (|δ₁| + M4)) =
      (5 * (d : ℝ) / Real.sqrt (n : ℝ)) * Real.sqrt (|δ₁| + M4) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
      show 25 * (d : ℝ) ^ 2 = (5 * (d : ℝ)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  change ∫ ω, |(1 / (n : ℝ)) * (∑ j : Fin n, Y j ω ^ 2) - δ₁| ∂P ≤ _
  exact (integral_abs_le_sqrt_integral_sq hZ2).trans ((Real.sqrt_le_sqrt hL2).trans
    ((sqrt_add_le (tensorPC_nonneg hd h4 P X) (by positivity)).trans_eq (by rw [hsqrt])))

/-- Fourth-moment oscillation bound with `|δ_1(X)|` bounded above by `1` using
`abs_tensorDelta_le_one`. -/
theorem tensorOsc_le_of_fourth_moment_one (hd : 1 ≤ d) (h4 : 4 * d ≤ n) {P : Measure Ω}
    [IsProbabilityMeasure P] {X : (Fin d → Fin n) → Ω → ℝ}
    (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    (h4m : MemLp (X (canonIdx₀ (by omega : 2 * d ≤ n))) 4 P) :
    tensorOsc hd (by omega : 2 * d ≤ n) P X ≤
      Real.sqrt (tensorPC hd h4 P X) +
        (5 * (d : ℝ) / Real.sqrt (n : ℝ)) *
          Real.sqrt (1 + ∫ ω, X (canonIdx₀ (by omega : 2 * d ≤ n)) ω ^ 4 ∂P) := by
  refine (tensorOsc_le_of_fourth_moment hd h4 hA1 hA2 h4m).trans ?_
  gcongr; exact abs_tensorDelta_le_one (by omega) 1 hd hA1

end FourthMomentBound

/-! ## Proposition `p12.7` Part (1), Remark `r12.8`, and Diagonal Counterexample -/

section DissociatedThirdMomentBound

variable {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private noncomputable def truncLe (lam u : ℝ) : ℝ := if |u| ≤ lam then u else 0

private lemma measurable_truncLe (lam : ℝ) : Measurable (truncLe lam) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_id measurable_const

private lemma truncLe_props {lam : ℝ} (hlam : 0 < lam) (u : ℝ) :
    |truncLe lam u| ≤ |u| ∧ |truncLe lam u| ≤ lam ∧ truncLe lam u ^ 4 ≤ lam * |u| ^ 3 := by
  unfold truncLe; split_ifs with h
  · refine ⟨le_rfl, h, ?_⟩
    calc u ^ 4 = |u| * |u| ^ 3 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, ← sq_abs u]; ring
      _ ≤ lam * |u| ^ 3 := mul_le_mul_of_nonneg_right h (by positivity)
  · exact ⟨by simp, by simp [hlam.le], by rw [zero_pow (by norm_num)]; positivity⟩

private lemma abs_mul_sub_truncLe_le {lam : ℝ} (hlam : 0 < lam) (u v : ℝ) :
    |u * v - truncLe lam u * truncLe lam v| ≤ (|u| ^ 3 + |v| ^ 3) / lam := by
  have hone : ∀ a b : ℝ, 0 ≤ a → lam < b → a * b ≤ (a ^ 3 + b ^ 3) / lam := fun a b ha hb ↦ by
    have hb_nn : 0 ≤ b := le_trans hlam.le hb.le
    have h1 : a * b * lam ≤ a * b ^ 2 := by nlinarith [mul_nonneg ha hb_nn]
    have h2 : 3 * a * b ^ 2 ≤ a ^ 3 + 2 * b ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (a - b)) (show 0 ≤ a + 2 * b by linarith)]
    rw [le_div_iff₀ hlam]; nlinarith [pow_nonneg ha 3, pow_nonneg hb_nn 3]
  by_cases hu : |u| ≤ lam <;> by_cases hv : |v| ≤ lam <;> simp only [truncLe, hu, hv, ↓reduceIte]
  · simp only [sub_self, abs_zero]; positivity
  · simpa [abs_mul] using hone |u| |v| (abs_nonneg u) (lt_of_not_ge hv)
  · simpa [abs_mul, mul_comm, add_comm] using hone |v| |u| (abs_nonneg v) (lt_of_not_ge hu)
  · simpa [abs_mul] using hone |u| |v| (abs_nonneg u) (lt_of_not_ge hv)

private lemma integrable_abs_pow_three_of_memLp {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 3 P) :
    Integrable (fun ω ↦ |f ω| ^ 3) P :=
  (hf.integrable_norm_pow (by norm_num)).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])

private lemma integral_abs_mul_le_sq_cbrt {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : Ω → ℝ} (hf : MemLp f 3 P) (hg : MemLp g 3 P) {t : ℝ} (ht : 0 ≤ t)
    (hf3 : ∫ ω, |f ω| ^ 3 ∂P ≤ t ^ 3) (hg3 : ∫ ω, |g ω| ^ 3 ∂P ≤ t ^ 3) :
    ∫ ω, |f ω * g ω| ∂P ≤ t ^ 2 := by
  have hf2 : MemLp f 2 P := hf.mono_exponent (by norm_num)
  have hg2 : MemLp g 2 P := hg.mono_exponent (by norm_num)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hzero : ∫ ω, |f ω| ^ 3 ∂P = 0 :=
      le_antisymm (by simpa using hf3) (integral_nonneg fun _ ↦ by positivity)
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity)
      (integrable_abs_pow_three_of_memLp hf)).mp hzero
    rw [integral_congr_ae (hae.mono fun ω hω ↦ show |f ω * g ω| = 0 by
      simp [abs_eq_zero.mp ((pow_eq_zero_iff (by norm_num)).mp hω)])]; simp
  · have hif := integrable_abs_pow_three_of_memLp hf
    have hig := integrable_abs_pow_three_of_memLp hg
    have hif_add : Integrable (fun ω ↦ |f ω| ^ 3 + |g ω| ^ 3) P := hif.add hig
    have hpw : ∀ ω, |f ω * g ω| ≤ (|f ω| ^ 3 + |g ω| ^ 3 + t ^ 3) / (3 * t) := fun ω ↦ by
      rw [abs_mul, le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg
        (show 0 ≤ |f ω| + |g ω| + t by linarith [abs_nonneg (f ω), abs_nonneg (g ω)])
        (show 0 ≤ (|f ω| - |g ω|) ^ 2 + (|g ω| - t) ^ 2 + (t - |f ω|) ^ 2 by positivity)]
    calc ∫ ω, |f ω * g ω| ∂P
        ≤ ∫ ω, (|f ω| ^ 3 + |g ω| ^ 3 + t ^ 3) / (3 * t) ∂P :=
          integral_mono (hf2.integrable_mul hg2).abs
            ((hif_add.add (integrable_const (t ^ 3))).div_const (3 * t)) hpw
      _ = ((∫ ω, |f ω| ^ 3 ∂P) + (∫ ω, |g ω| ^ 3 ∂P) + t ^ 3) / (3 * t) := by
          rw [integral_div, integral_add hif_add (integrable_const (t ^ 3)), integral_add hif hig,
            integral_const, probReal_univ, one_smul]
      _ ≤ (t ^ 3 + t ^ 3 + t ^ 3) / (3 * t) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = t ^ 2 := by field_simp [ht_pos.ne']; ring

private lemma osc_l2_poly_bound {dR nR t lam δ : ℝ} (hd : 1 ≤ dR) (ht : 0 ≤ t) (hlam : 2 ≤ lam)
    (hlam_sq : lam ^ 2 = nR) (hδ : |δ| ≤ t ^ 2) :
    t ^ 3 * lam / nR + (4 * t ^ 5 / lam + (8 * dR ^ 2 / nR) * (t ^ 4 + t ^ 3 * lam)) +
      2 * |δ| * (2 * t ^ 3 / lam + (4 * dR ^ 2 / nR) * t ^ 2) ≤
      (13 * dR * (t ^ 3 + 1)) ^ 2 / lam := by
  have hlam_pos : 0 < lam := by linarith
  have hn_pos : 0 < nR := by nlinarith
  have hd2 : 1 ≤ dR ^ 2 := by nlinarith
  have hlam_inv : 1 / nR ≤ 1 / lam := by rw [one_div_le_one_div hn_pos hlam_pos]; nlinarith
  have hlam_div : lam / nR = 1 / lam := by rw [← hlam_sq]; field_simp [hlam_pos.ne']
  have hlin : 2 * |δ| * (2 * t ^ 3 / lam + (4 * dR ^ 2 / nR) * t ^ 2) ≤
      4 * t ^ 5 / lam + (8 * dR ^ 2 / nR) * t ^ 4 :=
    (mul_le_mul_of_nonneg_right (show 2 * |δ| ≤ 2 * t ^ 2 by linarith) (by positivity)).trans_eq
      (by ring)
  have h1 : t ^ 3 * lam / nR = t ^ 3 / lam := by rw [mul_div_assoc, hlam_div]; ring
  have h2 : (8 * dR ^ 2 / nR) * (t ^ 3 * lam) = (8 * dR ^ 2 * t ^ 3) / lam := by
    rw [show (8 * dR ^ 2 / nR) * (t ^ 3 * lam) = 8 * dR ^ 2 * t ^ 3 * (lam / nR) by ring,
      hlam_div]; ring
  have h3 : (16 * dR ^ 2 / nR) * t ^ 4 ≤ (16 * dR ^ 2 * t ^ 4) / lam :=
    (by ring : (16 * dR ^ 2 / nR) * t ^ 4 = (16 * dR ^ 2 * t ^ 4) * (1 / nR)) ▸
      (mul_le_mul_of_nonneg_left hlam_inv (by positivity)).trans_eq (by ring)
  have hd1 : t ^ 3 / lam ≤ dR ^ 2 * t ^ 3 / lam :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left (pow_nonneg ht 3) hd2) hlam_pos.le
  have hd5 : 8 * t ^ 5 / lam ≤ dR ^ 2 * (8 * t ^ 5) / lam :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) hd2) hlam_pos.le
  have hpoly : 9 * t ^ 3 + 16 * t ^ 4 + 8 * t ^ 5 ≤ 169 * (t ^ 3 + 1) ^ 2 := by
    nlinarith [pow_nonneg ht 3, pow_nonneg ht 4, sq_nonneg (t ^ 3 - t), sq_nonneg (t ^ 2 - 1),
      mul_nonneg (pow_nonneg ht 4) (sq_nonneg (t - 1))]
  have hfinal : (dR ^ 2 * (9 * t ^ 3 + 16 * t ^ 4 + 8 * t ^ 5)) / lam ≤
      (13 * dR * (t ^ 3 + 1)) ^ 2 / lam := div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)).trans_eq (by ring)) hlam_pos.le
  have hrew : t ^ 3 * lam / nR + (4 * t ^ 5 / lam + (8 * dR ^ 2 / nR) * (t ^ 4 + t ^ 3 * lam)) +
      (4 * t ^ 5 / lam + (8 * dR ^ 2 / nR) * t ^ 4) =
      t ^ 3 / lam + (8 * dR ^ 2 * t ^ 3) / lam + (16 * dR ^ 2 / nR) * t ^ 4 + 8 * t ^ 5 / lam := by
    rw [← h1, ← h2]; ring
  have hrew2 : (dR ^ 2 * (9 * t ^ 3 + 16 * t ^ 4 + 8 * t ^ 5)) / lam =
      dR ^ 2 * t ^ 3 / lam + (8 * dR ^ 2 * t ^ 3) / lam +
        (16 * dR ^ 2 * t ^ 4) / lam + dR ^ 2 * (8 * t ^ 5) / lam := by ring
  linarith

/-- Core third-moment oscillation bound: assuming exchangeability, finite third moments bounded
uniformly by `K = E[|X_{canonIdx₀}|^3]`, and independence of `(X_{pcIdx₁}, X_{pcIdx₂})` and
`(X_{pcIdx₃}, X_{pcIdx₄})`, `tensorOsc hd _ P X ≤ 16 * d * (K + 1) / n^(1/4)`. -/
theorem tensorOsc_le_of_indep_pc (hd : 1 ≤ d) (h4 : 4 * d ≤ n) {P : Measure Ω}
    [IsProbabilityMeasure P] {X : (Fin d → Fin n) → Ω → ℝ}
    (hmeas : ∀ i, AEMeasurable (X i) P) (hExch : IsExchangeableFinTensor P X)
    (h3 : ∀ i, MemLp (X i) 3 P)
    (hK : ∀ i, ∫ ω, |X i ω| ^ 3 ∂P ≤ ∫ ω, |X (canonIdx₀ (by omega : 2 * d ≤ n)) ω| ^ 3 ∂P)
    (hind : IndepFun (fun ω ↦ (X (pcIdx₁ hd h4) ω, X (pcIdx₂ hd h4) ω))
      (fun ω ↦ (X (pcIdx₃ hd h4) ω, X (pcIdx₄ hd h4) ω)) P) :
    tensorOsc hd (by omega : 2 * d ≤ n) P X ≤
      16 * (d : ℝ) * ((∫ ω, |X (canonIdx₀ (by omega : 2 * d ≤ n)) ω| ^ 3 ∂P) + 1) /
        (n : ℝ) ^ (1 / 4 : ℝ) := by
  have h2 : 2 * d ≤ n := by omega
  have hn : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
  set K : ℝ := ∫ ω, |X (canonIdx₀ h2) ω| ^ 3 ∂P
  have hK_nn : 0 ≤ K := integral_nonneg fun _ ↦ by positivity
  set t : ℝ := K ^ (1 / 3 : ℝ)
  have ht_nn : 0 ≤ t := Real.rpow_nonneg hK_nn _
  have ht3 : t ^ 3 = K := by rw [← Real.rpow_natCast, ← Real.rpow_mul hK_nn]; norm_num
  have hK_le : ∀ i, ∫ ω, |X i ω| ^ 3 ∂P ≤ t ^ 3 := fun i ↦ ht3.symm ▸ hK i
  set lam : ℝ := Real.sqrt (n : ℝ)
  have hlam_ge2 : 2 ≤ lam := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlam_pos : 0 < lam := by linarith
  have hlam_sq : lam ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hsqrt_lam : Real.sqrt lam = (n : ℝ) ^ (1 / 4 : ℝ) := by
    change Real.sqrt (Real.sqrt (n : ℝ)) = _
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; norm_num
  set δ₁ : ℝ := tensorDelta h2 1 hd P X
  let G : (Fin d → Fin n) → Ω → ℝ := fun i ω ↦ truncLe lam (X i ω)
  let Y : Fin n → Ω → ℝ := fun j ω ↦ (1 / (n : ℝ) ^ (d - 1)) * ∑ i ∈ sliceFinset hd j, X i ω
  let Z : Fin n → Ω → ℝ := fun j ω ↦ (1 / (n : ℝ) ^ (d - 1)) * ∑ i ∈ sliceFinset hd j, G i ω
  have hX2 : ∀ i, MemLp (X i) 2 P := fun i ↦ (h3 i).mono_exponent (by norm_num)
  have hG4 : ∀ i, MemLp (G i) 4 P := fun i ↦ MemLp.of_bound
    ((measurable_truncLe lam).comp_aemeasurable (hmeas i)).aestronglyMeasurable lam
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact (truncLe_props hlam_pos (X i ω)).2.1)
  have hG2 : ∀ i, MemLp (G i) 2 P := fun i ↦ (hG4 i).mono_exponent (by norm_num)
  have hZ4 : ∀ j, MemLp (Z j) 4 P := fun j ↦
    (memLp_finsetSum (sliceFinset hd j) fun i _ ↦ hG4 i).const_mul _
  have hY2_Lp : ∀ j, MemLp (Y j) 2 P := fun j ↦
    (memLp_finsetSum (sliceFinset hd j) fun i _ ↦ hX2 i).const_mul _
  have hpair_X : ∀ i₁ i₂, ∫ ω, |X i₁ ω * X i₂ ω| ∂P ≤ t ^ 2 :=
    fun i₁ i₂ ↦ integral_abs_mul_le_sq_cbrt (h3 i₁) (h3 i₂) ht_nn (hK_le i₁) (hK_le i₂)
  have hpair_X_abs : ∀ i₁ i₂, |∫ ω, X i₁ ω * X i₂ ω ∂P| ≤ t ^ 2 :=
    fun i₁ i₂ ↦ abs_integral_le_integral_abs.trans (hpair_X i₁ i₂)
  have hpair_diff : ∀ i₁ i₂, ∫ ω, |X i₁ ω * X i₂ ω - G i₁ ω * G i₂ ω| ∂P ≤ 2 * t ^ 3 / lam := by
    intro i₁ i₂
    have hi1 := integrable_abs_pow_three_of_memLp (h3 i₁)
    have hi2 := integrable_abs_pow_three_of_memLp (h3 i₂)
    calc ∫ ω, |X i₁ ω * X i₂ ω - G i₁ ω * G i₂ ω| ∂P
        ≤ ∫ ω, (|X i₁ ω| ^ 3 + |X i₂ ω| ^ 3) / lam ∂P :=
          integral_mono (((hX2 i₁).integrable_mul (hX2 i₂)).sub
            ((hG2 i₁).integrable_mul (hG2 i₂))).abs ((hi1.add hi2).div_const lam)
            fun ω ↦ abs_mul_sub_truncLe_le hlam_pos (X i₁ ω) (X i₂ ω)
      _ = ((∫ ω, |X i₁ ω| ^ 3 ∂P) + (∫ ω, |X i₂ ω| ^ 3 ∂P)) / lam := by
          rw [integral_div, integral_add hi1 hi2]
      _ ≤ 2 * t ^ 3 / lam :=
          div_le_div_of_nonneg_right (by linarith [hK_le i₁, hK_le i₂]) hlam_pos.le
  have hYZ_diff : ∀ j, ∫ ω, |Y j ω ^ 2 - Z j ω ^ 2| ∂P ≤ 2 * t ^ 3 / lam := fun j ↦ by
    have hpw : ∀ ω, |Y j ω ^ 2 - Z j ω ^ 2| ≤ (1 / (n : ℝ) ^ (2 * d - 2)) *
        ∑ p ∈ sliceFinset hd j ×ˢ sliceFinset hd j, |X p.1 ω * X p.2 ω - G p.1 ω * G p.2 ω| := by
      intro ω
      have heq : Y j ω ^ 2 - Z j ω ^ 2 = (1 / (n : ℝ) ^ (2 * d - 2)) *
          ∑ p ∈ sliceFinset hd j ×ˢ sliceFinset hd j, (X p.1 ω * X p.2 ω - G p.1 ω * G p.2 ω) := by
        dsimp only [Y, Z]
        rw [mul_pow, mul_pow, one_div_pow, ← pow_mul, show (d - 1) * 2 = 2 * d - 2 by omega,
          ← mul_sub, sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_product',
          ← Finset.sum_product', ← Finset.sum_sub_distrib]
      rw [heq, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    have hcard : ((sliceFinset hd j ×ˢ sliceFinset hd j).card : ℝ) = (n : ℝ) ^ (2 * d - 2) := by
      simp only [Finset.card_product, card_sliceFinset]; push_cast; rw [← pow_add]; congr 1; omega
    have hint_p : ∀ p : (Fin d → Fin n) × (Fin d → Fin n),
        Integrable (fun ω ↦ |X p.1 ω * X p.2 ω - G p.1 ω * G p.2 ω|) P := fun p ↦
      (((hX2 p.1).integrable_mul (hX2 p.2)).sub ((hG2 p.1).integrable_mul (hG2 p.2))).abs
    calc ∫ ω, |Y j ω ^ 2 - Z j ω ^ 2| ∂P
        ≤ ∫ ω, (1 / (n : ℝ) ^ (2 * d - 2)) * ∑ p ∈ sliceFinset hd j ×ˢ sliceFinset hd j,
            |X p.1 ω * X p.2 ω - G p.1 ω * G p.2 ω| ∂P := integral_mono
          ((hY2_Lp j).integrable_sq.sub ((memLp_pow_two_of_memLp_four (hZ4 j)).integrable
            one_le_two)).abs ((integrable_finsetSum _ fun p _ ↦ hint_p p).const_mul _) hpw
      _ = (1 / (n : ℝ) ^ (2 * d - 2)) * ∑ p ∈ sliceFinset hd j ×ˢ sliceFinset hd j,
            ∫ ω, |X p.1 ω * X p.2 ω - G p.1 ω * G p.2 ω| ∂P := by
          rw [integral_const_mul, integral_finsetSum _ fun p _ ↦ hint_p p]
      _ ≤ (1 / (n : ℝ) ^ (2 * d - 2)) * ∑ _p ∈ sliceFinset hd j ×ˢ sliceFinset hd j,
            (2 * t ^ 3 / lam) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hpair_diff p.1 p.2) (by positivity)
      _ = 2 * t ^ 3 / lam := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; field_simp [(pow_pos hn_pos _).ne']
  have hG4_le : ∀ i, ∫ ω, G i ω ^ 4 ∂P ≤ t ^ 3 * lam := fun i ↦ by
    calc ∫ ω, G i ω ^ 4 ∂P
        ≤ ∫ ω, lam * |X i ω| ^ 3 ∂P := integral_mono (integrable_pow_four_of_memLp_four (hG4 i))
          ((integrable_abs_pow_three_of_memLp (h3 i)).const_mul lam)
          fun ω ↦ (truncLe_props hlam_pos (X i ω)).2.2
      _ = lam * ∫ ω, |X i ω| ^ 3 ∂P := integral_const_mul _ _
      _ ≤ t ^ 3 * lam := by nlinarith [hK_le i]
  have hG_quad_indep : ∫ ω, G (pcIdx₁ hd h4) ω * G (pcIdx₂ hd h4) ω *
      G (pcIdx₃ hd h4) ω * G (pcIdx₄ hd h4) ω ∂P =
      (∫ ω, G (pcIdx₁ hd h4) ω * G (pcIdx₂ hd h4) ω ∂P) ^ 2 := by
    let φ2 : ℝ × ℝ → ℝ := fun p ↦ truncLe lam p.1 * truncLe lam p.2
    have hφ2 : Measurable φ2 :=
      ((measurable_truncLe lam).comp measurable_fst).mul
        ((measurable_truncLe lam).comp measurable_snd)
    have hmul := (hind.comp hφ2 hφ2).integral_fun_mul_eq_mul_integral
      ((hG2 _).aestronglyMeasurable.mul (hG2 _).aestronglyMeasurable)
      ((hG2 _).aestronglyMeasurable.mul (hG2 _).aestronglyMeasurable)
    change (∫ ω, (G (pcIdx₁ hd h4) ω * G (pcIdx₂ hd h4) ω) *
        (G (pcIdx₃ hd h4) ω * G (pcIdx₄ hd h4) ω) ∂P) =
      (∫ ω, G (pcIdx₁ hd h4) ω * G (pcIdx₂ hd h4) ω ∂P) *
        (∫ ω, G (pcIdx₃ hd h4) ω * G (pcIdx₄ hd h4) ω ∂P) at hmul
    obtain ⟨π, hπ1, hπ2⟩ := exists_perm_pcIdx₁₂_to_pcIdx₃₄ hd h4
    have hsym := integral_fn_pair_eq_of_perm hmeas hExch hπ1 hπ2 (measurable_truncLe lam)
    calc ∫ ω, G (pcIdx₁ hd h4) ω * G (pcIdx₂ hd h4) ω *
            G (pcIdx₃ hd h4) ω * G (pcIdx₄ hd h4) ω ∂P
        = ∫ ω, (G (pcIdx₁ hd h4) ω * G (pcIdx₂ hd h4) ω) *
            (G (pcIdx₃ hd h4) ω * G (pcIdx₄ hd h4) ω) ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
      _ = (∫ ω, G (pcIdx₁ hd h4) ω * G (pcIdx₂ hd h4) ω ∂P) ^ 2 := by rw [hmul, hsym, sq]
  have hG12_abs : |∫ ω, G (pcIdx₁ hd h4) ω * G (pcIdx₂ hd h4) ω ∂P| ≤ t ^ 2 := by
    calc _ ≤ ∫ ω, |G (pcIdx₁ hd h4) ω * G (pcIdx₂ hd h4) ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, |X (pcIdx₁ hd h4) ω * X (pcIdx₂ hd h4) ω| ∂P :=
          integral_mono ((hG2 _).integrable_mul (hG2 _)).abs ((hX2 _).integrable_mul (hX2 _)).abs
            fun _ ↦ by
              rw [abs_mul, abs_mul]
              exact mul_le_mul (truncLe_props hlam_pos _).1 (truncLe_props hlam_pos _).1
                (abs_nonneg _) (abs_nonneg _)
      _ ≤ t ^ 2 := hpair_X _ _
  have hG_pc_err : |∫ ω, G (pcIdx₁ hd h4) ω * G (pcIdx₂ hd h4) ω *
      G (pcIdx₃ hd h4) ω * G (pcIdx₄ hd h4) ω ∂P - δ₁ ^ 2| ≤ 4 * t ^ 5 / lam := by
    set g12 := ∫ ω, G (pcIdx₁ hd h4) ω * G (pcIdx₂ hd h4) ω ∂P
    have hδ_eq : δ₁ = ∫ ω, X (pcIdx₁ hd h4) ω * X (pcIdx₂ hd h4) ω ∂P := by
      change tensorDelta h2 1 hd P X = _; rw [tensorDelta_def, pcIdx₂_eq_canonOverlapIdx hd h4]; rfl
    have hδ_abs : |δ₁| ≤ t ^ 2 := hδ_eq ▸ hpair_X_abs _ _
    have hdiff12 : |g12 - δ₁| ≤ 2 * t ^ 3 / lam := by
      dsimp only [g12]
      rw [hδ_eq, ← integral_sub (f := fun ω ↦ G (pcIdx₁ hd h4) ω * G (pcIdx₂ hd h4) ω)
        (g := fun ω ↦ X (pcIdx₁ hd h4) ω * X (pcIdx₂ hd h4) ω)
        ((hG2 _).integrable_mul (hG2 _)) ((hX2 _).integrable_mul (hX2 _))]
      exact abs_integral_le_integral_abs.trans ((integral_congr_ae
        (Filter.Eventually.of_forall fun _ ↦ abs_sub_comm _ _)).trans_le (hpair_diff _ _))
    rw [hG_quad_indep, show g12 ^ 2 - δ₁ ^ 2 = (g12 - δ₁) * (g12 + δ₁) by ring, abs_mul]
    calc _ ≤ (2 * t ^ 3 / lam) * (2 * t ^ 2) :=
          mul_le_mul hdiff12 ((abs_add_le g12 δ₁).trans (show |g12| + |δ₁| ≤ 2 * t ^ 2 by linarith))
            (abs_nonneg _) (by positivity)
      _ = 4 * t ^ 5 / lam := by ring
  have hZ2_err : ∀ j, |∫ ω, Z j ω ^ 2 ∂P - δ₁| ≤
      2 * t ^ 3 / lam + (4 * (d : ℝ) ^ 2 / (n : ℝ)) * t ^ 2 := fun j ↦ by
    have h1 : |∫ ω, Z j ω ^ 2 ∂P - ∫ ω, Y j ω ^ 2 ∂P| ≤ 2 * t ^ 3 / lam := by
      rw [← integral_sub (f := fun ω ↦ Z j ω ^ 2) (g := fun ω ↦ Y j ω ^ 2)
        ((memLp_pow_two_of_memLp_four (hZ4 j)).integrable one_le_two) (hY2_Lp j).integrable_sq]
      exact abs_integral_le_integral_abs.trans ((integral_congr_ae
        (Filter.Eventually.of_forall fun _ ↦ abs_sub_comm _ _)).trans_le (hYZ_diff j))
    have h2' : |∫ ω, Y j ω ^ 2 ∂P - δ₁| ≤ (4 * (d : ℝ) ^ 2 / (n : ℝ)) * t ^ 2 := by
      simpa [Y, δ₁, tensorDelta_def] using sliceAvg_sq_sub_le hd h2 hmeas hExch measurable_id
        hX2 (sq_nonneg t) hpair_X_abs j
    rw [show (∫ ω, Z j ω ^ 2 ∂P) - δ₁ =
      ((∫ ω, Z j ω ^ 2 ∂P) - ∫ ω, Y j ω ^ 2 ∂P) + ((∫ ω, Y j ω ^ 2 ∂P) - δ₁) by ring]
    exact (abs_add_le _ _).trans (add_le_add h1 h2')
  have hL2 : ∫ ω, ((1 / (n : ℝ)) * (∑ j : Fin n, Z j ω ^ 2) - δ₁) ^ 2 ∂P ≤
      (13 * (d : ℝ) * (t ^ 3 + 1)) ^ 2 / lam := by
    have hstep := integral_avgSq_sub_sq_le hn hZ4 (δ := δ₁) (D := t ^ 3 * lam)
      (M_off := 4 * t ^ 5 / lam + (8 * (d : ℝ) ^ 2 / (n : ℝ)) * (t ^ 4 + t ^ 3 * lam))
      (E_lin := 2 * t ^ 3 / lam + (4 * (d : ℝ) ^ 2 / (n : ℝ)) * t ^ 2) (by positivity)
      (fun j ↦ sliceAvg_pow_four_le hd hn hG4 hG4_le j)
      (fun j₁ j₂ hj ↦ by
        have hgen_abs : |∫ ω, G (pcIdx₁ hd h4) ω * G (pcIdx₂ hd h4) ω *
            G (pcIdx₃ hd h4) ω * G (pcIdx₄ hd h4) ω ∂P| ≤ t ^ 4 := by
          rw [hG_quad_indep, abs_pow]
          nlinarith [abs_nonneg (∫ ω, G (pcIdx₁ hd h4) ω * G (pcIdx₂ hd h4) ω ∂P)]
        have hq := (le_abs_self _).trans (sliceAvg_quad_sub_le hd h4 hmeas hExch
          (measurable_truncLe lam) hG4 (by positivity) (by positivity) hgen_abs
          (fun i₁ i₂ i₃ i₄ ↦ integral_mul_four_abs_le (hG4 i₁) (hG4 i₂) (hG4 i₃) (hG4 i₄)
            (hG4_le i₁) (hG4_le i₂) (hG4_le i₃) (hG4_le i₄)) hj)
        have hp := (le_abs_self _).trans hG_pc_err
        change (∫ ω, Z j₁ ω ^ 2 * Z j₂ ω ^ 2 ∂P) - _ ≤ _ at hq; linarith) hZ2_err
    exact hstep.trans (osc_l2_poly_bound (by exact_mod_cast hd) ht_nn hlam_ge2 hlam_sq
      (hpair_X_abs _ _))
  have hZ_diff_L1 : ∫ ω, |(1 / (n : ℝ)) * (∑ j : Fin n, Y j ω ^ 2) - δ₁| ∂P ≤
      (∫ ω, |(1 / (n : ℝ)) * (∑ j : Fin n, Z j ω ^ 2) - δ₁| ∂P) + 2 * t ^ 3 / lam := by
    let fY : Ω → ℝ := fun ω ↦ (1 / (n : ℝ)) * (∑ j : Fin n, Y j ω ^ 2) - δ₁
    let fZ : Ω → ℝ := fun ω ↦ (1 / (n : ℝ)) * (∑ j : Fin n, Z j ω ^ 2) - δ₁
    have hint_j : ∀ j : Fin n, Integrable (fun ω ↦ |Y j ω ^ 2 - Z j ω ^ 2|) P := fun j ↦
      ((hY2_Lp j).integrable_sq.sub ((memLp_pow_two_of_memLp_four (hZ4 j)).integrable
        one_le_two)).abs
    have hfY : Integrable (fun ω ↦ |fY ω|) P :=
      (((integrable_finsetSum Finset.univ fun j _ ↦ (hY2_Lp j).integrable_sq).const_mul _).sub
        (integrable_const δ₁)).abs
    have hfZ : Integrable (fun ω ↦ |fZ ω|) P :=
      (((integrable_finsetSum Finset.univ fun j _ ↦
        (memLp_pow_two_of_memLp_four (hZ4 j)).integrable one_le_two).const_mul _).sub
        (integrable_const δ₁)).abs
    have hdiff_int : Integrable (fun ω ↦ (1 / (n : ℝ)) * ∑ j : Fin n, |Y j ω ^ 2 - Z j ω ^ 2|) P :=
      (integrable_finsetSum Finset.univ fun j _ ↦ hint_j j).const_mul _
    calc ∫ ω, |fY ω| ∂P
        ≤ ∫ ω, (|fZ ω| + (1 / (n : ℝ)) * ∑ j : Fin n, |Y j ω ^ 2 - Z j ω ^ 2|) ∂P :=
          integral_mono hfY (hfZ.add hdiff_int) fun ω ↦ by
            have h1 := abs_add_le (fZ ω) (fY ω - fZ ω)
            have h2' : |fY ω - fZ ω| ≤ (1 / (n : ℝ)) * ∑ j : Fin n, |Y j ω ^ 2 - Z j ω ^ 2| := by
              rw [show fY ω - fZ ω = (1 / (n : ℝ)) * ∑ j : Fin n, (Y j ω ^ 2 - Z j ω ^ 2) by
                simp only [fY, fZ, sub_sub_sub_cancel_right, ← mul_sub, Finset.sum_sub_distrib],
                abs_mul, abs_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
            simp only [add_sub_cancel] at h1; linarith
      _ = (∫ ω, |fZ ω| ∂P) + (1 / (n : ℝ)) * ∑ j : Fin n, ∫ ω, |Y j ω ^ 2 - Z j ω ^ 2| ∂P := by
          rw [integral_add hfZ hdiff_int, integral_const_mul,
            integral_finsetSum (f := fun j ω ↦ |Y j ω ^ 2 - Z j ω ^ 2|) Finset.univ fun j _ ↦
              hint_j j]
      _ ≤ (∫ ω, |fZ ω| ∂P) + 2 * t ^ 3 / lam := by
          have hs : ∑ j : Fin n, ∫ ω, |Y j ω ^ 2 - Z j ω ^ 2| ∂P ≤ (n : ℝ) * (2 * t ^ 3 / lam) :=
            (Finset.sum_le_sum fun j _ ↦ hYZ_diff j).trans_eq
              (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
          have hm : (1 / (n : ℝ)) * ∑ j : Fin n, ∫ ω, |Y j ω ^ 2 - Z j ω ^ 2| ∂P ≤
              2 * t ^ 3 / lam :=
            (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by field_simp [hn_pos.ne'])
          linarith
  have hfZ2 : MemLp (fun ω ↦ (1 / (n : ℝ)) * (∑ j : Fin n, Z j ω ^ 2) - δ₁) 2 P :=
    ((memLp_finsetSum Finset.univ fun j _ ↦ memLp_pow_two_of_memLp_four (hZ4 j)).const_mul _).sub
      (memLp_const δ₁)
  have hsqrt_L2 : Real.sqrt ((13 * (d : ℝ) * (t ^ 3 + 1)) ^ 2 / lam) =
      13 * (d : ℝ) * (t ^ 3 + 1) / Real.sqrt lam := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have htail : 2 * t ^ 3 / lam ≤ 3 * (d : ℝ) * (t ^ 3 + 1) / Real.sqrt lam := by
    have hsqrt_le : Real.sqrt lam ≤ lam := by
      nlinarith [Real.sq_sqrt hlam_pos.le, Real.sqrt_nonneg lam]
    have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hlam_pos) hsqrt_le).trans
      (div_le_div_of_nonneg_right (by nlinarith [pow_nonneg ht_nn 3]) (Real.sqrt_nonneg lam))
  change ∫ ω, |(1 / (n : ℝ)) * (∑ j : Fin n, Y j ω ^ 2) - δ₁| ∂P ≤ _
  calc _ ≤ (∫ ω, |(1 / (n : ℝ)) * (∑ j : Fin n, Z j ω ^ 2) - δ₁| ∂P) + 2 * t ^ 3 / lam := hZ_diff_L1
    _ ≤ Real.sqrt (∫ ω, ((1 / (n : ℝ)) * (∑ j : Fin n, Z j ω ^ 2) - δ₁) ^ 2 ∂P) +
          2 * t ^ 3 / lam := add_le_add (integral_abs_le_sqrt_integral_sq hfZ2) le_rfl
    _ ≤ 13 * (d : ℝ) * (t ^ 3 + 1) / Real.sqrt lam + 3 * (d : ℝ) * (t ^ 3 + 1) / Real.sqrt lam :=
        add_le_add ((Real.sqrt_le_sqrt hL2).trans_eq hsqrt_L2) htail
    _ = 16 * (d : ℝ) * (K + 1) / (n : ℝ) ^ (1 / 4 : ℝ) := by rw [ht3, hsqrt_lam]; ring

/-- Subtensor-dissociated oscillation bound: the third-moment oscillation estimate holds under
dissociativity of only the `[4d - 2]`-subtensor `fun i ω ↦ X (fun r ↦ ⟨(i r).1, by omega⟩) ω`. -/
theorem tensorOsc_le_of_dissociated_subtensor (hd : 1 ≤ d) (h4 : 4 * d ≤ n) {P : Measure Ω}
    [IsProbabilityMeasure P] {X : (Fin d → Fin n) → Ω → ℝ}
    (hmeas : ∀ i, AEMeasurable (X i) P) (hExch : IsExchangeableFinTensor P X)
    (h3 : ∀ i, MemLp (X i) 3 P)
    (hK : ∀ i, ∫ ω, |X i ω| ^ 3 ∂P ≤ ∫ ω, |X (canonIdx₀ (by omega : 2 * d ≤ n)) ω| ^ 3 ∂P)
    (hdiss : IsDissociatedFinTensor P
      (fun (i : Fin d → Fin (4 * d - 2)) ω ↦ X (fun r ↦ ⟨(i r).1, by omega⟩) ω)) :
    tensorOsc hd (by omega : 2 * d ≤ n) P X ≤
      16 * (d : ℝ) * ((∫ ω, |X (canonIdx₀ (by omega : 2 * d ≤ n)) ω| ^ 3 ∂P) + 1) /
        (n : ℝ) ^ (1 / 4 : ℝ) := by
  let K : Finset (Fin (4 * d - 2)) := Finset.univ.filter (fun k ↦ k.1 < 2 * d - 1)
  let L : Finset (Fin (4 * d - 2)) := Finset.univ.filter (fun k ↦ 2 * d - 1 ≤ k.1)
  have hKL : Disjoint K L := Finset.disjoint_left.mpr fun k hk hl ↦ by
    have h1 := (Finset.mem_filter.mp hk).2; have h2 := (Finset.mem_filter.mp hl).2; omega
  let q₁ : Fin d → Fin (4 * d - 2) := fun r ↦ ⟨(pcIdx₁ hd h4 r).1, by rw [pcIdx₁_apply]; omega⟩
  let q₂ : Fin d → Fin (4 * d - 2) := fun r ↦ ⟨(pcIdx₂ hd h4 r).1, by
    by_cases hr : r.1 = 0
    · rw [pcIdx₂_apply_zero hd h4 hr]; omega
    · rw [pcIdx₂_apply_pos hd h4 hr]; omega⟩
  let q₃ : Fin d → Fin (4 * d - 2) := fun r ↦ ⟨(pcIdx₃ hd h4 r).1, by rw [pcIdx₃_apply]; omega⟩
  let q₄ : Fin d → Fin (4 * d - 2) := fun r ↦ ⟨(pcIdx₄ hd h4 r).1, by
    by_cases hr : r.1 = 0
    · rw [pcIdx₄_apply_zero hd h4 hr]; omega
    · rw [pcIdx₄_apply_pos hd h4 hr]; omega⟩
  have hq₁ : q₁ ∈ Fintype.piFinset fun _ : Fin d ↦ K := Fintype.mem_piFinset.mpr fun r ↦ by
    simp only [K, q₁, Finset.mem_filter, Finset.mem_univ, true_and, pcIdx₁_apply]; omega
  have hq₂ : q₂ ∈ Fintype.piFinset fun _ : Fin d ↦ K := Fintype.mem_piFinset.mpr fun r ↦ by
    simp only [K, q₂, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hr : r.1 = 0
    · rw [pcIdx₂_apply_zero hd h4 hr]; omega
    · rw [pcIdx₂_apply_pos hd h4 hr]; omega
  have hq₃ : q₃ ∈ Fintype.piFinset fun _ : Fin d ↦ L := Fintype.mem_piFinset.mpr fun r ↦ by
    simp only [L, q₃, Finset.mem_filter, Finset.mem_univ, true_and, pcIdx₃_apply]; omega
  have hq₄ : q₄ ∈ Fintype.piFinset fun _ : Fin d ↦ L := Fintype.mem_piFinset.mpr fun r ↦ by
    simp only [L, q₄, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hr : r.1 = 0
    · rw [pcIdx₄_apply_zero hd h4 hr]
    · rw [pcIdx₄_apply_pos hd h4 hr]; omega
  let φK : (↥(Fintype.piFinset fun _ : Fin d ↦ K) → ℝ) → ℝ × ℝ := fun z ↦ (z ⟨q₁, hq₁⟩, z ⟨q₂, hq₂⟩)
  let φL : (↥(Fintype.piFinset fun _ : Fin d ↦ L) → ℝ) → ℝ × ℝ := fun z ↦ (z ⟨q₃, hq₃⟩, z ⟨q₄, hq₄⟩)
  exact tensorOsc_le_of_indep_pc hd h4 hmeas hExch h3 hK
    ((hdiss K L hKL).comp (φ := φK) (ψ := φL)
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))

/-- Third-moment oscillation bound for an exchangeable, dissociated random tensor with entries
bounded in `L^3` by `X_{canonIdx₀}`. -/
theorem tensorOsc_le_of_dissociated (hd : 1 ≤ d) (h4 : 4 * d ≤ n) {P : Measure Ω}
    [IsProbabilityMeasure P] {X : (Fin d → Fin n) → Ω → ℝ}
    (hmeas : ∀ i, AEMeasurable (X i) P) (hExch : IsExchangeableFinTensor P X)
    (hdiss : IsDissociatedFinTensor P X) (h3 : ∀ i, MemLp (X i) 3 P)
    (hK : ∀ i, ∫ ω, |X i ω| ^ 3 ∂P ≤ ∫ ω, |X (canonIdx₀ (by omega : 2 * d ≤ n)) ω| ^ 3 ∂P) :
    tensorOsc hd (by omega : 2 * d ≤ n) P X ≤
      16 * (d : ℝ) * ((∫ ω, |X (canonIdx₀ (by omega : 2 * d ≤ n)) ω| ^ 3 ∂P) + 1) /
        (n : ℝ) ^ (1 / 4 : ℝ) := by
  let emb : Fin (4 * d - 2) ↪ Fin n :=
    ⟨fun k ↦ ⟨k.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  refine tensorOsc_le_of_dissociated_subtensor hd h4 hmeas hExch h3 hK (fun K L hKL ↦ ?_)
  let liftCube (S : Finset (Fin (4 * d - 2))) :
      (↥(Fintype.piFinset fun _ : Fin d ↦ S.map emb) → ℝ) →
        (↥(Fintype.piFinset fun _ : Fin d ↦ S) → ℝ) :=
    fun z q ↦ z ⟨fun r ↦ emb (q.1 r), Fintype.mem_piFinset.mpr fun r ↦
      Finset.mem_map_of_mem emb (Fintype.mem_piFinset.mp q.2 r)⟩
  exact (hdiss (K.map emb) (L.map emb) ((Finset.disjoint_map emb).mpr hKL)).comp
    (φ := liftCube K) (ψ := liftCube L)
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _)

/-- Third-moment oscillation bound for an exchangeable, dissociated random tensor with almost
everywhere vanishing generalized diagonal: both `MemLp (X i) 3 P` and the uniform third-moment
bound hold automatically for every `i` from `MemLp (X (canonIdx₀ _)) 3 P`. -/
theorem tensorOsc_le_of_dissociated_of_vanishingDiag (hd : 1 ≤ d) (h4 : 4 * d ≤ n) {P : Measure Ω}
    [IsProbabilityMeasure P] {X : (Fin d → Fin n) → Ω → ℝ}
    (hmeas : ∀ i, AEMeasurable (X i) P) (hExch : IsExchangeableFinTensor P X)
    (hdiss : IsDissociatedFinTensor P X)
    (hdiag : ∀ᵐ ω ∂P, IsVanishingDiagTensor (fun i ↦ X i ω))
    (h3 : MemLp (X (canonIdx₀ (by omega : 2 * d ≤ n))) 3 P) :
    tensorOsc hd (by omega : 2 * d ≤ n) P X ≤
      16 * (d : ℝ) * ((∫ ω, |X (canonIdx₀ (by omega : 2 * d ≤ n)) ω| ^ 3 ∂P) + 1) /
        (n : ℝ) ^ (1 / 4 : ℝ) := by
  have h2 : 2 * d ≤ n := by omega
  have h3all : ∀ i, MemLp (X i) 3 P := fun i ↦ by
    by_cases hi : Function.Injective i
    · exact (identDistrib_entry_of_injective h2 hmeas hExch hi).memLp_iff.mpr h3
    · exact (memLp_const (0 : ℝ)).ae_eq (hdiag.mono fun ω hω ↦ (hω i hi).symm)
  have hK : ∀ i, ∫ ω, |X i ω| ^ 3 ∂P ≤ ∫ ω, |X (canonIdx₀ h2) ω| ^ 3 ∂P := fun i ↦ by
    by_cases hi : Function.Injective i
    · exact le_of_eq (((identDistrib_entry_of_injective h2 hmeas hExch hi).comp
        (continuous_abs.measurable.pow_const 3)).integral_eq)
    · rw [integral_congr_ae (hdiag.mono fun ω hω ↦ show |X i ω| ^ 3 = 0 by simp [hω i hi]),
        integral_zero]; exact integral_nonneg fun _ ↦ by positivity
  exact tensorOsc_le_of_dissociated hd h4 hmeas hExch hdiss h3all hK

/-- Counterexample showing the necessity of vanishing diagonal or diagonal third-moment control:
for `d = 2` and any `n ≥ 8`, the deterministic diagonal tensor
`X (a, b) = if a = b then n^2 else 0` is exchangeable, symmetric, dissociated, and in `L^3`, yet
its oscillation strictly exceeds `16 * 2 * (E[|X_{(0,1)}|^3] + 1) / n^(1/4)`. -/
theorem counterexample_p12_7_nonvanishing_diag (hn : 8 ≤ n) :
    ∃ (X : (Fin 2 → Fin n) → Unit → ℝ),
      (∀ i, Measurable (X i)) ∧
      (∀ ω, IsSymmetricTensor (fun i ↦ X i ω)) ∧
      IsExchangeableFinTensor (Measure.dirac ()) X ∧
      IsDissociatedFinTensor (Measure.dirac ()) X ∧
      (∀ i, MemLp (X i) 3 (Measure.dirac ())) ∧
      16 * (2 : ℝ) * ((∫ ω, |X (canonIdx₀ (by omega : 2 * 2 ≤ n)) ω| ^ 3 ∂Measure.dirac ()) + 1) /
          (n : ℝ) ^ (1 / 4 : ℝ) <
        tensorOsc (by omega : 1 ≤ 2) (by omega : 2 * 2 ≤ n) (Measure.dirac ()) X := by
  let X : (Fin 2 → Fin n) → Unit → ℝ := fun i _ ↦ if i 0 = i 1 then (n : ℝ) ^ 2 else 0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow
    (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  refine ⟨X, fun _ ↦ measurable_const, fun _ i τ ↦ ?_, fun π ↦ ?_,
    fun _ _ _ ↦ by dsimp only [X]; exact indepFun_const_left _ _, fun _ ↦ memLp_const _, ?_⟩
  · have hiff : i (τ 0) = i (τ 1) ↔ i 0 = i 1 := by
      have hne : τ 0 ≠ τ 1 := fun h ↦ Fin.zero_ne_one (τ.injective h)
      generalize h0 : τ 0 = a at hne ⊢; generalize h1' : τ 1 = b at hne ⊢
      fin_cases a <;> fin_cases b
      · exact (hne rfl).elim
      · exact Iff.rfl
      · exact eq_comm
      · exact (hne rfl).elim
    simp only [X, Function.comp_apply, hiff]
  · rw [show (fun ω (i : Fin 2 → Fin n) ↦ X (π ∘ i) ω) = fun ω (i : Fin 2 → Fin n) ↦ X i ω from
      funext fun _ ↦ funext fun i ↦ by simp [X, π.injective.eq_iff]]
  · have h01 : canonIdx₀ (by omega : 2 * 2 ≤ n) 0 ≠ canonIdx₀ (by omega : 2 * 2 ≤ n) 1 := by
      intro h; have hv := congrArg Fin.val h; simp at hv
    have hK0 : ∫ ω, |X (canonIdx₀ (by omega : 2 * 2 ≤ n)) ω| ^ 3 ∂Measure.dirac () = 0 := by
      simp [X, h01]
    have hδ0 : tensorDelta (by omega : 2 * 2 ≤ n) 1 (by omega) (Measure.dirac ()) X = 0 := by
      simp [tensorDelta_def, X, h01]
    have hslice : ∀ j : Fin n,
        ∑ i ∈ Finset.univ.filter (fun i : Fin 2 → Fin n ↦ i ⟨0, by omega⟩ = j), X i () =
          (n : ℝ) ^ 2 := fun j ↦ by
      have hsing : (Finset.univ.filter (fun i : Fin 2 → Fin n ↦ i ⟨0, by omega⟩ = j)).filter
          (fun i ↦ i 0 = i 1) = {fun _ ↦ j} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨h0, h01'⟩ ↦ funext fun r ↦ ?_, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩
        fin_cases r
        · exact h0
        · exact h01'.symm.trans h0
      have hzero : ∑ i ∈ (Finset.univ.filter (fun i : Fin 2 → Fin n ↦ i ⟨0, by omega⟩ = j)).filter
          (fun i ↦ ¬i 0 = i 1), X i () = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [X, (Finset.mem_filter.mp hi).2]
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin 2 → Fin n ↦ i 0 = i 1),
        hsing, hzero, add_zero, Finset.sum_singleton]; simp [X]
    have hosc : tensorOsc (by omega : 1 ≤ 2) (by omega : 2 * 2 ≤ n) (Measure.dirac ()) X =
        (n : ℝ) ^ 2 := by
      rw [tensorOsc_def, hδ0, integral_dirac]
      simp only [hslice, sub_zero, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
        show ((1 / (n : ℝ)) * (n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 2 by field_simp [hn_pos.ne'],
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show (1 / (n : ℝ)) * ((n : ℝ) * (n : ℝ) ^ 2) = (n : ℝ) ^ 2 by field_simp [hn_pos.ne']]
      exact abs_of_nonneg (sq_nonneg (n : ℝ))
    rw [hK0, hosc]
    have h8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle : 16 * (2 : ℝ) * (0 + 1) / (n : ℝ) ^ (1 / 4 : ℝ) ≤ 32 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith

end DissociatedThirdMomentBound

end Papers.arxiv_2205_00708
