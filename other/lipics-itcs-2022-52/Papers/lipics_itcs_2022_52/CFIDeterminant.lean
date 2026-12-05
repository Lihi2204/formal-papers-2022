module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Dawar and Gregory Wilsenach, "Lower
   Bounds for Symmetric Circuits for the Determinant", lipics-itcs-2022-52, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.52. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_52.CFIGadget
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push

/-!
# Section 5.1 (Part 2): Uniform Matchings and Non-Zero Determinant (Lemmas 21–23)

This module proves Lemmas 21, 22, and 23 for the CFI bipartite graph `Γ̂` defined in
`Papers.lipics_itcs_2022_52.CFIGadget`:

* **Lemma 21** (`uniMatchFiber_card_and_sign`): each uniform matching fiber `μ(F, f)` has size
  `2^(2m)` and constant sign.
* **Lemma 22** (`sign_eq_of_same_twoFactor`): the sign depends only on the 2-factor `F`, not on
  the bit assignment `f`.
* **Lemma 23** (`det_cfiMatrix_eq_mul_sum_twoFactors`, `det_cfiMatrix_ne_zero`):
  `det(M) = 2^(4m) ∑_F sgn(F)`, which is non-zero over any characteristic-0 ring when `Γ` has an
  odd number of perfect matchings.
-/

namespace Papers.lipics_itcs_2022_52

open Equiv Equiv.Perm Finset Matrix

public section

/-! ### Uniform Matchings: 2-Factor Extraction, Fiber Size, and Sign (Lemmas 21 & 22) -/

/-- The 2-factor `F_μ : Fin m → Fin m → Bool` of a uniform matching `μ`. -/
def twoFactorOf {m : ℕ} (Γ : CubicBipartiteGraph m) (μ : Perm (CfiV m)) :
    Fin m → Fin m → Bool := fun u v =>
  if h : Γ.adj u v = true then
    let j := Γ.leftSlot u v h
    isInterEdgeLeft μ u j false || isInterEdgeLeft μ u j true
  else false

/-- The bit assignment `f_μ : Fin m → Fin m → Bool` of a uniform matching `μ`
(canonicalized to `false` outside `F_μ`). -/
def bitOf {m : ℕ} (Γ : CubicBipartiteGraph m) (μ : Perm (CfiV m)) :
    Fin m → Fin m → Bool := fun u v =>
  if h : Γ.adj u v = true then
    isInterEdgeLeft μ u (Γ.leftSlot u v h) true
  else false

/-- Canonical bit assignments supported on a 2-factor `F`. -/
def bitFuncs {m : ℕ} (F : Fin m → Fin m → Bool) : Finset (Fin m → Fin m → Bool) :=
  Finset.univ.filter fun f => ∀ u v, F u v = false → f u v = false

/-- The fiber `μ(F, f)` of uniform perfect matchings inducing `(F, f)`. -/
def uniMatchFiber {m : ℕ} (Γ : CubicBipartiteGraph m) (F f : Fin m → Fin m → Bool) :
    Finset (Perm (CfiV m)) :=
  (cfiUniformMatchings Γ).filter fun μ => twoFactorOf Γ μ = F ∧ bitOf Γ μ = f

/-- For any `μ ∈ cfiUniformMatchings Γ`, `twoFactorOf Γ μ` is a 2-factor and
`bitOf Γ μ ∈ bitFuncs (twoFactorOf Γ μ)`. -/
theorem twoFactorOf_mem_twoFactors {m : ℕ} (Γ : CubicBipartiteGraph m)
    {μ : Perm (CfiV m)} (hμ : μ ∈ cfiUniformMatchings Γ) :
    twoFactorOf Γ μ ∈ Γ.twoFactors ∧ bitOf Γ μ ∈ bitFuncs (twoFactorOf Γ μ) := by
  classical
  have hμm : μ ∈ cfiMatchings Γ := (Finset.mem_filter.mp hμ).1
  have huni : isUniformMatching μ = true := (Finset.mem_filter.mp hμ).2
  have hnot_both : ∀ u j,
      ¬(isInterEdgeLeft μ u j false = true ∧ isInterEdgeLeft μ u j true = true) := by
    intro u j ⟨h0, h1⟩
    simp only [isUniformMatching_def, decide_eq_true_eq] at huni
    have := huni (u, j)
    simp [h0, h1] at this
  have hsub : ∀ u v, twoFactorOf Γ μ u v = true → Γ.adj u v = true := by
    intro u v h
    unfold twoFactorOf at h
    by_cases ha : Γ.adj u v = true
    · exact ha
    · simp [ha] at h
  have hdegL : ∀ u : Fin m, (Finset.univ.filter fun v => twoFactorOf Γ μ u v = true).card = 2 := by
    intro u
    let S_in : Finset (Fin 3 × Bool) :=
      Finset.univ.image fun s : Fin 4 => (cfiMatch_inl_left hμm u s).choose
    have hS_in_card : S_in.card = 4 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro s₁ s₂ h
        dsimp only at h
        have h1 : μ (Sum.inl (u, s₁)) = μ (Sum.inl (u, s₂)) := by
          rw [(cfiMatch_inl_left hμm u s₁).choose_spec.1,
            (cfiMatch_inl_left hμm u s₂).choose_spec.1, h]
        exact (Prod.mk.inj (Sum.inl.inj (μ.injective h1))).2
    have hcompl_inter : ∀ o : Fin 3 × Bool,
        isInterEdgeLeft μ u o.1 o.2 = true ↔ o ∉ S_in := by
      intro ⟨j, b⟩
      constructor
      · intro hi hmem
        obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hmem
        have h1 := (cfiMatch_inl_left hμm u s).choose_spec.1
        rw [hs] at h1
        have hpre : μ⁻¹ (Sum.inr (u, j, b)) = Sum.inl (u, s) := by rw [← h1]; simp
        rw [isInterEdgeLeft_def] at hi; rw [hpre] at hi; simp at hi
      · intro hnot
        rw [isInterEdgeLeft_def]
        cases hpre : μ⁻¹ (Sum.inr (u, j, b)) with
        | inr _ => rfl
        | inl p =>
          rcases p with ⟨u', s⟩
          have h1 : μ (Sum.inl (u', s)) = Sum.inr (u, j, b) := by
            have := congrArg μ hpre; simpa using this.symm
          have h2 := (cfiMatch_inl_left hμm u' s).choose_spec.1
          have h12 : Sum.inr (u, j, b) = Sum.inr (u', (cfiMatch_inl_left hμm u' s).choose) :=
            h1.symm.trans h2
          have hu' : u = u' := (Prod.mk.inj (Sum.inr.inj h12)).1
          subst hu'
          have ho : (cfiMatch_inl_left hμm u s).choose = (j, b) :=
            (Prod.mk.inj (Sum.inr.inj h12)).2.symm
          exact absurd (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, ho⟩) hnot
    have hcnt2 : (Finset.univ.filter fun o : Fin 3 × Bool =>
        isInterEdgeLeft μ u o.1 o.2 = true).card = 2 := by
      have hEq : (Finset.univ.filter fun o : Fin 3 × Bool =>
          isInterEdgeLeft μ u o.1 o.2 = true) = S_inᶜ := by
        ext o; simp [hcompl_inter]
      rw [hEq, Finset.card_compl, hS_in_card]; decide
    rw [← hcnt2]
    symm
    refine Finset.card_bij (fun o _ => Γ.leftNbr u o.1) ?_ ?_ ?_
    · intro ⟨j, b⟩ ho
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
      unfold twoFactorOf
      simp only [Γ.adj_leftNbr u j, ↓reduceDIte]
      have hslot : Γ.leftSlot u (Γ.leftNbr u j) (Γ.adj_leftNbr u j) = j :=
        (Γ.leftNbr u).injective (Γ.leftNbr_leftSlot _)
      rw [hslot]
      cases b <;> simp [ho]
    · intro ⟨j₁, b₁⟩ h1 ⟨j₂, b₂⟩ h2 heq
      have hj : j₁ = j₂ := (Γ.leftNbr u).injective heq
      subst hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd ⟨h1, h2⟩ (hnot_both u j₁)
      · exact absurd ⟨h2, h1⟩ (hnot_both u j₁)
      · rfl
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have ha := hsub u v hv
      unfold twoFactorOf at hv
      simp only [ha, ↓reduceDIte] at hv
      set j := Γ.leftSlot u v ha
      rcases Bool.or_eq_true_iff.mp hv with h0 | h1
      · exact ⟨(j, false), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩, Γ.leftNbr_leftSlot ha⟩
      · exact ⟨(j, true), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, Γ.leftNbr_leftSlot ha⟩
  have hdegR : ∀ v : Fin m, (Finset.univ.filter fun u => twoFactorOf Γ μ u v = true).card = 2 := by
    intro v
    let S_in : Finset (Fin 3 × Bool) :=
      Finset.univ.image fun s : Fin 4 => (cfiMatch_inl_right hμm v s).choose
    have hS_in_card : S_in.card = 4 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro s₁ s₂ h
        dsimp only at h
        have h1 : μ⁻¹ (Sum.inl (v, s₁)) = μ⁻¹ (Sum.inl (v, s₂)) := by
          rw [(cfiMatch_inl_right hμm v s₁).choose_spec.1,
            (cfiMatch_inl_right hμm v s₂).choose_spec.1, h]
        exact (Prod.mk.inj (Sum.inl.inj (μ⁻¹.injective h1))).2
    have hcompl_right : ∀ o : Fin 3 × Bool,
        isInterEdgeLeft μ (Γ.rightNbr v o.1)
          (Γ.leftSlot (Γ.rightNbr v o.1) v (Γ.adj_rightNbr v o.1)) o.2 = true ↔ o ∉ S_in := by
      intro ⟨jv, b⟩
      set u := Γ.rightNbr v jv
      set ju := Γ.leftSlot u v (Γ.adj_rightNbr v jv)
      constructor
      · intro hi hmem
        obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hmem
        have hpre1 := cfiMatch_inter_right hμm hi
        have hpre2 := (cfiMatch_inl_right hμm v s).choose_spec.1
        rw [hs] at hpre2
        have hju_nbr : Γ.leftNbr u ju = v := Γ.leftNbr_leftSlot _
        have hsame :
            (Sum.inr (Γ.leftNbr u ju, Γ.rightSlot u (Γ.leftNbr u ju) (Γ.adj_leftNbr u ju), b) :
              CfiV m) =
            Sum.inr (v, jv, b) := by
          congr 1; refine Prod.ext hju_nbr (Prod.ext ?_ rfl)
          apply (Γ.rightNbr v).injective
          calc Γ.rightNbr v (Γ.rightSlot u (Γ.leftNbr u ju) (Γ.adj_leftNbr u ju))
              = Γ.rightNbr (Γ.leftNbr u ju)
                  (Γ.rightSlot u (Γ.leftNbr u ju) (Γ.adj_leftNbr u ju)) :=
                congrArg (fun w => Γ.rightNbr w _) hju_nbr.symm
            _ = u := Γ.rightNbr_rightSlot _
        rw [hsame] at hpre1
        have hcontra := μ⁻¹.injective (hpre1.trans hpre2.symm)
        exact Sum.inr_ne_inl hcontra
      · intro hnot
        have h1 := (Finset.mem_filter.mp hμm).2 (Sum.inr (v, jv, b))
        cases hμo : μ (Sum.inr (v, jv, b)) with
        | inl p =>
          rcases p with ⟨v', s⟩
          rw [hμo] at h1
          simp only [cfiAdj_inr_inl, Bool.and_eq_true, beq_iff_eq] at h1
          have hv' : v = v' := h1.1
          subst hv'
          have hpre : μ⁻¹ (Sum.inl (v, s)) = Sum.inr (v, jv, b) := by rw [← hμo]; simp
          have h2 := (cfiMatch_inl_right hμm v s).choose_spec.1
          have h12 : Sum.inr (v, jv, b) = Sum.inr (v, (cfiMatch_inl_right hμm v s).choose) :=
            hpre.symm.trans h2
          have ho : (cfiMatch_inl_right hμm v s).choose = (jv, b) :=
            (Prod.mk.inj (Sum.inr.inj h12)).2.symm
          exact absurd (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, ho⟩) hnot
        | inr p =>
          rcases p with ⟨u', ju', bu'⟩
          rw [hμo] at h1
          simp only [cfiAdj_inr_inr, Bool.and_eq_true, beq_iff_eq] at h1
          obtain ⟨⟨hr, hl⟩, hb⟩ := h1
          have hu' : u' = u := hr.symm
          subst hu' hb
          have hju' : ju' = ju := (Γ.leftNbr u).injective (hl.trans (Γ.leftNbr_leftSlot _).symm)
          subst hju'
          have hpre : μ⁻¹ (Sum.inr (u, ju, b)) = Sum.inr (v, jv, b) := by rw [← hμo]; simp
          rw [isInterEdgeLeft_def, hpre]
    have hcnt2 : (Finset.univ.filter fun o : Fin 3 × Bool =>
        isInterEdgeLeft μ (Γ.rightNbr v o.1)
          (Γ.leftSlot (Γ.rightNbr v o.1) v (Γ.adj_rightNbr v o.1)) o.2 = true).card = 2 := by
      have hEq : (Finset.univ.filter fun o : Fin 3 × Bool =>
          isInterEdgeLeft μ (Γ.rightNbr v o.1)
            (Γ.leftSlot (Γ.rightNbr v o.1) v (Γ.adj_rightNbr v o.1)) o.2 = true) = S_inᶜ := by
        ext o; simp [hcompl_right]
      rw [hEq, Finset.card_compl, hS_in_card]; decide
    rw [← hcnt2]
    symm
    refine Finset.card_bij (fun o _ => Γ.rightNbr v o.1) ?_ ?_ ?_
    · intro ⟨jv, b⟩ ho
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
      unfold twoFactorOf
      simp only [Γ.adj_rightNbr v jv, ↓reduceDIte]
      cases b <;> simp [ho]
    · intro ⟨j₁, b₁⟩ h1 ⟨j₂, b₂⟩ h2 heq
      have hj : j₁ = j₂ := (Γ.rightNbr v).injective heq
      subst hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd ⟨h1, h2⟩ (hnot_both _ _)
      · exact absurd ⟨h2, h1⟩ (hnot_both _ _)
      · rfl
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have ha := hsub u v hu
      unfold twoFactorOf at hu
      simp only [ha, ↓reduceDIte] at hu
      set jv := Γ.rightSlot u v ha
      have hrv : Γ.rightNbr v jv = u := Γ.rightNbr_rightSlot ha
      rcases Bool.or_eq_true_iff.mp hu with h0 | h1
      · refine ⟨(jv, false), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hrv⟩
        simpa [hrv] using h0
      · refine ⟨(jv, true), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hrv⟩
        simpa [hrv] using h1
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hsub, hdegL, hdegR⟩⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  intro u v hF
  unfold twoFactorOf at hF
  unfold bitOf
  split_ifs with ha
  · simp only [ha, ↓reduceDIte, Bool.or_eq_false_iff] at hF
    exact hF.2
  · rfl

/-- Helper: extract the two ordered distinct slots `j₁ < j₂ : Fin 3` of a left vertex `u` in a
2-factor `F`. -/
private theorem twoFactor_left_slots {m : ℕ} {Γ : CubicBipartiteGraph m} {F : Fin m → Fin m → Bool}
    (hF : Γ.IsTwoFactor F) (u : Fin m) :
    ∃ j₁ j₂ : Fin 3, j₁ < j₂ ∧
      ∀ j : Fin 3, F u (Γ.leftNbr u j) = true ↔ j = j₁ ∨ j = j₂ := by
  let S : Finset (Fin 3) := Finset.univ.filter fun j => F u (Γ.leftNbr u j) = true
  have hScard : S.card = 2 := by
    rw [← hF.2.1 u]
    refine Finset.card_bij (fun j _ => Γ.leftNbr u j) ?_ ?_ ?_
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h; exact (Γ.leftNbr u).injective h
    · intro v hv
      have hfv := (Finset.mem_filter.mp hv).2
      have ha := hF.1 u v hfv
      exact ⟨Γ.leftSlot u v ha,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [Γ.leftNbr_leftSlot ha]⟩,
        Γ.leftNbr_leftSlot ha⟩
  obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hScard
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨a, b, hlt, fun j => by simpa [S] using Finset.ext_iff.mp hSab j⟩
  · refine ⟨b, a, hgt, fun j => by simpa [S, or_comm] using Finset.ext_iff.mp hSab j⟩

/-- Helper: extract the two ordered distinct slots `j₁ < j₂ : Fin 3` of a right vertex `v` in a
2-factor `F`. -/
private theorem twoFactor_right_slots {m : ℕ} {Γ : CubicBipartiteGraph m} {F : Fin m → Fin m → Bool}
    (hF : Γ.IsTwoFactor F) (v : Fin m) :
    ∃ j₁ j₂ : Fin 3, j₁ < j₂ ∧
      ∀ j : Fin 3, F (Γ.rightNbr v j) v = true ↔ j = j₁ ∨ j = j₂ := by
  let S : Finset (Fin 3) := Finset.univ.filter fun j => F (Γ.rightNbr v j) v = true
  have hScard : S.card = 2 := by
    rw [← hF.2.2 v]
    refine Finset.card_bij (fun j _ => Γ.rightNbr v j) ?_ ?_ ?_
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h; exact (Γ.rightNbr v).injective h
    · intro u hu
      have hfu := (Finset.mem_filter.mp hu).2
      have ha := hF.1 u v hfu
      exact ⟨Γ.rightSlot u v ha,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [Γ.rightNbr_rightSlot ha]⟩,
        Γ.rightNbr_rightSlot ha⟩
  obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hScard
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨a, b, hlt, fun j => ?_⟩
    have := Finset.ext_iff.mp hSab j
    simpa [S] using this
  · refine ⟨b, a, hgt, fun j => ?_⟩
    have := Finset.ext_iff.mp hSab j
    simpa [S, or_comm] using this

/-- **Lemma 21**: For every 2-factor `F` of `Γ` and every `f ∈ bitFuncs F`,
`(uniMatchFiber Γ F f).card = 2 ^ (2 * m)` and all matchings in `uniMatchFiber Γ F f` have the
exact same sign. -/
theorem uniMatchFiber_card_and_sign {m : ℕ} (Γ : CubicBipartiteGraph m)
    {F : Fin m → Fin m → Bool} (hF : F ∈ Γ.twoFactors)
    {f : Fin m → Fin m → Bool} (hf : f ∈ bitFuncs F) :
    (uniMatchFiber Γ F f).card = 2 ^ (2 * m) ∧
    ∀ μ₁ ∈ uniMatchFiber Γ F f, ∀ μ₂ ∈ uniMatchFiber Γ F f,
      Perm.sign μ₁ = Perm.sign μ₂ := by
  classical
  have hFspec : Γ.IsTwoFactor F := (Finset.mem_filter.mp hF).2
  have hfspec : ∀ u v, F u v = false → f u v = false := (Finset.mem_filter.mp hf).2
  -- For each `u : Fin m`, pick its 2-element local matching pair `(L₁ u, L₂ u)` and 3-cycle `σL u`.
  let slotL (u : Fin m) := twoFactor_left_slots hFspec u
  let jL1 (u : Fin m) : Fin 3 := (slotL u).choose
  let jL2 (u : Fin m) : Fin 3 := (slotL u).choose_spec.choose
  have hjL_lt : ∀ u, jL1 u < jL2 u := fun u => (slotL u).choose_spec.choose_spec.1
  have hjL_iff : ∀ u j, F u (Γ.leftNbr u j) = true ↔ j = jL1 u ∨ j = jL2 u := fun u =>
    (slotL u).choose_spec.choose_spec.2
  let bL1 (u : Fin m) : Bool := f u (Γ.leftNbr u (jL1 u))
  let bL2 (u : Fin m) : Bool := f u (Γ.leftNbr u (jL2 u))
  let locL (u : Fin m) := localUniform_card_and_sign (ne_of_lt (hjL_lt u)) (bL1 u) (bL2 u)
  let fL (u : Fin m) (c : Bool) : Fin 4 → Fin 3 × Bool :=
    if c then (locL u).choose_spec.choose else (locL u).choose
  -- Symmetrically for each `v : Fin m`, pick `(fR v false, fR v true)`.
  let slotR (v : Fin m) := twoFactor_right_slots hFspec v
  let jR1 (v : Fin m) : Fin 3 := (slotR v).choose
  let jR2 (v : Fin m) : Fin 3 := (slotR v).choose_spec.choose
  have hjR_lt : ∀ v, jR1 v < jR2 v := fun v => (slotR v).choose_spec.choose_spec.1
  have hjR_iff : ∀ v j, F (Γ.rightNbr v j) v = true ↔ j = jR1 v ∨ j = jR2 v := fun v =>
    (slotR v).choose_spec.choose_spec.2
  let bR1 (v : Fin m) : Bool := f (Γ.rightNbr v (jR1 v)) v
  let bR2 (v : Fin m) : Bool := f (Γ.rightNbr v (jR2 v)) v
  let locR (v : Fin m) := localUniform_card_and_sign (ne_of_lt (hjR_lt v)) (bR1 v) (bR2 v)
  let fR (v : Fin m) (c : Bool) : Fin 4 → Fin 3 × Bool :=
    if c then (locR v).choose_spec.choose else (locR v).choose
  have hfL_mem : ∀ u c, fL u c ∈ validUniformLocal (jL1 u) (jL2 u) (bL1 u) (bL2 u) := by
    intro u c
    cases c
    · exact ((locL u).choose_spec.choose_spec.2.1 _).mpr (Or.inl rfl)
    · exact ((locL u).choose_spec.choose_spec.2.1 _).mpr (Or.inr rfl)
  have hfR_mem : ∀ v c, fR v c ∈ validUniformLocal (jR1 v) (jR2 v) (bR1 v) (bR2 v) := by
    intro v c
    cases c
    · exact ((locR v).choose_spec.choose_spec.2.1 _).mpr (Or.inl rfl)
    · exact ((locR v).choose_spec.choose_spec.2.1 _).mpr (Or.inr rfl)
  have him_uni : ∀ (a c : Fin 3) (ba bc : Bool) (g : Fin 4 → Fin 3 × Bool),
      a ≠ c → g ∈ validUniformLocal a c ba bc →
      ∀ o : Fin 3 × Bool, (o ≠ (a, ba) ∧ o ≠ (c, bc)) ↔ ∃ s : Fin 4, g s = o := by
    intro a c ba bc g hac hg
    obtain ⟨hgi, hgn, _⟩ := (Finset.mem_filter.mp hg).2
    let T : Finset (Fin 3 × Bool) := Finset.univ.filter fun o => o ≠ (a, ba) ∧ o ≠ (c, bc)
    have hTcard : T.card = 4 := by
      have hne_pair : (a, ba) ≠ (c, bc) := fun h => hac (Prod.mk.inj h).1
      have hEq : T = ({(a, ba), (c, bc)} : Finset (Fin 3 × Bool))ᶜ := by
        ext o; simp [T]
      rw [hEq, Finset.card_compl, Finset.card_pair hne_pair]; decide
    have him : Finset.univ.image g = T := by
      apply Finset.eq_of_subset_of_card_le
      · intro o ho
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ho
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgn s⟩
      · rw [Finset.card_image_of_injective _ hgi, Finset.card_univ, Fintype.card_fin, hTcard]
    intro o
    have : o ∈ T ↔ o ∈ Finset.univ.image g := by rw [him]
    simpa [T] using this
  let build : (Fin m → Bool) × (Fin m → Bool) → Perm (CfiV m) := fun ⟨cL, cR⟩ =>
    let toF : CfiV m → CfiV m
      | Sum.inl (u, s) => Sum.inr (u, fL u (cL u) s)
      | Sum.inr (v, jv, b) =>
        if h : (jv, b) = (jR1 v, bR1 v) ∨ (jv, b) = (jR2 v, bR2 v) then
          Sum.inr (Γ.rightNbr v jv, Γ.leftSlot (Γ.rightNbr v jv) v (Γ.adj_rightNbr v jv), b)
        else
          have hex : ∃ s : Fin 4, fR v (cR v) s = (jv, b) :=
            (him_uni _ _ _ _ _ (ne_of_lt (hjR_lt v)) (hfR_mem v (cR v)) (jv, b)).mp
              (not_or.mp h)
          Sum.inl (v, hex.choose)
    let invF : CfiV m → CfiV m
      | Sum.inl (v, s) => Sum.inr (v, fR v (cR v) s)
      | Sum.inr (u, ju, b) =>
        if h : (ju, b) = (jL1 u, bL1 u) ∨ (ju, b) = (jL2 u, bL2 u) then
          Sum.inr (Γ.leftNbr u ju, Γ.rightSlot u (Γ.leftNbr u ju) (Γ.adj_leftNbr u ju), b)
        else
          have hex : ∃ s : Fin 4, fL u (cL u) s = (ju, b) :=
            (him_uni _ _ _ _ _ (ne_of_lt (hjL_lt u)) (hfL_mem u (cL u)) (ju, b)).mp
              (not_or.mp h)
          Sum.inl (u, hex.choose)
    have hactive_R : ∀ v jv b,
        ((jv, b) = (jR1 v, bR1 v) ∨ (jv, b) = (jR2 v, bR2 v)) ↔
        (F (Γ.rightNbr v jv) v = true ∧ f (Γ.rightNbr v jv) v = b) := by
      intro v jv b
      constructor
      · rintro (h | h)
        · have hj := (Prod.mk.inj h).1; have hb := (Prod.mk.inj h).2
          subst hj hb
          exact ⟨(hjR_iff v (jR1 v)).mpr (Or.inl rfl), rfl⟩
        · have hj := (Prod.mk.inj h).1; have hb := (Prod.mk.inj h).2
          subst hj hb
          exact ⟨(hjR_iff v (jR2 v)).mpr (Or.inr rfl), rfl⟩
      · rintro ⟨hFv, hfv⟩
        rcases (hjR_iff v jv).mp hFv with rfl | rfl
        · left; exact Prod.ext rfl hfv.symm
        · right; exact Prod.ext rfl hfv.symm
    have hactive_L : ∀ u ju b,
        ((ju, b) = (jL1 u, bL1 u) ∨ (ju, b) = (jL2 u, bL2 u)) ↔
        (F u (Γ.leftNbr u ju) = true ∧ f u (Γ.leftNbr u ju) = b) := by
      intro u ju b
      constructor
      · rintro (h | h)
        · have hj := (Prod.mk.inj h).1; have hb := (Prod.mk.inj h).2
          subst hj hb
          exact ⟨(hjL_iff u (jL1 u)).mpr (Or.inl rfl), rfl⟩
        · have hj := (Prod.mk.inj h).1; have hb := (Prod.mk.inj h).2
          subst hj hb
          exact ⟨(hjL_iff u (jL2 u)).mpr (Or.inr rfl), rfl⟩
      · rintro ⟨hFu, hfu⟩
        rcases (hjL_iff u ju).mp hFu with rfl | rfl
        · left; exact Prod.ext rfl hfu.symm
        · right; exact Prod.ext rfl hfu.symm
    { toFun := toF
      invFun := invF
      left_inv := by
        rintro (⟨u, s⟩ | ⟨v, jv, b⟩)
        · dsimp only [toF, invF]
          have hnot : ¬((fL u (cL u) s) = (jL1 u, bL1 u) ∨
              (fL u (cL u) s) = (jL2 u, bL2 u)) := by
            have := (Finset.mem_filter.mp (hfL_mem u (cL u))).2.2.1 s
            exact not_or.mpr this
          simp only [hnot, ↓reduceDIte]
          congr 2
          have hgi := (Finset.mem_filter.mp (hfL_mem u (cL u))).2.1
          exact hgi ((him_uni _ _ _ _ _ (ne_of_lt (hjL_lt u)) (hfL_mem u (cL u))
            (fL u (cL u) s)).mp (not_or.mp hnot)).choose_spec
        · dsimp only [toF, invF]
          by_cases h : (jv, b) = (jR1 v, bR1 v) ∨ (jv, b) = (jR2 v, bR2 v)
          · simp only [h, ↓reduceDIte]
            obtain ⟨hFv, hfv⟩ := (hactive_R v jv b).mp h
            have hL : (Γ.leftSlot (Γ.rightNbr v jv) v (Γ.adj_rightNbr v jv), b) =
                (jL1 (Γ.rightNbr v jv), bL1 (Γ.rightNbr v jv)) ∨
                (Γ.leftSlot (Γ.rightNbr v jv) v (Γ.adj_rightNbr v jv), b) =
                (jL2 (Γ.rightNbr v jv), bL2 (Γ.rightNbr v jv)) :=
              (hactive_L _ _ b).mpr ⟨by rwa [Γ.leftNbr_leftSlot], by rwa [Γ.leftNbr_leftSlot]⟩
            simp only [hL, ↓reduceDIte]
            congr 1
            refine Prod.ext (Γ.leftNbr_leftSlot _) (Prod.ext ?_ rfl)
            apply (Γ.rightNbr v).injective
            have h2 : Γ.leftNbr (Γ.rightNbr v jv)
                (Γ.leftSlot (Γ.rightNbr v jv) v (Γ.adj_rightNbr v jv)) = v :=
              Γ.leftNbr_leftSlot _
            calc Γ.rightNbr v (Γ.rightSlot (Γ.rightNbr v jv)
                  (Γ.leftNbr (Γ.rightNbr v jv)
                    (Γ.leftSlot (Γ.rightNbr v jv) v (Γ.adj_rightNbr v jv)))
                  (Γ.adj_leftNbr _ _))
                = Γ.rightNbr (Γ.leftNbr (Γ.rightNbr v jv)
                    (Γ.leftSlot (Γ.rightNbr v jv) v (Γ.adj_rightNbr v jv)))
                  (Γ.rightSlot (Γ.rightNbr v jv)
                    (Γ.leftNbr (Γ.rightNbr v jv)
                      (Γ.leftSlot (Γ.rightNbr v jv) v (Γ.adj_rightNbr v jv)))
                    (Γ.adj_leftNbr _ _)) :=
                  congrArg (fun w => Γ.rightNbr w _) h2.symm
              _ = Γ.rightNbr v jv := Γ.rightNbr_rightSlot _
          · simp only [h, ↓reduceDIte]
            have heq := Exists.choose_spec
              ((him_uni _ _ _ _ _ (ne_of_lt (hjR_lt v)) (hfR_mem v (cR v)) (jv, b)).mp
                (not_or.mp h))
            congr 1; exact Prod.ext rfl heq
      right_inv := by
        rintro (⟨v, s⟩ | ⟨u, ju, b⟩)
        · dsimp only [toF, invF]
          have hnot : ¬((fR v (cR v) s) = (jR1 v, bR1 v) ∨
              (fR v (cR v) s) = (jR2 v, bR2 v)) := by
            have := (Finset.mem_filter.mp (hfR_mem v (cR v))).2.2.1 s
            exact not_or.mpr this
          simp only [hnot, ↓reduceDIte]
          congr 2
          have hgi := (Finset.mem_filter.mp (hfR_mem v (cR v))).2.1
          exact hgi ((him_uni _ _ _ _ _ (ne_of_lt (hjR_lt v)) (hfR_mem v (cR v))
            (fR v (cR v) s)).mp (not_or.mp hnot)).choose_spec
        · dsimp only [toF, invF]
          by_cases h : (ju, b) = (jL1 u, bL1 u) ∨ (ju, b) = (jL2 u, bL2 u)
          · simp only [h, ↓reduceDIte]
            obtain ⟨hFu, hfu⟩ := (hactive_L u ju b).mp h
            have hR : (Γ.rightSlot u (Γ.leftNbr u ju) (Γ.adj_leftNbr u ju), b) =
                (jR1 (Γ.leftNbr u ju), bR1 (Γ.leftNbr u ju)) ∨
                (Γ.rightSlot u (Γ.leftNbr u ju) (Γ.adj_leftNbr u ju), b) =
                (jR2 (Γ.leftNbr u ju), bR2 (Γ.leftNbr u ju)) :=
              (hactive_R _ _ b).mpr ⟨by rwa [Γ.rightNbr_rightSlot], by rwa [Γ.rightNbr_rightSlot]⟩
            simp only [hR, ↓reduceDIte]
            congr 1
            refine Prod.ext (Γ.rightNbr_rightSlot _) (Prod.ext ?_ rfl)
            apply (Γ.leftNbr u).injective
            have h2 : Γ.rightNbr (Γ.leftNbr u ju)
                (Γ.rightSlot u (Γ.leftNbr u ju) (Γ.adj_leftNbr u ju)) = u :=
              Γ.rightNbr_rightSlot _
            calc Γ.leftNbr u (Γ.leftSlot (Γ.rightNbr (Γ.leftNbr u ju)
                  (Γ.rightSlot u (Γ.leftNbr u ju) (Γ.adj_leftNbr u ju)))
                  (Γ.leftNbr u ju) (Γ.adj_rightNbr _ _))
                = Γ.leftNbr (Γ.rightNbr (Γ.leftNbr u ju)
                    (Γ.rightSlot u (Γ.leftNbr u ju) (Γ.adj_leftNbr u ju)))
                  (Γ.leftSlot (Γ.rightNbr (Γ.leftNbr u ju)
                    (Γ.rightSlot u (Γ.leftNbr u ju) (Γ.adj_leftNbr u ju)))
                    (Γ.leftNbr u ju) (Γ.adj_rightNbr _ _)) :=
                  congrArg (fun w => Γ.leftNbr w _) h2.symm
              _ = Γ.leftNbr u ju := Γ.leftNbr_leftSlot _
          · simp only [h, ↓reduceDIte]
            have heq := Exists.choose_spec
              ((him_uni _ _ _ _ _ (ne_of_lt (hjL_lt u)) (hfL_mem u (cL u)) (ju, b)).mp
                (not_or.mp h))
            congr 1; exact Prod.ext rfl heq }
  have hbuild_mem : ∀ p : (Fin m → Bool) × (Fin m → Bool), build p ∈ uniMatchFiber Γ F f := by
    rintro ⟨cL, cR⟩
    have hmatch : build (cL, cR) ∈ cfiMatchings Γ := by
      rw [mem_cfiMatchings]
      intro x
      rcases x with ⟨u, s⟩ | ⟨v, jv, b⟩
      · simp only [build, Equiv.coe_fn_mk, cfiAdj_inl_inr, beq_self_eq_true, Bool.true_and]
        exact (Finset.mem_filter.mp (hfL_mem u (cL u))).2.2.2 s
      · dsimp only [build, Equiv.coe_fn_mk]
        split_ifs with h
        · simp [cfiAdj_inr_inr, Γ.leftNbr_leftSlot]
        · have hex := (him_uni _ _ _ _ _ (ne_of_lt (hjR_lt v)) (hfR_mem v (cR v)) (jv, b)).mp
            (not_or.mp h)
          have hchoose := hex.choose_spec
          have hadj := (Finset.mem_filter.mp (hfR_mem v (cR v))).2.2.2 hex.choose
          rw [hchoose] at hadj
          simp [cfiAdj_inr_inl, hadj]
    have hinter : ∀ u ju b, isInterEdgeLeft (build (cL, cR)) u ju b =
        decide ((ju, b) = (jL1 u, bL1 u) ∨ (ju, b) = (jL2 u, bL2 u)) := by
      intro u ju b
      rw [isInterEdgeLeft_def]
      change (match (build (cL, cR)).symm (Sum.inr (u, ju, b)) with
        | Sum.inr _ => true | Sum.inl _ => false) = _
      dsimp only [build, Equiv.symm_mk, Equiv.coe_fn_mk]
      by_cases h : (ju, b) = (jL1 u, bL1 u) ∨ (ju, b) = (jL2 u, bL2 u)
      · simp only [h, ↓reduceDIte, decide_true]
      · simp only [h, ↓reduceDIte, decide_false]
    have huni : isUniformMatching (build (cL, cR)) = true := by
      simp only [isUniformMatching_def, decide_eq_true_eq]
      intro ⟨u, ju⟩
      rw [hinter, hinter]
      by_cases h1 : (ju, false) = (jL1 u, bL1 u) ∨ (ju, false) = (jL2 u, bL2 u)
      · by_cases h2 : (ju, true) = (jL1 u, bL1 u) ∨ (ju, true) = (jL2 u, bL2 u)
        · exfalso
          have hne := ne_of_lt (hjL_lt u)
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · have hb1 := (Prod.mk.inj h1).2; have hb2 := (Prod.mk.inj h2).2
            rw [← hb1] at hb2; exact Bool.false_ne_true hb2.symm
          · exact hne ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).1)
          · exact hne ((Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h1).1)
          · have hb1 := (Prod.mk.inj h1).2; have hb2 := (Prod.mk.inj h2).2
            rw [← hb1] at hb2; exact Bool.false_ne_true hb2.symm
        · simp only [h1, h2, decide_true, decide_false]; decide
      · simp only [h1, decide_false, Bool.false_and]; decide
    have htwo : twoFactorOf Γ (build (cL, cR)) = F := by
      funext u v
      unfold twoFactorOf
      by_cases ha : Γ.adj u v = true
      · simp only [ha, ↓reduceDIte, hinter]
        set ju := Γ.leftSlot u v ha
        have hvn : Γ.leftNbr u ju = v := Γ.leftNbr_leftSlot ha
        cases hFv : F u v
        · rw [← hvn] at hFv
          have hnot : ¬(ju = jL1 u ∨ ju = jL2 u) := by rw [← hjL_iff u ju, hFv]; decide
          have h1 : ¬((ju, false) = (jL1 u, bL1 u) ∨ (ju, false) = (jL2 u, bL2 u)) := by
            rintro (h | h)
            · exact hnot (Or.inl (Prod.mk.inj h).1)
            · exact hnot (Or.inr (Prod.mk.inj h).1)
          have h2 : ¬((ju, true) = (jL1 u, bL1 u) ∨ (ju, true) = (jL2 u, bL2 u)) := by
            rintro (h | h)
            · exact hnot (Or.inl (Prod.mk.inj h).1)
            · exact hnot (Or.inr (Prod.mk.inj h).1)
          simp only [h1, h2, decide_false, Bool.or_self]
        · rw [← hvn] at hFv
          rcases (hjL_iff u ju).mp hFv with hj | hj
          · rw [hj]; cases bL1 u <;> simp
          · rw [hj]; cases bL2 u <;> simp
      · have hfa : Γ.adj u v = false := Bool.eq_false_iff.mpr ha
        simp only [hfa, Bool.false_eq_true, ↓reduceDIte]
        cases hFv : F u v
        · rfl
        · exact absurd (hFspec.1 u v hFv) ha
    have hbit : bitOf Γ (build (cL, cR)) = f := by
      funext u v
      unfold bitOf
      by_cases ha : Γ.adj u v = true
      · simp only [ha, ↓reduceDIte, hinter]
        set ju := Γ.leftSlot u v ha
        have hvn : Γ.leftNbr u ju = v := Γ.leftNbr_leftSlot ha
        cases hFv : F u v
        · have hfv := hfspec u v hFv
          rw [hfv]
          rw [← hvn] at hFv
          have hnot : ¬(ju = jL1 u ∨ ju = jL2 u) := by rw [← hjL_iff u ju, hFv]; decide
          have h2 : ¬((ju, true) = (jL1 u, bL1 u) ∨ (ju, true) = (jL2 u, bL2 u)) := by
            rintro (h | h)
            · exact hnot (Or.inl (Prod.mk.inj h).1)
            · exact hnot (Or.inr (Prod.mk.inj h).1)
          simp only [h2, decide_false]
        · rw [← hvn] at hFv ⊢
          rcases (hjL_iff u ju).mp hFv with hj | hj
          · rw [hj]
            have hne := ne_of_lt (hjL_lt u)
            cases hb : f u (Γ.leftNbr u (jL1 u)) <;> simp [bL1, hb, hne]
          · rw [hj]
            have hne := (ne_of_lt (hjL_lt u)).symm
            cases hb : f u (Γ.leftNbr u (jL2 u)) <;> simp [bL2, hb, hne]
      · have hfa : Γ.adj u v = false := Bool.eq_false_iff.mpr ha
        simp only [hfa, Bool.false_eq_true, ↓reduceDIte]
        have hFv : F u v = false := by
          cases h : F u v
          · rfl
          · exact absurd (hFspec.1 u v h) ha
        exact (hfspec u v hFv).symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmatch, huni⟩, htwo, hbit⟩
  have hbuild_inj : Function.Injective build := by
    rintro ⟨cL₁, cR₁⟩ ⟨cL₂, cR₂⟩ heq
    refine Prod.ext ?_ ?_
    · funext u
      have h1 : fL u (cL₁ u) = fL u (cL₂ u) := by
        funext s
        have := congrArg (fun π : Perm (CfiV m) => π (Sum.inl (u, s))) heq
        exact (Prod.mk.inj (Sum.inr.inj this)).2
      have hne := (locL u).choose_spec.choose_spec.1
      cases hc1 : cL₁ u <;> cases hc2 : cL₂ u <;> simp_all [fL]
    · funext v
      have h1 : fR v (cR₁ v) = fR v (cR₂ v) := by
        funext s
        have := congrArg (fun π : Perm (CfiV m) => π⁻¹ (Sum.inl (v, s))) heq
        exact (Prod.mk.inj (Sum.inr.inj this)).2
      have hne := (locR v).choose_spec.choose_spec.1
      cases hc1 : cR₁ v <;> cases hc2 : cR₂ v <;> simp_all [fR]
  have hbuild_surj : ∀ μ ∈ uniMatchFiber Γ F f, ∃ p, build p = μ := by
    intro μ hμ
    obtain ⟨hμu, htwo, hbit⟩ := Finset.mem_filter.mp hμ
    have hμm : μ ∈ cfiMatchings Γ := (Finset.mem_filter.mp hμu).1
    have huni : isUniformMatching μ = true := (Finset.mem_filter.mp hμu).2
    have hinter_μ : ∀ u ju b, isInterEdgeLeft μ u ju b = true ↔
        ((ju, b) = (jL1 u, bL1 u) ∨ (ju, b) = (jL2 u, bL2 u)) := by
      intro u ju b
      set v := Γ.leftNbr u ju
      have ha : Γ.adj u v = true := Γ.adj_leftNbr u ju
      have hslot : Γ.leftSlot u v ha = ju := (Γ.leftNbr u).injective (Γ.leftNbr_leftSlot ha)
      have hFuv : twoFactorOf Γ μ u v = F u v := congrFun (congrFun htwo u) v
      have hfuv : bitOf Γ μ u v = f u v := congrFun (congrFun hbit u) v
      unfold twoFactorOf at hFuv; simp only [ha, ↓reduceDIte, hslot] at hFuv
      unfold bitOf at hfuv; simp only [ha, ↓reduceDIte, hslot] at hfuv
      have hnot_both :
          ¬(isInterEdgeLeft μ u ju false = true ∧ isInterEdgeLeft μ u ju true = true) := by
        intro ⟨h0, h1⟩
        simp only [isUniformMatching_def, decide_eq_true_eq] at huni
        have := huni (u, ju)
        simp [h0, h1] at this
      constructor
      · intro hi
        have hFtrue : F u v = true := by rw [← hFuv]; cases b <;> simp [hi]
        rcases (hjL_iff u ju).mp hFtrue with hju | hju
        · left; refine Prod.ext hju ?_
          subst hju
          cases b
          · dsimp only [bL1, v] at hfuv ⊢
            cases h1 : isInterEdgeLeft μ u (jL1 u) true
            · rw [← hfuv, h1]
            · exact absurd ⟨hi, h1⟩ hnot_both
          · dsimp only [bL1, v] at hfuv ⊢
            rw [← hfuv, hi]
        · right; refine Prod.ext hju ?_
          subst hju
          cases b
          · dsimp only [bL2, v] at hfuv ⊢
            cases h1 : isInterEdgeLeft μ u (jL2 u) true
            · rw [← hfuv, h1]
            · exact absurd ⟨hi, h1⟩ hnot_both
          · dsimp only [bL2, v] at hfuv ⊢
            rw [← hfuv, hi]
      · rintro (h | h)
        · have hj := (Prod.mk.inj h).1; have hb := (Prod.mk.inj h).2
          subst hj hb
          have hFtrue : F u (Γ.leftNbr u (jL1 u)) = true := (hjL_iff u (jL1 u)).mpr (Or.inl rfl)
          rw [← hFuv] at hFtrue
          cases hb' : bL1 u
          · have h1f : isInterEdgeLeft μ u (jL1 u) true = false := by rwa [hfuv]
            rw [h1f, Bool.or_false] at hFtrue; exact hFtrue
          · rwa [hfuv]
        · have hj := (Prod.mk.inj h).1; have hb := (Prod.mk.inj h).2
          subst hj hb
          have hFtrue : F u (Γ.leftNbr u (jL2 u)) = true := (hjL_iff u (jL2 u)).mpr (Or.inr rfl)
          rw [← hFuv] at hFtrue
          cases hb' : bL2 u
          · have h1f : isInterEdgeLeft μ u (jL2 u) true = false := by rwa [hfuv]
            rw [h1f, Bool.or_false] at hFtrue; exact hFtrue
          · rwa [hfuv]
    have hL_ex : ∀ u, ∃ c : Bool, ∀ s, μ (Sum.inl (u, s)) = Sum.inr (u, fL u c s) := by
      intro u
      let g : Fin 4 → Fin 3 × Bool := fun s => (cfiMatch_inl_left hμm u s).choose
      have hg_eq : ∀ s, μ (Sum.inl (u, s)) = Sum.inr (u, g s) := fun s =>
        (cfiMatch_inl_left hμm u s).choose_spec.1
      have hg_mem : g ∈ validUniformLocal (jL1 u) (jL2 u) (bL1 u) (bL2 u) := by
        rw [mem_validUniformLocal]
        refine ⟨?_, ?_, fun s => (cfiMatch_inl_left hμm u s).choose_spec.2⟩
        · intro s₁ s₂ h
          have h1 : μ (Sum.inl (u, s₁)) = μ (Sum.inl (u, s₂)) := by rw [hg_eq, hg_eq, h]
          exact (Prod.mk.inj (Sum.inl.inj (μ.injective h1))).2
        · intro s
          have hnot_i : isInterEdgeLeft μ u (g s).1 (g s).2 ≠ true := by
            rw [isInterEdgeLeft_def]
            have hpre : μ⁻¹ (Sum.inr (u, g s)) = Sum.inl (u, s) := by rw [← hg_eq s]; simp
            simp [hpre]
          exact not_or.mp (mt (hinter_μ u (g s).1 (g s).2).mpr hnot_i)
      rcases ((locL u).choose_spec.choose_spec.2.1 g).mp hg_mem with h0 | h1
      · exact ⟨false, fun s => by simp [fL, hg_eq s, h0]⟩
      · exact ⟨true, fun s => by simp [fL, hg_eq s, h1]⟩
    have hR_ex : ∀ v, ∃ c : Bool, ∀ s, μ⁻¹ (Sum.inl (v, s)) = Sum.inr (v, fR v c s) := by
      intro v
      let g : Fin 4 → Fin 3 × Bool := fun s => (cfiMatch_inl_right hμm v s).choose
      have hg_eq : ∀ s, μ⁻¹ (Sum.inl (v, s)) = Sum.inr (v, g s) := fun s =>
        (cfiMatch_inl_right hμm v s).choose_spec.1
      have hg_mem : g ∈ validUniformLocal (jR1 v) (jR2 v) (bR1 v) (bR2 v) := by
        rw [mem_validUniformLocal]
        refine ⟨?_, ?_, fun s => (cfiMatch_inl_right hμm v s).choose_spec.2⟩
        · intro s₁ s₂ h
          have h1 : μ⁻¹ (Sum.inl (v, s₁)) = μ⁻¹ (Sum.inl (v, s₂)) := by rw [hg_eq, hg_eq, h]
          exact (Prod.mk.inj (Sum.inl.inj (μ⁻¹.injective h1))).2
        · intro s
          set jv := (g s).1; set b := (g s).2
          set u := Γ.rightNbr v jv
          set ju := Γ.leftSlot u v (Γ.adj_rightNbr v jv)
          have hnot_act : ¬((jv, b) = (jR1 v, bR1 v) ∨ (jv, b) = (jR2 v, bR2 v)) := by
            intro hact
            have hFu : F u v = true ∧ f u v = b := by
              rcases hact with h | h
              · have hj := (Prod.mk.inj h).1; have hb := (Prod.mk.inj h).2
                exact ⟨by dsimp [u]; rw [hj]; exact (hjR_iff v (jR1 v)).mpr (Or.inl rfl),
                  by dsimp [u]; rw [hj, hb]⟩
              · have hj := (Prod.mk.inj h).1; have hb := (Prod.mk.inj h).2
                exact ⟨by dsimp [u]; rw [hj]; exact (hjR_iff v (jR2 v)).mpr (Or.inr rfl),
                  by dsimp [u]; rw [hj, hb]⟩
            have hL : (ju, b) = (jL1 u, bL1 u) ∨ (ju, b) = (jL2 u, bL2 u) := by
              have hvn : Γ.leftNbr u ju = v := Γ.leftNbr_leftSlot _
              have hF' : F u (Γ.leftNbr u ju) = true := by rw [hvn]; exact hFu.1
              rcases (hjL_iff u ju).mp hF' with hju | hju
              · left; refine Prod.ext hju ?_; simp only [bL1, ← hju, hvn]; exact hFu.2.symm
              · right; refine Prod.ext hju ?_; simp only [bL2, ← hju, hvn]; exact hFu.2.symm
            have hi := (hinter_μ u ju b).mpr hL
            have hpre := cfiMatch_inter_right hμm hi
            have hju_nbr : Γ.leftNbr u ju = v := Γ.leftNbr_leftSlot _
            have hsame :
                (Sum.inr (Γ.leftNbr u ju, Γ.rightSlot u (Γ.leftNbr u ju) (Γ.adj_leftNbr u ju), b) :
                  CfiV m) =
                Sum.inr (v, g s) := by
              congr 1; refine Prod.ext hju_nbr (Prod.ext ?_ rfl)
              apply (Γ.rightNbr v).injective
              calc Γ.rightNbr v (Γ.rightSlot u (Γ.leftNbr u ju) (Γ.adj_leftNbr u ju))
                  = Γ.rightNbr (Γ.leftNbr u ju)
                      (Γ.rightSlot u (Γ.leftNbr u ju) (Γ.adj_leftNbr u ju)) :=
                    congrArg (fun w => Γ.rightNbr w _) hju_nbr.symm
                _ = u := Γ.rightNbr_rightSlot _
            rw [hsame] at hpre
            exact Sum.inr_ne_inl (μ⁻¹.injective (hpre.trans (hg_eq s).symm))
          exact not_or.mp hnot_act
      rcases ((locR v).choose_spec.choose_spec.2.1 g).mp hg_mem with h0 | h1
      · exact ⟨false, fun s => by simp [fR, hg_eq s, h0]⟩
      · exact ⟨true, fun s => by simp [fR, hg_eq s, h1]⟩
    let cL : Fin m → Bool := fun u => (hL_ex u).choose
    let cR : Fin m → Bool := fun v => (hR_ex v).choose
    refine ⟨(cL, cR), ?_⟩
    ext x
    rcases x with ⟨u, s⟩ | ⟨v, jv, b⟩
    · exact ((hL_ex u).choose_spec s).symm
    · dsimp only [build, Equiv.coe_fn_mk]
      split_ifs with h
      · set u := Γ.rightNbr v jv
        set ju := Γ.leftSlot u v (Γ.adj_rightNbr v jv)
        have hFu : F u v = true ∧ f u v = b := by
          rcases h with h | h
          · have hj := (Prod.mk.inj h).1; have hb := (Prod.mk.inj h).2
            exact ⟨by dsimp [u]; rw [hj]; exact (hjR_iff v (jR1 v)).mpr (Or.inl rfl),
              by dsimp [u]; rw [hj, hb]⟩
          · have hj := (Prod.mk.inj h).1; have hb := (Prod.mk.inj h).2
            exact ⟨by dsimp [u]; rw [hj]; exact (hjR_iff v (jR2 v)).mpr (Or.inr rfl),
              by dsimp [u]; rw [hj, hb]⟩
        have hL : (ju, b) = (jL1 u, bL1 u) ∨ (ju, b) = (jL2 u, bL2 u) := by
          have hvn : Γ.leftNbr u ju = v := Γ.leftNbr_leftSlot _
          have hF' : F u (Γ.leftNbr u ju) = true := by rw [hvn]; exact hFu.1
          rcases (hjL_iff u ju).mp hF' with hju | hju
          · left; refine Prod.ext hju ?_; simp only [bL1, ← hju, hvn]; exact hFu.2.symm
          · right; refine Prod.ext hju ?_; simp only [bL2, ← hju, hvn]; exact hFu.2.symm
        have hi := (hinter_μ u ju b).mpr hL
        have hpre := cfiMatch_inter_right hμm hi
        have hju_nbr : Γ.leftNbr u ju = v := Γ.leftNbr_leftSlot _
        have hsame :
            (Sum.inr (Γ.leftNbr u ju, Γ.rightSlot u (Γ.leftNbr u ju) (Γ.adj_leftNbr u ju), b) :
              CfiV m) =
            Sum.inr (v, jv, b) := by
          congr 1; refine Prod.ext hju_nbr (Prod.ext ?_ rfl)
          apply (Γ.rightNbr v).injective
          calc Γ.rightNbr v (Γ.rightSlot u (Γ.leftNbr u ju) (Γ.adj_leftNbr u ju))
              = Γ.rightNbr (Γ.leftNbr u ju)
                  (Γ.rightSlot u (Γ.leftNbr u ju) (Γ.adj_leftNbr u ju)) :=
                congrArg (fun w => Γ.rightNbr w _) hju_nbr.symm
            _ = u := Γ.rightNbr_rightSlot _
        rw [hsame] at hpre
        have := congrArg μ hpre
        simpa using this
      · have hex :=
          (him_uni _ _ _ _ _ (ne_of_lt (hjR_lt v)) (hfR_mem v (cR v)) (jv, b)).mp (not_or.mp h)
        have h1 := (hR_ex v).choose_spec hex.choose
        rw [hex.choose_spec] at h1
        have := congrArg μ h1
        simpa using this
  -- Part 1: Cardinality = `|(Fin m → Bool) × (Fin m → Bool)| = 2^(2m)`.
  have hcard : (uniMatchFiber Γ F f).card = 2 ^ (2 * m) := by
    have heq : (uniMatchFiber Γ F f).card =
        (Finset.univ : Finset ((Fin m → Bool) × (Fin m → Bool))).card := by
      symm
      refine Finset.card_bij (fun p _ => build p) (fun p _ => hbuild_mem p)
        (fun _ _ _ _ h => hbuild_inj h)
        (fun μ hμ => by obtain ⟨p, hp⟩ := hbuild_surj μ hμ; exact ⟨p, Finset.mem_univ _, hp⟩)
    rw [heq, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, ← pow_add, two_mul]
  -- Part 2: All `build (cL, cR)` have the same sign as `build (fun _ => false, fun _ => false)`.
  have hsign_eq : ∀ p : (Fin m → Bool) × (Fin m → Bool),
      Perm.sign (build p) = Perm.sign (build (fun _ => false, fun _ => false)) := by
    rintro ⟨cL, cR⟩
    let σL : Fin m → Perm (Fin 4) := fun u =>
      if cL u then (locL u).choose_spec.choose_spec.2.2.choose else 1
    let σR : Fin m → Perm (Fin 4) := fun v =>
      if cR v then (locR v).choose_spec.choose_spec.2.2.choose else 1
    have hσL_sign : ∀ u, Perm.sign (σL u) = 1 := fun u => by
      dsimp only [σL]; split_ifs
      · exact (locL u).choose_spec.choose_spec.2.2.choose_spec.1
      · exact map_one _
    have hσR_sign : ∀ v, Perm.sign (σR v) = 1 := fun v => by
      dsimp only [σR]; split_ifs
      · exact (locR v).choose_spec.choose_spec.2.2.choose_spec.1
      · exact map_one _
    have hσL_eq : ∀ u s, fL u (cL u) s = fL u false (σL u s) := fun u s => by
      cases hc : cL u
      · simp [σL, hc]
      · simp only [fL, σL, hc, ↓reduceIte]
        exact (locL u).choose_spec.choose_spec.2.2.choose_spec.2 s
    have hσR_eq : ∀ v s, fR v (cR v) s = fR v false (σR v s) := fun v s => by
      cases hc : cR v
      · simp [σR, hc]
      · simp only [fR, σR, hc, ↓reduceIte]
        exact (locR v).choose_spec.choose_spec.2.2.choose_spec.2 s
    let mkDiag (φ : Fin m → Perm (Fin 4)) : Perm (CfiV m) :=
      { toFun := fun x => match x with
          | Sum.inl (u, s) => Sum.inl (u, φ u s) | Sum.inr o => Sum.inr o
        invFun := fun x => match x with
          | Sum.inl (u, s) => Sum.inl (u, (φ u)⁻¹ s) | Sum.inr o => Sum.inr o
        left_inv := by rintro (⟨u, s⟩ | o) <;> simp
        right_inv := by rintro (⟨u, s⟩ | o) <;> simp }
    let πL : Perm (CfiV m) := mkDiag σL
    let πR : Perm (CfiV m) := mkDiag (fun v => (σR v)⁻¹)
    have hdiag_sign : ∀ (φ : Fin m → Perm (Fin 4)), (∀ u, Perm.sign (φ u) = 1) →
        Perm.sign (mkDiag φ) = 1 := by
      intro φ hφ
      have hcomm : ∀ (S : Finset (Fin m)),
          (S : Set (Fin m)).Pairwise (Function.onFun Commute fun u => liftInnerX u (φ u)) :=
        fun _ u₁ _ u₂ _ h12 => by
          ext x; rcases x with ⟨u, s⟩ | o
          · by_cases h1 : u = u₁ <;> by_cases h2 : u = u₂ <;>
              simp [liftInnerX_inl, h1, h2, h12, Ne.symm h12]
          · rfl
      have hprod : ∀ S : Finset (Fin m),
          Perm.sign (S.noncommProd (fun u => liftInnerX u (φ u)) (hcomm S)) = 1 := by
        intro S
        induction S using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, map_mul, sign_liftInnerX, hφ a,
            one_mul]
          exact ih
      have hsub : ∀ (S : Finset (Fin m)) (x : CfiV m),
          (S.noncommProd (fun u => liftInnerX u (φ u)) (hcomm S)) x =
            match x with
            | Sum.inl (u, s) => Sum.inl (u, if u ∈ S then φ u s else s)
            | Sum.inr o => Sum.inr o := by
        intro S
        induction S using Finset.induction with
        | empty => intro x; rw [Finset.noncommProd_empty]; rcases x with ⟨u, s⟩ | o <;> simp
        | insert a s ha ih =>
          intro x
          rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Perm.mul_apply, ih]
          rcases x with ⟨u, t⟩ | o
          · by_cases hua : u = a
            · subst hua; simp [liftInnerX_inl, ha]
            · simp [liftInnerX_inl, hua]
          · rfl
      have hEq : mkDiag φ =
          Finset.univ.noncommProd (fun u => liftInnerX u (φ u)) (hcomm Finset.univ) := by
        ext x; rw [hsub Finset.univ x]; rcases x with ⟨u, s⟩ | o <;> simp [mkDiag]
      exact hEq ▸ hprod Finset.univ
    have hπL_sign : Perm.sign πL = 1 := hdiag_sign σL hσL_sign
    have hπR_sign : Perm.sign πR = 1 :=
      hdiag_sign (fun v => (σR v)⁻¹) fun v => by rw [map_inv, hσR_sign v, inv_one]
    have hcomp : build (cL, cR) = πR * build (fun _ => false, fun _ => false) * πL := by
      ext x
      rcases x with ⟨u, s⟩ | ⟨v, jv, b⟩
      · simp [build, πL, πR, mkDiag, hσL_eq u s]
      · simp only [Perm.mul_apply]
        change build (cL, cR) (Sum.inr (v, jv, b)) =
          πR (build (fun _ => false, fun _ => false) (Sum.inr (v, jv, b)))
        dsimp only [build, Equiv.coe_fn_mk]
        split_ifs with h
        · rfl
        · have hex1 :=
            (him_uni _ _ _ _ _ (ne_of_lt (hjR_lt v)) (hfR_mem v (cR v)) (jv, b)).mp (not_or.mp h)
          have hex0 :=
            (him_uni _ _ _ _ _ (ne_of_lt (hjR_lt v)) (hfR_mem v false) (jv, b)).mp (not_or.mp h)
          dsimp only [πR, mkDiag, Equiv.coe_fn_mk]
          congr 2
          apply (σR v).injective
          simp only [Perm.inv_def, Equiv.apply_symm_apply]
          have hgi := (Finset.mem_filter.mp (hfR_mem v false)).2.1
          apply hgi
          rw [← hσR_eq v hex1.choose, hex1.choose_spec, hex0.choose_spec]
    rw [hcomp, map_mul, map_mul, hπR_sign, hπL_sign, one_mul, mul_one]
  refine ⟨hcard, fun μ₁ h₁ μ₂ h₂ => ?_⟩
  obtain ⟨p₁, rfl⟩ := hbuild_surj μ₁ h₁
  obtain ⟨p₂, rfl⟩ := hbuild_surj μ₂ h₂
  rw [hsign_eq p₁, hsign_eq p₂]

/-- Lift the gadget-flipping automorphism `(gadgetFlipInner j₁ j₂, gadgetFlipOuter j₁ j₂)` at
left vertex `u₀` and right vertex `v₀` to a pair of even permutations `(πX, πY)` on `CfiV m`. -/
def edgeFlipPermX {m : ℕ} (u₀ v₀ : Fin m) (ju₁ ju₂ jv₁ jv₂ : Fin 3) : Perm (CfiV m) where
  toFun
    | Sum.inl (u, s) => Sum.inl (u, if u = u₀ then gadgetFlipInner ju₁ ju₂ s else s)
    | Sum.inr (v, o) => Sum.inr (v, if v = v₀ then gadgetFlipOuter jv₁ jv₂ o else o)
  invFun
    | Sum.inl (u, s) => Sum.inl (u, if u = u₀ then (gadgetFlipInner ju₁ ju₂)⁻¹ s else s)
    | Sum.inr (v, o) => Sum.inr (v, if v = v₀ then (gadgetFlipOuter jv₁ jv₂)⁻¹ o else o)
  left_inv := by
    rintro (⟨u, s⟩ | ⟨v, o⟩)
    · by_cases h : u = u₀ <;> simp [h]
    · by_cases h : v = v₀ <;> simp [h]
  right_inv := by
    rintro (⟨u, s⟩ | ⟨v, o⟩)
    · by_cases h : u = u₀ <;> simp [h]
    · by_cases h : v = v₀ <;> simp [h]

theorem sign_edgeFlipPermX {m : ℕ} (u₀ v₀ : Fin m) {ju₁ ju₂ jv₁ jv₂ : Fin 3}
    (hv : jv₁ ≠ jv₂) :
    Perm.sign (edgeFlipPermX u₀ v₀ ju₁ ju₂ jv₁ jv₂) = 1 := by
  let liftOuter : Perm (CfiV m) :=
    { toFun := fun x => match x with
        | Sum.inl p => Sum.inl p
        | Sum.inr (v, o) => Sum.inr (v, if v = v₀ then gadgetFlipOuter jv₁ jv₂ o else o)
      invFun := fun x => match x with
        | Sum.inl p => Sum.inl p
        | Sum.inr (v, o) => Sum.inr (v, if v = v₀ then (gadgetFlipOuter jv₁ jv₂)⁻¹ o else o)
      left_inv := by
        rintro (p | ⟨v, o⟩)
        · rfl
        · dsimp only; by_cases h : v = v₀ <;> simp [h]
      right_inv := by
        rintro (p | ⟨v, o⟩)
        · rfl
        · dsimp only; by_cases h : v = v₀ <;> simp [h] }
  have hprod : edgeFlipPermX u₀ v₀ ju₁ ju₂ jv₁ jv₂ =
      liftInnerX u₀ (gadgetFlipInner ju₁ ju₂) * liftOuter := by
    ext x
    rcases x with ⟨u, s⟩ | ⟨v, o⟩ <;>
      simp [edgeFlipPermX, liftInnerX_inl, liftInnerX_inr, liftOuter]
  have hsignO : Perm.sign liftOuter = 1 := by
    let emb : Fin 3 × Bool ↪ CfiV m :=
      ⟨fun o => Sum.inr (v₀, o), fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2⟩
    have hEq : liftOuter =
        (gadgetFlipOuter jv₁ jv₂).extendDomain (Equiv.ofInjective emb emb.injective) := by
      ext x
      rcases x with p | ⟨v, o⟩
      · have hnot : Sum.inl p ∉ Set.range emb := by rintro ⟨_, h⟩; exact Sum.inr_ne_inl h
        rw [Perm.extendDomain_apply_not_subtype _ _ hnot]; rfl
      · by_cases h : v = v₀
        · subst h
          change Sum.inr (v, if v = v then gadgetFlipOuter jv₁ jv₂ o else o) =
            ((gadgetFlipOuter jv₁ jv₂).extendDomain (Equiv.ofInjective emb emb.injective))
              ((Equiv.ofInjective emb emb.injective) o)
          rw [Perm.extendDomain_apply_image]
          simp only [↓reduceIte]; rfl
        · have hnot : Sum.inr (v, o) ∉ Set.range emb := by
            rintro ⟨_, ht⟩; exact h (Prod.mk.inj (Sum.inr.inj ht)).1.symm
          rw [Perm.extendDomain_apply_not_subtype _ _ hnot]
          simp [liftOuter, h]
    rw [hEq, Perm.sign_extendDomain, sign_gadgetFlipOuter hv]
  rw [hprod, map_mul, sign_liftInnerX, sign_gadgetFlipInner, hsignO, mul_one]

private theorem gadgetFlipInner_invol (a b : Fin 3) (s : Fin 4) :
    gadgetFlipInner a b (gadgetFlipInner a b s) = s := by revert a b s; decide

private theorem gadgetFlipInner_symm (a b : Fin 3) (s : Fin 4) :
    (gadgetFlipInner a b).symm s = gadgetFlipInner a b s := by revert a b s; decide

private theorem gadgetFlipOuter_invol (a b : Fin 3) (o : Fin 3 × Bool) :
    gadgetFlipOuter a b (gadgetFlipOuter a b o) = o := by revert a b o; decide

private theorem gadgetFlipOuter_symm (a b : Fin 3) (o : Fin 3 × Bool) :
    (gadgetFlipOuter a b).symm o = gadgetFlipOuter a b o := by revert a b o; decide

/-- **Lemma 22**: For any 2-factor `F` of `Γ`, the sign of matchings in `μ(F, f)` does not
depend on the choice of `f ∈ bitFuncs F`. -/
theorem sign_eq_of_same_twoFactor {m : ℕ} (Γ : CubicBipartiteGraph m)
    {F : Fin m → Fin m → Bool} (hF : F ∈ Γ.twoFactors)
    {f₁ f₂ : Fin m → Fin m → Bool} (hf₁ : f₁ ∈ bitFuncs F) (hf₂ : f₂ ∈ bitFuncs F)
    {μ₁ μ₂ : Perm (CfiV m)} (h₁ : μ₁ ∈ uniMatchFiber Γ F f₁)
    (h₂ : μ₂ ∈ uniMatchFiber Γ F f₂) :
    Perm.sign μ₁ = Perm.sign μ₂ := by
  classical
  have hFspec : Γ.IsTwoFactor F := (Finset.mem_filter.mp hF).2
  have hstep : ∀ (f : Fin m → Fin m → Bool), f ∈ bitFuncs F →
      ∀ (u₀ v₀ : Fin m), F u₀ v₀ = true →
      let f' : Fin m → Fin m → Bool := fun u v => if u = u₀ ∧ v = v₀ then !f u v else f u v
      ∀ μ ∈ uniMatchFiber Γ F f, ∃ μ' ∈ uniMatchFiber Γ F f', Perm.sign μ' = Perm.sign μ := by
    intro f hf u₀ v₀ hFuv f' μ hμ
    obtain ⟨hμu, htwo, hbit⟩ := Finset.mem_filter.mp hμ
    have hμm : μ ∈ cfiMatchings Γ := (Finset.mem_filter.mp hμu).1
    have ha : Γ.adj u₀ v₀ = true := hFspec.1 u₀ v₀ hFuv
    let ju := Γ.leftSlot u₀ v₀ ha
    let jv := Γ.rightSlot u₀ v₀ ha
    obtain ⟨jL1, jL2, hjLlt, hjL⟩ := twoFactor_left_slots hFspec u₀
    obtain ⟨jR1, jR2, hjRlt, hjR⟩ := twoFactor_right_slots hFspec v₀
    let ju_off : Fin 3 := ⟨3 - jL1.val - jL2.val, by omega⟩
    let jv_off : Fin 3 := ⟨3 - jR1.val - jR2.val, by omega⟩
    have hju_off_notF : F u₀ (Γ.leftNbr u₀ ju_off) = false := by
      cases h : F u₀ (Γ.leftNbr u₀ ju_off)
      · rfl
      · exfalso
        have hmem := (hjL ju_off).mp h
        have hv : ju_off.val = jL1.val ∨ ju_off.val = jL2.val :=
          hmem.imp (congrArg Fin.val) (congrArg Fin.val)
        dsimp only [ju_off] at hv
        omega
    have hjv_off_notF : F (Γ.rightNbr v₀ jv_off) v₀ = false := by
      cases h : F (Γ.rightNbr v₀ jv_off) v₀
      · rfl
      · exfalso
        have hmem := (hjR jv_off).mp h
        have hv : jv_off.val = jR1.val ∨ jv_off.val = jR2.val :=
          hmem.imp (congrArg Fin.val) (congrArg Fin.val)
        dsimp only [jv_off] at hv
        omega
    have hju_ne : ju ≠ ju_off := by
      intro heq
      have h1 : F u₀ (Γ.leftNbr u₀ ju) = true := by rwa [Γ.leftNbr_leftSlot ha]
      rw [heq, hju_off_notF] at h1; exact Bool.false_ne_true h1
    have hjv_ne : jv ≠ jv_off := by
      intro heq
      have h1 : F (Γ.rightNbr v₀ jv) v₀ = true := by rwa [Γ.rightNbr_rightSlot ha]
      rw [heq, hjv_off_notF] at h1; exact Bool.false_ne_true h1
    let πX : Perm (CfiV m) := edgeFlipPermX u₀ v₀ ju ju_off jv jv_off
    let πY : Perm (CfiV m) := edgeFlipPermX v₀ u₀ jv jv_off ju ju_off
    have hπX_inv : πX⁻¹ = πX := by
      ext x; rcases x with ⟨u, s⟩ | ⟨v, o⟩
      · by_cases h : u = u₀
        · subst h; simp only [πX, edgeFlipPermX, Perm.inv_def, Equiv.symm_mk, Equiv.coe_fn_mk,
            ↓reduceIte, gadgetFlipInner_symm]
        · simp [πX, edgeFlipPermX, h]
      · by_cases h : v = v₀
        · subst h; simp only [πX, edgeFlipPermX, Perm.inv_def, Equiv.symm_mk, Equiv.coe_fn_mk,
            ↓reduceIte, gadgetFlipOuter_symm]
        · simp [πX, edgeFlipPermX, h]
    let μ' : Perm (CfiV m) := πY * μ * πX⁻¹
    have hsign_μ' : Perm.sign μ' = Perm.sign μ := by
      simp only [μ', πX, πY, map_mul, map_inv, sign_edgeFlipPermX u₀ v₀ hjv_ne,
        sign_edgeFlipPermX v₀ u₀ hju_ne, one_mul, inv_one, mul_one]
    have hno_uoff : ∀ b, isInterEdgeLeft μ u₀ ju_off b = false := by
      intro b
      have h := congrFun (congrFun htwo u₀) (Γ.leftNbr u₀ ju_off)
      rw [hju_off_notF] at h; unfold twoFactorOf at h
      simp only [Γ.adj_leftNbr u₀ ju_off, ↓reduceDIte] at h
      have hslot : Γ.leftSlot u₀ (Γ.leftNbr u₀ ju_off) (Γ.adj_leftNbr u₀ ju_off) = ju_off :=
        (Γ.leftNbr u₀).injective (Γ.leftNbr_leftSlot _)
      rw [hslot] at h; cases b <;> simp_all
    have hno_voff : ∀ b, ∃ s, μ (Sum.inr (v₀, jv_off, b)) = Sum.inl (v₀, s) := by
      intro b
      have h1 := (Finset.mem_filter.mp hμm).2 (Sum.inr (v₀, jv_off, b))
      cases hμo : μ (Sum.inr (v₀, jv_off, b)) with
      | inl p =>
        rcases p with ⟨v', s⟩; rw [hμo] at h1
        simp only [cfiAdj_inr_inl, Bool.and_eq_true, beq_iff_eq] at h1
        exact ⟨s, by rw [h1.1]⟩
      | inr p =>
        rcases p with ⟨u', ju', bu'⟩; rw [hμo] at h1
        simp only [cfiAdj_inr_inr, Bool.and_eq_true, beq_iff_eq] at h1
        obtain ⟨⟨hr, hl⟩, hb⟩ := h1; subst hr hb
        have hpre : μ⁻¹ (Sum.inr (Γ.rightNbr v₀ jv_off, ju', b)) = Sum.inr (v₀, jv_off, b) := by
          rw [← hμo]; simp
        have hi : isInterEdgeLeft μ (Γ.rightNbr v₀ jv_off) ju' b = true := by
          rw [isInterEdgeLeft_def, hpre]
        have hF' := congrFun (congrFun htwo (Γ.rightNbr v₀ jv_off)) v₀
        rw [hjv_off_notF] at hF'; unfold twoFactorOf at hF'
        simp only [Γ.adj_rightNbr v₀ jv_off, ↓reduceDIte] at hF'
        have hslot : Γ.leftSlot (Γ.rightNbr v₀ jv_off) v₀ (Γ.adj_rightNbr v₀ jv_off) = ju' :=
          (Γ.leftNbr _).injective ((Γ.leftNbr_leftSlot _).trans hl.symm)
        rw [hslot] at hF'; cases b <;> simp_all
    have hμ'_match : μ' ∈ cfiMatchings Γ := by
      rw [mem_cfiMatchings]
      intro x
      simp only [μ', hπX_inv, Perm.mul_apply]
      have hadj_x := (Finset.mem_filter.mp hμm).2 (πX x)
      rcases x with ⟨u, s⟩ | ⟨v, j, b⟩
      · by_cases hu : u = u₀
        · subst hu
          have hπx : πX (Sum.inl (u, s)) = Sum.inl (u, gadgetFlipInner ju ju_off s) := by
            simp [πX, edgeFlipPermX]
          rw [hπx] at hadj_x ⊢
          obtain ⟨o, ho, hgad⟩ := cfiMatch_inl_left hμm u (gadgetFlipInner ju ju_off s)
          rw [ho]
          simp only [πY, edgeFlipPermX, Equiv.coe_fn_mk, ↓reduceIte, cfiAdj_inl_inr,
            beq_self_eq_true, Bool.true_and]
          have := gadgetAdj_flip hju_ne (gadgetFlipInner ju ju_off s) o
          rw [gadgetFlipInner_invol] at this; simpa [← this] using hgad
        · have hπx : πX (Sum.inl (u, s)) = Sum.inl (u, s) := by simp [πX, edgeFlipPermX, hu]
          rw [hπx] at hadj_x ⊢
          obtain ⟨o, ho, hgad⟩ := cfiMatch_inl_left hμm u s
          rw [ho]; simp [πY, edgeFlipPermX, hu, cfiAdj_inl_inr, hgad]
      · by_cases hv : v = v₀
        · subst hv
          have hπx : πX (Sum.inr (v, j, b)) = Sum.inr (v, gadgetFlipOuter jv jv_off (j, b)) := by
            simp [πX, edgeFlipPermX]
          rw [hπx] at hadj_x ⊢
          cases hμo : μ (Sum.inr (v, gadgetFlipOuter jv jv_off (j, b))) with
          | inl p =>
            rcases p with ⟨v', s⟩; rw [hμo] at hadj_x
            simp only [cfiAdj_inr_inl, Bool.and_eq_true, beq_iff_eq] at hadj_x
            obtain ⟨rfl, hgad⟩ := hadj_x
            simp only [πY, edgeFlipPermX, Equiv.coe_fn_mk, ↓reduceIte, cfiAdj_inr_inl,
              beq_self_eq_true, Bool.true_and]
            have := gadgetAdj_flip hjv_ne s (gadgetFlipOuter jv jv_off (j, b))
            rw [gadgetFlipOuter_invol] at this
            rw [this]; simpa using hgad
          | inr p =>
            rcases p with ⟨u', ju', bu'⟩; rw [hμo] at hadj_x
            simp only [gadgetFlipOuter_apply, cfiAdj_inr_inr, Bool.and_eq_true,
              beq_iff_eq] at hadj_x
            obtain ⟨⟨hr, hl⟩, hb⟩ := hadj_x
            by_cases hj : j = jv
            · subst hj
              have hu' : u' = u₀ := hr.symm.trans (Γ.rightNbr_rightSlot ha)
              have hju' : ju' = ju := (Γ.leftNbr u₀).injective
                (by have hl' := hl; rw [hu'] at hl'; exact hl'.trans (Γ.leftNbr_leftSlot ha).symm)
              rw [hu', hju']
              simp only [πY, edgeFlipPermX, Equiv.coe_fn_mk, ↓reduceIte, gadgetFlipOuter_apply,
                true_or, cfiAdj_inr_inr, Bool.and_eq_true, beq_iff_eq]
              refine ⟨⟨by rw [← hu']; exact hr, by rw [← hu', ← hju']; exact hl⟩, ?_⟩
              rw [← hb]; simp
            · by_cases hj2 : j = jv_off
              · subst hj2
                obtain ⟨s, hs⟩ := hno_voff (!b)
                simp only [gadgetFlipOuter_apply, or_true, ↓reduceIte] at hμo
                rw [hμo] at hs; exact absurd hs Sum.inr_ne_inl
              · have hu'ne : u' ≠ u₀ := fun heq => hj ((Γ.rightNbr v).injective
                  (hr.trans (heq.trans (Γ.rightNbr_rightSlot ha).symm)))
                simp only [πY, edgeFlipPermX, Equiv.coe_fn_mk, hu'ne, ↓reduceIte,
                  cfiAdj_inr_inr, Bool.and_eq_true, beq_iff_eq]
                simp only [hj, hj2, or_self, ↓reduceIte] at hb
                exact ⟨⟨hr, hl⟩, hb⟩
        · have hπx : πX (Sum.inr (v, j, b)) = Sum.inr (v, j, b) := by simp [πX, edgeFlipPermX, hv]
          rw [hπx] at hadj_x ⊢
          cases hμo : μ (Sum.inr (v, j, b)) with
          | inl p =>
            rcases p with ⟨v', s⟩; rw [hμo] at hadj_x
            simp only [cfiAdj_inr_inl, Bool.and_eq_true, beq_iff_eq] at hadj_x
            obtain ⟨rfl, hgad⟩ := hadj_x
            simp [πY, edgeFlipPermX, hv, cfiAdj_inr_inl, hgad]
          | inr p =>
            rcases p with ⟨u', ju', bu'⟩; rw [hμo] at hadj_x
            simp only [cfiAdj_inr_inr, Bool.and_eq_true, beq_iff_eq] at hadj_x
            obtain ⟨⟨hr, hl⟩, hb⟩ := hadj_x
            by_cases hu' : u' = u₀
            · rw [hu'] at hl hμo ⊢
              have hju'ne : ju' ≠ ju := fun heq => hv (hl.symm.trans (heq ▸ Γ.leftNbr_leftSlot ha))
              have hju'ne2 : ju' ≠ ju_off := by
                intro heq; subst heq
                have hpre : μ⁻¹ (Sum.inr (u₀, ju_off, bu')) = Sum.inr (v, j, b) := by
                  rw [← hμo]; simp
                have hi : isInterEdgeLeft μ u₀ ju_off bu' = true := by
                  rw [isInterEdgeLeft_def, hpre]
                rw [hno_uoff bu'] at hi; exact Bool.false_ne_true hi
              simp only [πY, edgeFlipPermX, Equiv.coe_fn_mk, ↓reduceIte, gadgetFlipOuter_apply,
                hju'ne, hju'ne2, or_self, cfiAdj_inr_inr, Bool.and_eq_true, beq_iff_eq]
              exact ⟨⟨hr.trans hu', hl⟩, hb⟩
            · simp only [πY, edgeFlipPermX, Equiv.coe_fn_mk, hu', ↓reduceIte, cfiAdj_inr_inr,
                Bool.and_eq_true, beq_iff_eq]
              exact ⟨⟨hr, hl⟩, hb⟩
    have hinter_μ' : ∀ u j b, isInterEdgeLeft μ' u j b =
        if u = u₀ ∧ j = ju then isInterEdgeLeft μ u j (!b) else isInterEdgeLeft μ u j b := by
      intro u j b; simp only [isInterEdgeLeft_def]
      have hpre : μ'⁻¹ (Sum.inr (u, j, b)) = πX (μ⁻¹ (πY⁻¹ (Sum.inr (u, j, b)))) := by
        simp [μ', mul_inv_rev]
      rw [hpre]
      by_cases hu : u = u₀
      · subst hu
        have hπY_inv : πY⁻¹ (Sum.inr (u, j, b)) =
            Sum.inr (u, gadgetFlipOuter ju ju_off (j, b)) := by
          simp only [πY, edgeFlipPermX, Perm.inv_def, Equiv.symm_mk, Equiv.coe_fn_mk, ↓reduceIte,
            gadgetFlipOuter_symm]
        rw [hπY_inv, gadgetFlipOuter_apply]
        by_cases hj : j = ju
        · subst hj; simp only [true_or, ↓reduceIte, and_self]
          cases μ⁻¹ (Sum.inr (u, ju, !b)) with
          | inl p => rcases p with ⟨_, _⟩; rfl
          | inr p => rcases p with ⟨_, _⟩; rfl
        · by_cases hj2 : j = ju_off
          · subst hj2
            simp only [hj, false_or, ↓reduceIte, and_false]
            have h1 := hno_uoff (!b); have h2 := hno_uoff b
            rw [isInterEdgeLeft_def] at h1 h2
            cases h : μ⁻¹ (Sum.inr (u, ju_off, !b)) with
            | inl p =>
              cases h' : μ⁻¹ (Sum.inr (u, ju_off, b)) with
              | inl p' => rcases p with ⟨_, _⟩; rfl
              | inr p' => rw [h'] at h2; exact absurd h2 Bool.false_ne_true.symm
            | inr p => rw [h] at h1; exact absurd h1 Bool.false_ne_true.symm
          · simp only [hj, hj2, or_self, ↓reduceIte, and_false]
            cases μ⁻¹ (Sum.inr (u, j, b)) with
            | inl p => rcases p with ⟨_, _⟩; rfl
            | inr p => rcases p with ⟨_, _⟩; rfl
      · have hπY_inv : πY⁻¹ (Sum.inr (u, j, b)) = Sum.inr (u, j, b) := by
          simp [πY, edgeFlipPermX, hu]
        rw [hπY_inv]; simp only [hu, false_and, ↓reduceIte]
        cases μ⁻¹ (Sum.inr (u, j, b)) with
        | inl p => rcases p with ⟨_, _⟩; rfl
        | inr p => rcases p with ⟨_, _⟩; rfl
    have huni' : isUniformMatching μ' = true := by
      simp only [isUniformMatching_def, decide_eq_true_eq]
      intro ⟨u, j⟩; rw [hinter_μ', hinter_μ']
      have horig := (decide_eq_true_eq.mp (Finset.mem_filter.mp hμu).2) (u, j)
      split_ifs
      · simpa [Bool.and_comm] using horig
      · exact horig
    have htwo' : twoFactorOf Γ μ' = F := by
      rw [← htwo]; funext u v; unfold twoFactorOf; split_ifs with ha'
      · dsimp only; rw [hinter_μ', hinter_μ']; split_ifs
        · simp [Bool.or_comm]
        · rfl
      · rfl
    have hbit' : bitOf Γ μ' = f' := by
      funext u v; dsimp only [f']
      have hfuv := congrFun (congrFun hbit u) v
      rw [← hfuv]; unfold bitOf
      by_cases ha' : Γ.adj u v = true
      · simp only [ha', ↓reduceDIte, hinter_μ']
        by_cases huv : u = u₀ ∧ v = v₀
        · rcases huv with ⟨rfl, rfl⟩
          have hslot : Γ.leftSlot u v ha' = ju := (Γ.leftNbr u).injective
            ((Γ.leftNbr_leftSlot ha').trans (Γ.leftNbr_leftSlot ha).symm)
          simp only [hslot, and_self, ↓reduceIte]
          have hFtrue := congrFun (congrFun htwo u) v
          rw [hFuv] at hFtrue; unfold twoFactorOf at hFtrue
          simp only [ha', ↓reduceDIte, hslot] at hFtrue
          have hnot_both := (decide_eq_true_eq.mp (Finset.mem_filter.mp hμu).2) (u, ju)
          cases h0 : isInterEdgeLeft μ u ju false <;> cases h1 : isInterEdgeLeft μ u ju true <;>
            simp_all
        · have hnot : ¬(u = u₀ ∧ Γ.leftSlot u v ha' = ju) := by
            rintro ⟨rfl, hslot⟩; apply huv
            exact ⟨rfl, (Γ.leftNbr_leftSlot ha').symm.trans (hslot ▸ Γ.leftNbr_leftSlot ha)⟩
          simp only [hnot, huv, ↓reduceIte]
      · have hfa : Γ.adj u v = false := Bool.eq_false_iff.mpr ha'
        have hnot : ¬(u = u₀ ∧ v = v₀) := by rintro ⟨rfl, rfl⟩; exact ha' ha
        simp only [hfa, Bool.false_eq_true, ↓reduceDIte, hnot, ↓reduceIte]
    exact ⟨μ', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hμ'_match, huni'⟩, htwo', hbit'⟩,
      hsign_μ'⟩
  -- Induct on the Hamming distance `d = |{(u, v) | f₁ u v ≠ f₂ u v}|`.
  suffices ∀ d (f₁ f₂ : Fin m → Fin m → Bool),
      f₁ ∈ bitFuncs F → f₂ ∈ bitFuncs F →
      (Finset.univ.filter fun p : Fin m × Fin m => f₁ p.1 p.2 ≠ f₂ p.1 p.2).card = d →
      ∀ μ₁ ∈ uniMatchFiber Γ F f₁, ∀ μ₂ ∈ uniMatchFiber Γ F f₂,
        Perm.sign μ₁ = Perm.sign μ₂ from
    this _ f₁ f₂ hf₁ hf₂ rfl μ₁ h₁ μ₂ h₂
  intro d
  induction d with
  | zero =>
    intro f₁ f₂ hf₁ _ hcard μ₁ h₁ μ₂ h₂
    have heq : f₁ = f₂ := by
      funext u v; by_contra hne
      have hmem : (u, v) ∈
          Finset.univ.filter (fun p : Fin m × Fin m => f₁ p.1 p.2 ≠ f₂ p.1 p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have hpos := Finset.card_pos.mpr ⟨(u, v), hmem⟩
      omega
    subst heq; exact (uniMatchFiber_card_and_sign Γ hF hf₁).2 μ₁ h₁ μ₂ h₂
  | succ d ih =>
    intro f₁ f₂ hf₁ hf₂ hcard μ₁ h₁ μ₂ h₂
    have hne : (Finset.univ.filter fun p : Fin m × Fin m => f₁ p.1 p.2 ≠ f₂ p.1 p.2).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨⟨u₀, v₀⟩, hp⟩ := hne
    have hdiff : f₁ u₀ v₀ ≠ f₂ u₀ v₀ := (Finset.mem_filter.mp hp).2
    have hFuv : F u₀ v₀ = true := by
      cases h : F u₀ v₀
      · exfalso
        have h1 := (Finset.mem_filter.mp hf₁).2 u₀ v₀ h
        have h2 := (Finset.mem_filter.mp hf₂).2 u₀ v₀ h
        exact hdiff (h1.trans h2.symm)
      · rfl
    let f' : Fin m → Fin m → Bool := fun u v => if u = u₀ ∧ v = v₀ then !f₁ u v else f₁ u v
    have hf' : f' ∈ bitFuncs F := by
      rw [bitFuncs, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun u v hF0 => ?_⟩
      dsimp only [f']; split_ifs with huv
      · rcases huv with ⟨rfl, rfl⟩; rw [hFuv] at hF0; exact absurd hF0 Bool.false_ne_true.symm
      · exact (Finset.mem_filter.mp hf₁).2 u v hF0
    have hcard' :
        (Finset.univ.filter fun p : Fin m × Fin m => f' p.1 p.2 ≠ f₂ p.1 p.2).card = d := by
      have hEq : (Finset.univ.filter fun p : Fin m × Fin m => f' p.1 p.2 ≠ f₂ p.1 p.2) =
          (Finset.univ.filter fun p : Fin m × Fin m => f₁ p.1 p.2 ≠ f₂ p.1 p.2).erase (u₀, v₀) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, f']
        by_cases huv : (u, v) = (u₀, v₀)
        · rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false, not_not]
          cases h1 : f₁ u v <;> cases h2 : f₂ u v <;> simp_all
        · have hnot : ¬(u = u₀ ∧ v = v₀) := fun ⟨hu, hv⟩ => huv (Prod.ext hu hv)
          simp [huv, hnot]
      rw [hEq, Finset.card_erase_of_mem hp, hcard]; omega
    obtain ⟨μ', hμ', hsign'⟩ := hstep f₁ hf₁ u₀ v₀ hFuv μ₁ h₁
    rw [← hsign']
    exact ih f' f₂ hf' hf₂ hcard' μ' hμ' μ₂ h₂

/-! ### Lemma 23: Formula for `det(M)` and Non-Zero Determinant -/

/-- Cardinality of `bitFuncs F` for a 2-factor `F` on `(m, m)` is `2 ^ (2 * m)`. -/
private theorem card_bitFuncs_twoFactor {m : ℕ} (Γ : CubicBipartiteGraph m)
    {F : Fin m → Fin m → Bool} (hF : F ∈ Γ.twoFactors) :
    (bitFuncs F).card = 2 ^ (2 * m) := by
  classical
  let E_F : Finset (Fin m × Fin m) := Finset.univ.filter fun p => F p.1 p.2 = true
  have hEF_card : E_F.card = 2 * m := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    have hrow : ∀ u : Fin m, (E_F.filter fun p => p.1 = u).card = 2 := fun u => by
      rw [← (Finset.mem_filter.mp hF).2.2.1 u]
      refine Finset.card_bij (fun p _ => p.2)
        (fun p hp => by
          obtain ⟨hpE, hpu⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu ▸ (Finset.mem_filter.mp hpE).2⟩)
        (fun p₁ hp₁ p₂ hp₂ heq =>
          Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq)
        (fun v hv => ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩, rfl⟩)
    simp [hrow, mul_comm]
  -- Bijection between `bitFuncs F` and `E_F → Bool`.
  have hbij : (bitFuncs F).card = Fintype.card (E_F → Bool) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun f _ p => f p.1.1 p.1.2)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro f₁ hf₁ f₂ hf₂ heq
      funext u v
      by_cases h : F u v = true
      · exact congrFun heq ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      · have hf0 : F u v = false := Bool.eq_false_iff.mpr h
        rw [(Finset.mem_filter.mp hf₁).2 u v hf0, (Finset.mem_filter.mp hf₂).2 u v hf0]
    · intro g _
      refine ⟨fun u v => if h : F u v = true then g ⟨(u, v), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h⟩⟩ else false, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v h0 => by simp [h0]⟩
      · funext ⟨⟨u, v⟩, hp⟩; simp [(Finset.mem_filter.mp hp).2]
  rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hEF_card]

/-- Canonical sign `sgn(F) ∈ {±1}` of a 2-factor `F` of `Γ`. -/
noncomputable def twoFactorSign {m : ℕ} (Γ : CubicBipartiteGraph m)
    (F : Fin m → Fin m → Bool) : ℤˣ := by
  classical
  exact if h : F ∈ Γ.twoFactors then
    have h0 : (fun _ _ => false) ∈ bitFuncs F :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ => rfl⟩
    have hne : (uniMatchFiber Γ F (fun _ _ => false)).Nonempty := by
      rw [← Finset.card_pos, (uniMatchFiber_card_and_sign Γ h h0).1]
      exact pow_pos (by norm_num) _
    Perm.sign hne.choose
  else 1

/-- **Lemma 23 (exact formula)**:
`det(cfiMatrix ℤ Γ) = 2 ^ (4 * m) * ∑ F ∈ Γ.twoFactors, sgn(F)`. -/
theorem det_cfiMatrix_eq_mul_sum_twoFactors {m : ℕ} (Γ : CubicBipartiteGraph m) :
    (cfiMatrix ℤ Γ).det =
      (2 : ℤ) ^ (4 * m) * ∑ F ∈ Γ.twoFactors, (twoFactorSign Γ F : ℤ) := by
  classical
  rw [det_cfiMatrix_eq_sum_uniform]
  simp only [Int.cast_id]
  -- Partition `cfiUniformMatchings Γ` by `twoFactorOf Γ` then by `bitOf Γ`.
  have hpart1 : ∑ μ ∈ cfiUniformMatchings Γ, (Perm.sign μ : ℤ) =
      ∑ F ∈ Γ.twoFactors, ∑ μ ∈ (cfiUniformMatchings Γ).filter (fun μ => twoFactorOf Γ μ = F),
        (Perm.sign μ : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := twoFactorOf Γ) (t := Γ.twoFactors)]
    intro μ hμ; exact (twoFactorOf_mem_twoFactors Γ hμ).1
  rw [hpart1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F hF => ?_
  have hpart2 : ∑ μ ∈ (cfiUniformMatchings Γ).filter (fun μ => twoFactorOf Γ μ = F),
        (Perm.sign μ : ℤ) =
      ∑ f ∈ bitFuncs F, ∑ μ ∈ uniMatchFiber Γ F f, (Perm.sign μ : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := bitOf Γ) (t := bitFuncs F)]
    · refine Finset.sum_congr rfl fun f _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext μ; simp [uniMatchFiber, and_assoc]
    · intro μ hμ
      obtain ⟨hμu, hFμ⟩ := Finset.mem_filter.mp hμ
      rw [← hFμ]
      exact (twoFactorOf_mem_twoFactors Γ hμu).2
  rw [hpart2]
  have h0 : (fun _ _ => false) ∈ bitFuncs F :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ => rfl⟩
  have hne0 : (uniMatchFiber Γ F (fun _ _ => false)).Nonempty := by
    rw [← Finset.card_pos, (uniMatchFiber_card_and_sign Γ hF h0).1]
    exact pow_pos (by norm_num) _
  have hsign_val : ∀ f ∈ bitFuncs F, ∀ μ ∈ uniMatchFiber Γ F f,
      Perm.sign μ = twoFactorSign Γ F := by
    intro f hf μ hμ
    simp only [twoFactorSign, hF, ↓reduceDIte]
    exact sign_eq_of_same_twoFactor Γ hF hf h0 hμ hne0.choose_spec
  have hinner : ∀ f ∈ bitFuncs F,
      (∑ μ ∈ uniMatchFiber Γ F f, (Perm.sign μ : ℤ)) =
        (2 : ℤ) ^ (2 * m) * (twoFactorSign Γ F : ℤ) := by
    intro f hf
    rw [Finset.sum_congr rfl fun μ hμ => congrArg Units.val (hsign_val f hf μ hμ)]
    rw [Finset.sum_const, (uniMatchFiber_card_and_sign Γ hF hf).1, nsmul_eq_mul]
    push_cast; rfl
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_bitFuncs_twoFactor Γ hF, nsmul_eq_mul]
  push_cast
  have h4 : (2 : ℤ) ^ (2 * m) * (2 : ℤ) ^ (2 * m) = (2 : ℤ) ^ (4 * m) := by
    rw [← pow_add]; congr 1; omega
  rw [← mul_assoc, h4]

/-- **Lemma 23**: If `Γ` has an odd number of perfect matchings, then `det(cfiMatrix K Γ) ≠ 0`
and `det(cfiMatrixFin K Γ) ≠ 0` over any field (or characteristic-zero commutative ring) `K`. -/
theorem det_cfiMatrix_ne_zero {K : Type*} [CommRing K] [CharZero K] {m : ℕ}
    (Γ : CubicBipartiteGraph m) (hodd : Odd Γ.perfectMatchings.card) :
    (cfiMatrix K Γ).det ≠ 0 ∧ (cfiMatrixFin K Γ).det ≠ 0 := by
  have hodd_two : Odd Γ.twoFactors.card := by rwa [Γ.card_twoFactors_eq_card_perfectMatchings]
  have hsum_odd : Odd (∑ F ∈ Γ.twoFactors, (twoFactorSign Γ F : ℤ)) := by
    have hmod : ∀ S : Finset (Fin m → Fin m → Bool),
        (∀ F ∈ S, (twoFactorSign Γ F : ℤ) % 2 = 1) →
        (∑ F ∈ S, (twoFactorSign Γ F : ℤ)) % 2 = (S.card : ℤ) % 2 := fun S => by
      induction S using Finset.induction with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hS
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
        have h1 := hS a (Finset.mem_insert_self a s)
        have h2 := ih fun x hx => hS x (Finset.mem_insert_of_mem hx)
        omega
    rw [Int.odd_iff, hmod Γ.twoFactors fun F _ => by
      rcases Int.units_eq_one_or (twoFactorSign Γ F) with h | h <;> rw [h] <;> decide]
    obtain ⟨k, hk⟩ := hodd_two; rw [hk]; push_cast; omega
  have hdetZ_ne : (cfiMatrix ℤ Γ).det ≠ 0 := by
    rw [det_cfiMatrix_eq_mul_sum_twoFactors]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) fun h0 =>
      (by decide : ¬ Odd (0 : ℤ)) (h0 ▸ hsum_odd)
  have hmap : (Int.castRingHom K).mapMatrix (cfiMatrix ℤ Γ) = cfiMatrix K Γ := by
    ext x y; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, cfiMatrix_apply]
    split_ifs <;> simp
  have hne : (cfiMatrix K Γ).det ≠ 0 := by
    rw [show (cfiMatrix K Γ).det = ((cfiMatrix ℤ Γ).det : K) by rw [← hmap, ← RingHom.map_det]; rfl]
    exact Int.cast_ne_zero.mpr hdetZ_ne
  exact ⟨hne, by rwa [det_cfiMatrixFin]⟩

end

end Papers.lipics_itcs_2022_52
