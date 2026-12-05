module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Margarita P. Castro, Merve Bodur, Yongjia
   Song, "Markov Chain-based Policies for Multi-stage Stochastic Integer Linear Programming with
   an Application to Disaster Relief Logistics", arXiv:2207.14779 (v1),
   https://arxiv.org/abs/2207.14779. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extended-Real Inf-Addition and Finite Inf-Sums

This module provides extended-real inf-addition (`upperAdd`) and finite inf-sums (`upperSum`) on
`EReal`, with $\top + \bot = \top$ so that infeasibility ($+\infty$) dominates unboundedness below
($-\infty$) in Bellman minimization recursions, together with exact `sInf` distributivity over
sums and positive real scalars on arbitrary sets (including empty and unbounded-below sets),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_14779.upperAdd`, `Papers.arxiv_2207_14779.upperSum`: extended-real
  inf-addition and finite inf-sums on `EReal`.
* `Papers.arxiv_2207_14779.upperAdd_sInf`, `Papers.arxiv_2207_14779.upperSum_sInf`,
  `Papers.arxiv_2207_14779.mul_sInf_of_pos`,
  `Papers.arxiv_2207_14779.mul_sInf_coe_image_of_pos`,
  `Papers.arxiv_2207_14779.coe_add_sInf`, `Papers.arxiv_2207_14779.sInf_nested`:
  exact `sInf` distributivity and collapsing lemmas on arbitrary subsets of `EReal` and coerced
  real subsets.

## Source correspondence

* Extended-real Bellman recursion conventions underlying `\label{mod:scenarioTree}`, and
  `\label{mod:aggregated}` (`sec-modeling.tex`, Sections 2.1,
  2.3, and 2.5 of `arXiv:2207.14779v1`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2207_14779

/-- Extended-real inf-addition (upper addition) on `EReal`, agreeing with standard addition except
that `⊤` absorbs `⊥` (`upperAdd ⊤ ⊥ = upperAdd ⊥ ⊤ = ⊤`) so infeasibility (`⊤`) dominates
unboundedness below (`⊥`) in minimization problems. -/
noncomputable def upperAdd (a b : EReal) : EReal :=
  if a = ⊤ ∨ b = ⊤ then ⊤ else a + b

/-- Definitional unfolding of `upperAdd`. -/
theorem upperAdd_def (a b : EReal) : upperAdd a b = if a = ⊤ ∨ b = ⊤ then ⊤ else a + b := rfl

@[simp, grind =]
theorem upperAdd_top_left (b : EReal) : upperAdd ⊤ b = ⊤ := by simp [upperAdd]

@[simp, grind =]
theorem upperAdd_top_right (a : EReal) : upperAdd a ⊤ = ⊤ := by simp [upperAdd]

theorem upperAdd_of_ne_top {a b : EReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : upperAdd a b = a + b := by
  simp [upperAdd, ha, hb]

@[simp, grind =]
theorem upperAdd_coe_left (x : ℝ) (b : EReal) : upperAdd (x : EReal) b = (x : EReal) + b := by
  rcases eq_or_ne b ⊤ with rfl | hb <;> simp [upperAdd, *]

@[simp, grind =]
theorem upperAdd_coe_right (a : EReal) (y : ℝ) : upperAdd a (y : EReal) = a + (y : EReal) := by
  rcases eq_or_ne a ⊤ with rfl | ha <;> simp [upperAdd, *]

@[simp]
theorem upperAdd_zero_left (b : EReal) : upperAdd 0 b = b := by simpa using upperAdd_coe_left 0 b

@[simp]
theorem upperAdd_zero_right (a : EReal) : upperAdd a 0 = a := by simpa using upperAdd_coe_right a 0

theorem upperAdd_coe (x y : ℝ) : upperAdd (x : EReal) (y : EReal) = ((x + y : ℝ) : EReal) := by
  simp [EReal.coe_add]

@[simp, grind =]
theorem upperAdd_eq_top_iff {a b : EReal} : upperAdd a b = ⊤ ↔ a = ⊤ ∨ b = ⊤ := by
  by_cases h : a = ⊤ ∨ b = ⊤
  · simp [upperAdd, h]
  · push Not at h
    simp [upperAdd, h.1, h.2, EReal.add_ne_top h.1 h.2]

/-- Commutativity of `upperAdd`. -/
theorem upperAdd_comm (a b : EReal) : upperAdd a b = upperAdd b a := by
  rcases eq_or_ne a ⊤ with rfl | ha; · simp
  rcases eq_or_ne b ⊤ with rfl | hb; · simp
  simp [upperAdd, ha, hb, add_comm]

/-- Associativity of `upperAdd`. -/
theorem upperAdd_assoc (a b c : EReal) :
    upperAdd (upperAdd a b) c = upperAdd a (upperAdd b c) := by
  rcases eq_or_ne a ⊤ with rfl | ha; · simp
  rcases eq_or_ne b ⊤ with rfl | hb; · simp
  rcases eq_or_ne c ⊤ with rfl | hc; · simp
  simp [upperAdd, ha, hb, hc, EReal.add_ne_top ha hb, EReal.add_ne_top hb hc, add_assoc]

/-- Monotonicity of `upperAdd` in both arguments. -/
theorem upperAdd_mono {a₁ a₂ b₁ b₂ : EReal} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    upperAdd a₁ b₁ ≤ upperAdd a₂ b₂ := by
  by_cases h₂ : a₂ = ⊤ ∨ b₂ = ⊤
  · rcases h₂ with rfl | rfl <;> simp
  · push Not at h₂
    rw [upperAdd_of_ne_top (ne_top_of_le_ne_top h₂.1 ha) (ne_top_of_le_ne_top h₂.2 hb),
      upperAdd_of_ne_top h₂.1 h₂.2]
    exact add_le_add ha hb

/-- Positive real scalar multiplication distributes over `upperAdd`. -/
theorem mul_upperAdd_of_pos {p : ℝ} (hp : 0 < p) (a b : EReal) :
    (p : EReal) * upperAdd a b = upperAdd ((p : EReal) * a) ((p : EReal) * b) := by
  have hpE : (0 : EReal) < (p : EReal) := EReal.coe_pos.mpr hp
  induction a using EReal.rec <;> induction b using EReal.rec <;>
    simp [upperAdd, ← EReal.coe_add, ← EReal.coe_mul, mul_add,
      EReal.mul_bot_of_pos hpE, EReal.mul_top_of_pos hpE]

/-- Finite inf-sum on `EReal` induced by `upperAdd`: equals `⊤` if any summand over `s` is `⊤`,
and otherwise coincides with the standard `EReal` sum. -/
noncomputable def upperSum {ι : Type*} (s : Finset ι) (f : ι → EReal) : EReal :=
  if ∃ i ∈ s, f i = ⊤ then ⊤ else ∑ i ∈ s, f i

/-- Definitional unfolding of `upperSum`. -/
theorem upperSum_def {ι : Type*} (s : Finset ι) (f : ι → EReal) :
    upperSum s f = if ∃ i ∈ s, f i = ⊤ then ⊤ else ∑ i ∈ s, f i := rfl

@[simp, grind =]
theorem upperSum_empty {ι : Type*} (f : ι → EReal) : upperSum (∅ : Finset ι) f = 0 := by
  simp [upperSum]

private theorem sum_ne_top_of_forall_ne_top {ι : Type*} {s : Finset ι} {f : ι → EReal}
    (h : ∀ i ∈ s, f i ≠ ⊤) : (∑ i ∈ s, f i) ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_top (h a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

@[simp, grind =]
theorem upperSum_eq_top_iff {ι : Type*} {s : Finset ι} {f : ι → EReal} :
    upperSum s f = ⊤ ↔ ∃ i ∈ s, f i = ⊤ := by
  by_cases h : ∃ i ∈ s, f i = ⊤
  · simp [upperSum, h]
  · refine ⟨fun htop ↦ ?_, fun h' ↦ (h h').elim⟩
    rw [upperSum, ite_eq_right h] at htop
    push Not at h
    exact (sum_ne_top_of_forall_ne_top h htop).elim

theorem upperSum_of_forall_ne_top {ι : Type*} {s : Finset ι} {f : ι → EReal}
    (h : ∀ i ∈ s, f i ≠ ⊤) : upperSum s f = ∑ i ∈ s, f i := by
  have hnot : ¬∃ i ∈ s, f i = ⊤ := by push Not; exact h
  simp [upperSum, hnot]

@[simp]
theorem upperSum_attach {ι : Type*} (s : Finset ι) (f : ι → EReal) :
    upperSum s.attach (fun x ↦ f x.1) = upperSum s f := by
  by_cases h : ∃ i ∈ s, f i = ⊤
  · rcases h with ⟨i, hi, htop⟩
    have ha : ∃ x ∈ s.attach, f x.1 = ⊤ := ⟨⟨i, hi⟩, Finset.mem_attach _ _, htop⟩
    rw [upperSum_eq_top_iff.mpr ha, upperSum_eq_top_iff.mpr ⟨i, hi, htop⟩]
  · have ha : ¬∃ x ∈ s.attach, f x.1 = ⊤ := by rintro ⟨⟨i, hi⟩, _, htop⟩; exact h ⟨i, hi, htop⟩
    rw [upperSum, ite_eq_right ha, upperSum, ite_eq_right h, Finset.sum_attach]

@[simp]
theorem upperSum_insert {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι} (ha : a ∉ s)
    (f : ι → EReal) : upperSum (insert a s) f = upperAdd (f a) (upperSum s f) := by
  by_cases htop : f a = ⊤ ∨ ∃ i ∈ s, f i = ⊤
  · rcases htop with hfa | ⟨i, hi, hfi⟩
    · simp [upperSum_eq_top_iff.mpr ⟨a, Finset.mem_insert_self a s, hfa⟩, hfa]
    · simp [upperSum_eq_top_iff.mpr ⟨i, Finset.mem_insert_of_mem hi, hfi⟩,
        upperSum_eq_top_iff.mpr ⟨i, hi, hfi⟩]
  · push Not at htop
    have hall : ∀ j ∈ insert a s, f j ≠ ⊤ := fun j hj ↦ by
      rcases Finset.mem_insert.mp hj with rfl | hjs; exacts [htop.1, htop.2 j hjs]
    have hs_ne : upperSum s f ≠ ⊤ := by rw [ne_eq, upperSum_eq_top_iff]; push Not; exact htop.2
    rw [upperSum_of_forall_ne_top hall, upperAdd_of_ne_top htop.1 hs_ne,
      upperSum_of_forall_ne_top htop.2, Finset.sum_insert ha]

@[simp]
theorem upperSum_coe {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    upperSum s (fun i ↦ (f i : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  rw [upperSum_of_forall_ne_top (fun i _ ↦ EReal.coe_ne_top (f i)), EReal.coe_finsetSum]

theorem upperSum_congr {ι : Type*} {s₁ s₂ : Finset ι} {f₁ f₂ : ι → EReal}
    (hs : s₁ = s₂) (hf : ∀ i ∈ s₂, f₁ i = f₂ i) : upperSum s₁ f₁ = upperSum s₂ f₂ := by
  subst hs
  by_cases h : ∃ i ∈ s₁, f₁ i = ⊤
  · rcases h with ⟨i, hi, htop⟩
    rw [upperSum_eq_top_iff.mpr ⟨i, hi, htop⟩,
      upperSum_eq_top_iff.mpr ⟨i, hi, (hf i hi).symm.trans htop⟩]
  · have h₂ : ¬∃ i ∈ s₁, f₂ i = ⊤ := fun ⟨i, hi, htop⟩ ↦ h ⟨i, hi, (hf i hi).trans htop⟩
    rw [upperSum, ite_eq_right h, upperSum, ite_eq_right h₂]
    exact Finset.sum_congr rfl hf

/-- Monotonicity of `upperSum` pointwise on `s`. -/
theorem upperSum_mono {ι : Type*} {s : Finset ι} {f g : ι → EReal}
    (h : ∀ i ∈ s, f i ≤ g i) : upperSum s f ≤ upperSum s g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [upperSum_insert ha, upperSum_insert ha]
    exact upperAdd_mono (h a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

/-- Positive real scalar multiplication distributes over `upperSum`. -/
theorem mul_upperSum_of_pos {ι : Type*} {p : ℝ} (hp : 0 < p) (s : Finset ι) (f : ι → EReal) :
    (p : EReal) * upperSum s f = upperSum s (fun i ↦ (p : EReal) * f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [upperSum_insert ha, upperSum_insert ha, mul_upperAdd_of_pos hp, ih]

/-- Finite `upperSum` distributes over `upperAdd`. -/
theorem upperSum_upperAdd_distrib {ι : Type*} (s : Finset ι) (f g : ι → EReal) :
    upperSum s (fun i ↦ upperAdd (f i) (g i)) = upperAdd (upperSum s f) (upperSum s g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [upperSum_insert ha, upperSum_insert ha, upperSum_insert ha, ih,
      upperAdd_assoc, upperAdd_assoc]
    congr 1
    rw [← upperAdd_assoc, upperAdd_comm (g a), upperAdd_assoc]

private theorem inv_mul_cancel_ereal_pos {p : ℝ} (hp : 0 < p) (z : EReal) :
    ((p⁻¹ : ℝ) : EReal) * ((p : EReal) * z) = z := by
  have hpE : (0 : EReal) < (p : EReal) := EReal.coe_pos.mpr hp
  have hpinvE : (0 : EReal) < ((p⁻¹ : ℝ) : EReal) := EReal.coe_pos.mpr (inv_pos.mpr hp)
  induction z using EReal.rec with
  | bot => rw [EReal.mul_bot_of_pos hpE, EReal.mul_bot_of_pos hpinvE]
  | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, inv_mul_cancel_left₀ hp.ne']
  | top => rw [EReal.mul_top_of_pos hpE, EReal.mul_top_of_pos hpinvE]

private noncomputable def mulPosOrderIso {p : ℝ} (hp : 0 < p) : EReal ≃o EReal where
  toFun x := (p : EReal) * x
  invFun x := ((p⁻¹ : ℝ) : EReal) * x
  left_inv x := inv_mul_cancel_ereal_pos hp x
  right_inv x := by simpa only [inv_inv] using inv_mul_cancel_ereal_pos (inv_pos.mpr hp) x
  map_rel_iff' {x y} := by
    refine ⟨fun h ↦ ?_, fun h ↦ mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hp.le)⟩
    have h' : ((p⁻¹ : ℝ) : EReal) * ((p : EReal) * x) ≤
        ((p⁻¹ : ℝ) : EReal) * ((p : EReal) * y) :=
      mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_pos.mpr hp).le)
    rwa [inv_mul_cancel_ereal_pos hp x, inv_mul_cancel_ereal_pos hp y] at h'

private theorem neg_add_cancel_ereal (c : ℝ) (x : EReal) :
    ((-c : ℝ) : EReal) + ((c : EReal) + x) = x := by
  induction x using EReal.rec with
  | bot => simp
  | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; simp
  | top => simp

private noncomputable def addCoeOrderIso (c : ℝ) : EReal ≃o EReal where
  toFun x := (c : EReal) + x
  invFun x := ((-c : ℝ) : EReal) + x
  left_inv x := neg_add_cancel_ereal c x
  right_inv x := by simpa only [neg_neg] using neg_add_cancel_ereal (-c) x
  map_rel_iff' {x y} :=
    ⟨fun h ↦ (EReal.addLECancellable_coe c).add_le_add_iff_left.mp h,
      fun h ↦ add_le_add_right h (c : EReal)⟩

/-- Positive real scalar multiplication commutes with `sInf` on arbitrary subsets of `EReal`
(including empty and unbounded-below sets). -/
theorem mul_sInf_of_pos {p : ℝ} (hp : 0 < p) (S : Set EReal) :
    (p : EReal) * sInf S = sInf ((fun x ↦ (p : EReal) * x) '' S) := by
  rw [sInf_image]; exact (mulPosOrderIso hp).map_sInf S

/-- Positive real scalar multiplication commutes with `sInf` of coerced real sets `A : Set ℝ`
(including `A = ∅` and unbounded-below `A`). -/
theorem mul_sInf_coe_image_of_pos {p : ℝ} (hp : 0 < p) (A : Set ℝ) :
    (p : EReal) * sInf (Real.toEReal '' A) =
      sInf ((fun r : ℝ ↦ ((p * r : ℝ) : EReal)) '' A) := by
  rw [mul_sInf_of_pos hp, Set.image_image]; rfl

/-- Addition of a real scalar commutes with `sInf` on arbitrary subsets of `EReal`. -/
theorem coe_add_sInf (c : ℝ) (S : Set EReal) :
    (c : EReal) + sInf S = sInf ((fun x ↦ (c : EReal) + x) '' S) := by
  rw [sInf_image]; exact (addCoeOrderIso c).map_sInf S

private theorem sInf_upperAdd_le_bot_left {A B : Set EReal} (hAbot : sInf A = ⊥)
    {a₀ b₀ : EReal} (ha₀ : a₀ ∈ A) (ha₀_lt : a₀ < ⊤) (hb₀ : b₀ ∈ B) (hb₀_lt : b₀ < ⊤) :
    sInf { z : EReal | ∃ a ∈ A, ∃ b ∈ B, z = upperAdd a b } ≤ ⊥ := by
  rcases eq_or_ne b₀ ⊥ with hb₀bot | hb₀_nbot
  · refine sInf_le ⟨a₀, ha₀, b₀, hb₀, ?_⟩
    rw [hb₀bot, upperAdd_of_ne_top ha₀_lt.ne_top bot_ne_top, EReal.add_bot]
  · lift b₀ to ℝ using ⟨hb₀_lt.ne_top, hb₀_nbot⟩
    rw [le_bot_iff, sInf_eq_bot]
    intro m hm
    induction m using EReal.rec with
    | bot => exact (lt_irrefl ⊥ hm).elim
    | coe r =>
      obtain ⟨a, ha, ha_lt⟩ := sInf_lt_iff.mp (hAbot ▸ EReal.bot_lt_coe (r - b₀))
      refine ⟨upperAdd a (b₀ : EReal), ⟨a, ha, b₀, hb₀, rfl⟩, ?_⟩
      rw [upperAdd_coe_right]
      calc a + (b₀ : EReal) < ((r - b₀ : ℝ) : EReal) + (b₀ : EReal) :=
            EReal.add_lt_add_right_coe ha_lt b₀
        _ = (r : EReal) := by rw [← EReal.coe_add]; simp
    | top =>
      refine ⟨upperAdd a₀ (b₀ : EReal), ⟨a₀, ha₀, b₀, hb₀, rfl⟩, ?_⟩
      rw [upperAdd_coe_right]
      exact EReal.add_lt_top ha₀_lt.ne_top (EReal.coe_ne_top b₀)

/-- Exact distributivity of `upperAdd` over `sInf` for arbitrary subsets `A, B : Set EReal`
(including empty sets, unbounded-below sets, and sets containing `⊥` or `⊤`). -/
theorem upperAdd_sInf (A B : Set EReal) :
    upperAdd (sInf A) (sInf B) =
      sInf { z : EReal | ∃ a ∈ A, ∃ b ∈ B, z = upperAdd a b } := by
  let S : Set EReal := { z : EReal | ∃ a ∈ A, ∃ b ∈ B, z = upperAdd a b }
  change upperAdd (sInf A) (sInf B) = sInf S
  apply le_antisymm
  · exact le_sInf fun _ ⟨a, ha, b, hb, h⟩ ↦ h ▸ upperAdd_mono (sInf_le ha) (sInf_le hb)
  · by_cases htop : sInf A = ⊤ ∨ sInf B = ⊤
    · rcases htop with hA | hB
      · have hStop : sInf S = ⊤ := sInf_eq_top.mpr fun _ ⟨a, ha, _, _, h⟩ ↦
          by simp [h, top_le_iff.mp (hA ▸ sInf_le ha)]
        rw [hA, upperAdd_top_left, hStop]
      · have hStop : sInf S = ⊤ := sInf_eq_top.mpr fun _ ⟨_, _, b, hb, h⟩ ↦
          by simp [h, top_le_iff.mp (hB ▸ sInf_le hb)]
        rw [hB, upperAdd_top_right, hStop]
    · push Not at htop
      obtain ⟨hA_ne, hB_ne⟩ := htop
      rw [upperAdd_of_ne_top hA_ne hB_ne]
      obtain ⟨a₀, ha₀, ha₀_lt⟩ := sInf_lt_iff.mp hA_ne.lt_top
      obtain ⟨b₀, hb₀, hb₀_lt⟩ := sInf_lt_iff.mp hB_ne.lt_top
      rcases eq_or_ne (sInf A) ⊥ with hAbot | hA_nbot
      · rw [hAbot, EReal.bot_add]
        exact sInf_upperAdd_le_bot_left hAbot ha₀ ha₀_lt hb₀ hb₀_lt
      · rcases eq_or_ne (sInf B) ⊥ with hBbot | hB_nbot
        · rw [hBbot, EReal.add_bot]
          have hcomm : S = { z : EReal | ∃ b ∈ B, ∃ a ∈ A, z = upperAdd b a } := by
            ext z; simp only [S, Set.mem_ofPred_eq]
            exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, h.trans (upperAdd_comm a b)⟩,
              fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, h.trans (upperAdd_comm b a)⟩⟩
          rw [hcomm]
          exact sInf_upperAdd_le_bot_left hBbot hb₀ hb₀_lt ha₀ ha₀_lt
        · obtain ⟨x, hx⟩ := EReal.canLift.prf (sInf A) ⟨hA_ne, hA_nbot⟩
          obtain ⟨y, hy⟩ := EReal.canLift.prf (sInf B) ⟨hB_ne, hB_nbot⟩
          rw [← hx, ← hy, ← EReal.coe_add]
          by_contra hlt
          push Not at hlt
          have hs_nbot : sInf S ≠ ⊥ := ne_bot_of_gt (lt_of_le_of_lt (EReal.bot_lt_coe _).le hlt)
          rcases eq_or_ne (sInf S) ⊤ with hStop | hS_ntop
          · have htop_ab : upperAdd a₀ b₀ = ⊤ :=
              top_le_iff.mp (hStop ▸ sInf_le ⟨a₀, ha₀, b₀, hb₀, rfl⟩)
            rcases upperAdd_eq_top_iff.mp htop_ab with ha₀t | hb₀t
            · exact ha₀_lt.ne_top ha₀t
            · exact hb₀_lt.ne_top hb₀t
          · obtain ⟨z, hz⟩ := EReal.canLift.prf (sInf S) ⟨hS_ntop, hs_nbot⟩
            rw [← hz, EReal.coe_lt_coe_iff] at hlt
            set ε : ℝ := (z - (x + y)) / 2
            have hε : 0 < ε := by dsimp [ε]; linarith
            obtain ⟨a, ha, ha_lt⟩ := sInf_lt_iff.mp
              (show sInf A < ((x + ε : ℝ) : EReal) by rw [← hx, EReal.coe_lt_coe_iff]; linarith)
            obtain ⟨b, hb, hb_lt⟩ := sInf_lt_iff.mp
              (show sInf B < ((y + ε : ℝ) : EReal) by rw [← hy, EReal.coe_lt_coe_iff]; linarith)
            have hab_le : (z : EReal) ≤ a + b := by
              have hle := sInf_le (show upperAdd a b ∈ S from ⟨a, ha, b, hb, rfl⟩)
              rwa [← hz, upperAdd_of_ne_top ha_lt.ne_top hb_lt.ne_top] at hle
            have hab_lt : a + b < (z : EReal) := by
              calc a + b < ((x + ε : ℝ) : EReal) + ((y + ε : ℝ) : EReal) :=
                    EReal.add_lt_add ha_lt hb_lt
                _ = ((x + ε + (y + ε) : ℝ) : EReal) := by rw [← EReal.coe_add]
                _ = (z : EReal) := by congr 1; dsimp [ε]; ring
            exact (not_lt_of_ge hab_le) hab_lt

/-- Exact distributivity of `upperAdd` over `sInf` of coerced real sets `S₁, S₂ : Set ℝ`
(including empty and unbounded-below sets). -/
theorem upperAdd_sInf_coe_image (S₁ S₂ : Set ℝ) :
    upperAdd (sInf (Real.toEReal '' S₁)) (sInf (Real.toEReal '' S₂)) =
      sInf ((fun p : ℝ × ℝ ↦ ((p.1 + p.2 : ℝ) : EReal)) '' (S₁ ×ˢ S₂)) := by
  rw [upperAdd_sInf]; congr 1; ext z
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦
      ⟨x, y, ⟨hx, hy⟩, (upperAdd_coe x y).symm.trans h.symm⟩,
    fun ⟨x, y, ⟨hx, hy⟩, h⟩ ↦
      ⟨(x : EReal), ⟨x, hx, rfl⟩, (y : EReal), ⟨y, hy, rfl⟩, h.symm.trans (upperAdd_coe x y)⟩⟩

/-- Exact distributivity of finite `upperSum` over `sInf` for arbitrary families `S : ι → Set EReal`
(including empty and unbounded-below sets). -/
theorem upperSum_sInf {ι : Type*} (s : Finset ι) (S : ι → Set EReal) :
    upperSum s (fun i ↦ sInf (S i)) =
      sInf { v : EReal | ∃ g : ι → EReal, (∀ i ∈ s, g i ∈ S i) ∧ v = upperSum s g } := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hset : { v : EReal | ∃ g : ι → EReal, (∀ i ∈ (∅ : Finset ι), g i ∈ S i) ∧
        v = upperSum ∅ g } = {(0 : EReal)} := by ext v; simp
    rw [upperSum_empty, hset, sInf_singleton]
  | insert a s ha ih =>
    rw [upperSum_insert ha, ih, upperAdd_sInf]; congr 1; ext v
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, _, ⟨g', hg', rfl⟩, rfl⟩
      refine ⟨Function.update g' a x, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | his
        · simpa using hx
        · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
          rw [Function.update_of_ne hne]
          exact hg' i his
      · rw [upperSum_insert ha, Function.update_self]; congr 1
        refine (upperSum_congr rfl fun i hi ↦ ?_).symm
        have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
        rw [Function.update_of_ne hne]
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g a, hg a (Finset.mem_insert_self a s), upperSum s g,
        ⟨g, fun i hi ↦ hg i (Finset.mem_insert_of_mem hi), rfl⟩, (upperSum_insert ha g)⟩

/-- Exact distributivity of finite `upperSum` over `sInf` of coerced real sets `A : ι → Set ℝ`. -/
theorem upperSum_sInf_coe_image {ι : Type*} (s : Finset ι) (A : ι → Set ℝ) :
    upperSum s (fun i ↦ sInf (Real.toEReal '' A i)) =
      sInf { v : EReal |
        ∃ g : ι → ℝ, (∀ i ∈ s, g i ∈ A i) ∧ v = ((∑ i ∈ s, g i : ℝ) : EReal) } := by
  rw [upperSum_sInf]; congr 1; ext v
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨gE, hgE, rfl⟩
    classical
    have hchoose : ∀ i : ι, ∃ r : ℝ, i ∈ s → r ∈ A i ∧ (r : EReal) = gE i := fun i ↦
      if hi : i ∈ s then let ⟨r, hrA, hrEq⟩ := hgE i hi; ⟨r, fun _ ↦ ⟨hrA, hrEq⟩⟩
      else ⟨0, fun h ↦ (hi h).elim⟩
    choose g hg using hchoose
    exact ⟨g, fun i hi ↦ (hg i hi).1,
      (upperSum_congr rfl fun i hi ↦ (hg i hi).2.symm).trans (upperSum_coe s g)⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨fun i ↦ (g i : EReal), fun i hi ↦ ⟨g i, hg i hi, rfl⟩, (upperSum_coe s g).symm⟩

/-- Exact collapsing identity for nested `sInf` expressions. -/
theorem sInf_nested {α : Type*} {P : α → Prop} {F : α → Set EReal} :
    sInf { v : EReal | ∃ a, P a ∧ v = sInf (F a) } =
      sInf { w : EReal | ∃ a, P a ∧ w ∈ F a } := by
  apply le_antisymm
  · exact le_sInf fun w ⟨a, ha, hw⟩ ↦ le_trans (sInf_le ⟨a, ha, rfl⟩) (sInf_le hw)
  · exact le_sInf fun _ ⟨a, ha, h⟩ ↦ h ▸ le_sInf fun w hw ↦ sInf_le ⟨a, ha, hw⟩

end Papers.arxiv_2207_14779
