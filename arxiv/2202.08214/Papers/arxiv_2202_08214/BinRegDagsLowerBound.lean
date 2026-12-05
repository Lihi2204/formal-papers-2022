module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, "Lower Bounds for Subset Sum in
   Resolution with Modular Counting", arXiv:2202.08214, https://arxiv.org/abs/2202.08214.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08214.SplittingSystems
public import Papers.arxiv_2202_08214.AdditiveComb
public import Papers.arxiv_2202_08214.LinTreesLowerBound

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Lower Bounds for `BinRegDags^(p)` (Section 6)

This module formalizes Section 6 (`gacr.tex:952-1085`) of Fedor Part, *Lower Bounds for Subset Sum
in Resolution with Modular Counting* (`arXiv:2202.08214`):

1. **`systemFinset`** and **`span_systemFinset`**: the finite set of linear equations forming a
   matrix system `A x = b`, spanning `systemSpace A b`.
2. **Claim (`gacr.tex:995-1035`)** (`binRegDag_node_determines_subspace_and_supp`): in any
   `BinRegDags^(p)` refutation of an `(s, r)`-robust ECC instance with `2 * s < d`, the critical
   node `v_ρ` uniquely determines both the lifted subsystem `F_ρ ≤ systemSpace A b` and the
   support `supp(ρ̂)`.
3. **Theorem `\ref{firstMain}` (`gacr.tex:952-1083`)** (`binRegDag_size_lower_bound`): every
   `BinRegDags^(p)` refutation of an `(s, r)`-robust instance `(A, b) ∈ ECC_{n, k, d}` with
   `2 * s < d` has size at least `2 ^ (r / 2)`.
4. **Conditional superpolynomial corollary (`gacr.tex:1085`)**
   (`binRegDag_superpolynomial_of_robustnessConjecture`): `RobustnessConjecture p` implies
   superpolynomial `BinRegDags^(p)` size lower bounds for infinitely many `n`.
5. **Non-degenerate intended-domain non-vacuity witnesses** (`eccInstance_witness_seven`,
   `binRegDag_witness_joint_nonvacuous`): concrete witness over `𝔽_7` with `n = 4, k = 1, d = 4,
   s = 1, r = 1` jointly inhabiting `ECCInstance`, `IsRobust`, `BinRegDag`, and the hypotheses of
   Theorems `\ref{firstMain}` and `\ref{secondMain}`.
-/

public section

namespace Papers.arxiv_2202_08214

open Finset Matrix

/-- The finite set of row linear equations `{A_i · x = b_i | i : Fin k}` of a matrix system. -/
def systemFinset {p k n : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod p)) (b : Fin k → ZMod p) :
    Finset (LinEq p n) :=
  Finset.univ.image fun i : Fin k ↦ LinEq.mk (A i) (b i)

/-- The linear span of `systemFinset A b` equals `systemSpace A b`. -/
theorem span_systemFinset {p k n : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod p))
    (b : Fin k → ZMod p) :
    Submodule.span (ZMod p) (systemFinset A b : Set (LinEq p n)) = systemSpace A b := by
  rw [systemFinset, Finset.coe_image, Finset.coe_univ, Set.image_univ, systemSpace_eq_span]

/-! ### Path traversal and minimal partial assignments in `BinRegDags^(p)` -/

/-- One step along the path traced by a total Boolean assignment `ρ` in a `BinRegDag`. -/
private def pathNext {p n : ℕ} {F : Finset (LinEq p n)} (T : BinRegDag p n F)
    (ρ : Fin n → Bool) (v : Fin T.numNodes) : Fin T.numNodes :=
  match T.splitVar v with
  | none => v
  | some i => T.child v (ρ i)

/-- The `t`-th node on the path traced by `ρ` starting from `T.root`. -/
private def pathNode {p n : ℕ} {F : Finset (LinEq p n)} (T : BinRegDag p n F)
    (ρ : Fin n → Bool) (t : ℕ) : Fin T.numNodes :=
  (pathNext T ρ)^[t] T.root

private theorem pathNode_zero {p n : ℕ} {F : Finset (LinEq p n)} (T : BinRegDag p n F)
    (ρ : Fin n → Bool) : pathNode T ρ 0 = T.root := rfl

private theorem pathNode_succ {p n : ℕ} {F : Finset (LinEq p n)} (T : BinRegDag p n F)
    (ρ : Fin n → Bool) (t : ℕ) : pathNode T ρ (t + 1) = pathNext T ρ (pathNode T ρ t) :=
  Function.iterate_succ_apply' (pathNext T ρ) t T.root

private theorem pathNode_leaf_or_topo {p n : ℕ} {F : Finset (LinEq p n)} (T : BinRegDag p n F)
    (ρ : Fin n → Bool) :
    ∀ t : ℕ, T.splitVar (pathNode T ρ t) = none ∨
      T.topo (pathNode T ρ t) + t ≤ T.topo T.root := by
  intro t
  induction t with
  | zero => exact Or.inr (by simp [pathNode_zero])
  | succ t ih =>
    rw [pathNode_succ]
    rcases ih with hnone | hle
    · left
      simp [pathNext, hnone]
    · cases hsp : T.splitVar (pathNode T ρ t) with
      | none =>
        left
        simp [pathNext, hsp]
      | some i =>
        right
        simp only [pathNext, hsp]
        have hlt := T.topo_lt (pathNode T ρ t) i (ρ i) hsp
        omega

private theorem pathNode_reaches_leaf {p n : ℕ} {F : Finset (LinEq p n)} (T : BinRegDag p n F)
    (ρ : Fin n → Bool) :
    T.splitVar (pathNode T ρ (T.topo T.root + 1)) = none := by
  rcases pathNode_leaf_or_topo T ρ (T.topo T.root + 1) with hnone | hle
  · exact hnone
  · omega

/-- Discrete intermediate value theorem for unit-step upper-bounded sequences `f : ℕ → ℕ`. -/
private theorem exists_eq_of_step_le_add_one {f : ℕ → ℕ}
    (hstep : ∀ t, f (t + 1) ≤ f t + 1) :
    ∀ k s, f 0 ≤ s → s ≤ f k → ∃ t ≤ k, f t = s := by
  intro k
  induction k with
  | zero =>
    intro s h0 hk
    exact ⟨0, le_rfl, by omega⟩
  | succ k ih =>
    intro s h0 hk
    by_cases hle : s ≤ f k
    · obtain ⟨t, ht, hft⟩ := ih s h0 hle
      exact ⟨t, ht.trans (Nat.le_succ k), hft⟩
    · have hs := hstep k
      exact ⟨k + 1, le_rfl, by omega⟩

/-- Removing an unused variable from a partial assignment preserves `LinEq.restrictLin`. -/
private theorem restrictLin_eraseCoord_eq {p n : ℕ} (ρ : PartialAssign n) (i : Fin n)
    (e : LinEq p n) (hi : e.coeff i = 0) :
    LinEq.restrictLin (ρ.eraseCoord i) e = LinEq.restrictLin ρ e := by
  ext j
  · simp only [LinEq.restrictLin_coeff, PartialAssign.eraseCoord_apply]
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [hji]
  · simp only [LinEq.restrictLin_rhs]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PartialAssign.eraseCoord_apply]
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [hji]

/-- Core algebraic identity for Claim (`gacr.tex:995-1035`) and Case 2 of Theorem `\ref{firstMain}`:
if `F_span` has minimum weight `d > 2 * s`, `F₁, F₂ ≤ F_span`, `|supp(ρ₁)| = |supp(ρ₂)| = s`,
`DependsOn F₁ ρ₁.supp`, `DependsOn F₂ ρ₂.supp`, and `F₁|_{ρ₁} = F₂|_{ρ₂}`, then:
1. `F₁ = F₂`,
2. `ρ₁.supp = ρ₂.supp`, and
3. `e|_{ρ₁} = e|_{ρ₂}` for every `e ∈ F₁`. -/
theorem binRegDag_node_determines_subspace_and_supp {p n d s : ℕ}
    {F_span F₁ F₂ : Submodule (ZMod p) (LinEq p n)}
    (hmin : HasMinWeight F_span d) (hsd : 2 * s < d)
    (hF₁ : F₁ ≤ F_span) (hF₂ : F₂ ≤ F_span)
    {ρ₁ ρ₂ : PartialAssign n} (hcard₁ : ρ₁.supp.card = s) (hcard₂ : ρ₂.supp.card = s)
    (hdep₁ : DependsOn F₁ ρ₁.supp)
    (hmap : F₁.map (LinEq.restrictLin ρ₁) = F₂.map (LinEq.restrictLin ρ₂)) :
    F₁ = F₂ ∧ ρ₁.supp = ρ₂.supp ∧
      ∀ e ∈ F₁, LinEq.restrictLin ρ₁ e = LinEq.restrictLin ρ₂ e := by
  classical
  have huniq : ∀ e₁ ∈ F_span, ∀ e₂ ∈ F_span,
      LinEq.restrictLin ρ₁ e₁ = LinEq.restrictLin ρ₂ e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ heq
    by_contra hne
    have hdiff_ne : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr hne
    have hdiff_mem : e₁ - e₂ ∈ F_span := Submodule.sub_mem _ he₁ he₂
    have hge := hmin.le_weight hdiff_mem hdiff_ne
    have hsupp_sub : (Finset.univ.filter fun j : Fin n ↦ (e₁ - e₂).coeff j ≠ 0) ⊆
        ρ₁.supp ∪ ρ₂.supp := by
      intro j hj
      by_contra hnot
      rw [Finset.mem_union, not_or] at hnot
      have h1 : (ρ₁ j).isSome = false := by
        cases h : (ρ₁ j).isSome
        · rfl
        · exact absurd ((PartialAssign.mem_supp_iff ρ₁ j).mpr h) hnot.1
      have h2 : (ρ₂ j).isSome = false := by
        cases h : (ρ₂ j).isSome
        · rfl
        · exact absurd ((PartialAssign.mem_supp_iff ρ₂ j).mpr h) hnot.2
      have hcj := congrFun (congrArg LinEq.coeff heq) j
      simp only [LinEq.restrictLin_coeff, h1, h2, Bool.false_eq_true, ↓reduceIte] at hcj
      exact (Finset.mem_filter.mp hj).2 (by simp [hcj])
    have hwt_le : (e₁ - e₂).weight ≤ 2 * s := by
      calc (e₁ - e₂).weight
          = (Finset.univ.filter fun j : Fin n ↦ (e₁ - e₂).coeff j ≠ 0).card := by
            rw [LinEq.weight_eq_hammingNorm, hammingNorm]
        _ ≤ (ρ₁.supp ∪ ρ₂.supp).card := Finset.card_le_card hsupp_sub
        _ ≤ ρ₁.supp.card + ρ₂.supp.card := Finset.card_union_le _ _
        _ = 2 * s := by omega
    omega
  have hsub12 : ∀ e ∈ F₁, e ∈ F₂ ∧ LinEq.restrictLin ρ₁ e = LinEq.restrictLin ρ₂ e := by
    intro e he
    have hmem : LinEq.restrictLin ρ₁ e ∈ F₂.map (LinEq.restrictLin ρ₂) := by
      rw [← hmap]; exact Submodule.mem_map_of_mem he
    obtain ⟨e₂, he₂, heq⟩ := Submodule.mem_map.mp hmem
    have hee : e = e₂ := huniq e (hF₁ he) e₂ (hF₂ he₂) heq.symm
    subst hee
    exact ⟨he₂, heq.symm⟩
  have hF_eq : F₁ = F₂ := by
    apply le_antisymm
    · intro e he; exact (hsub12 e he).1
    · intro e₂ he₂
      have hmem : LinEq.restrictLin ρ₂ e₂ ∈ F₁.map (LinEq.restrictLin ρ₁) := by
        rw [hmap]; exact Submodule.mem_map_of_mem he₂
      obtain ⟨e₁, he₁, heq⟩ := Submodule.mem_map.mp hmem
      have hee : e₁ = e₂ := huniq e₁ (hF₁ he₁) e₂ (hF₂ he₂) heq
      exact hee ▸ he₁
  have hsupp_sub : ρ₁.supp ⊆ ρ₂.supp := by
    intro i hi
    obtain ⟨e, he, hci⟩ := (dependsOn_iff F₁ ρ₁.supp).mp hdep₁ i hi
    have heq := (hsub12 e he).2
    have hcj := congrFun (congrArg LinEq.coeff heq) i
    have h1 : (ρ₁ i).isSome = true := (PartialAssign.mem_supp_iff ρ₁ i).mp hi
    simp only [LinEq.restrictLin_coeff, h1, ↓reduceIte] at hcj
    by_contra hi2
    have h2 : (ρ₂ i).isSome = false := by
      cases h : (ρ₂ i).isSome
      · rfl
      · exact absurd ((PartialAssign.mem_supp_iff ρ₂ i).mpr h) hi2
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at hcj
    exact hci hcj.symm
  have hsupp_eq : ρ₁.supp = ρ₂.supp :=
    Finset.eq_of_subset_of_card_le hsupp_sub (by omega)
  exact ⟨hF_eq, hsupp_eq, fun e he ↦ (hsub12 e he).2⟩

/-- Helper: if `f` factors through `g` on `s`, then `(s.image f).card ≤ (s.image g).card`. -/
private theorem card_image_le_of_eq_imp {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ x ∈ s, ∀ y ∈ s, g x = g y → f x = f y) :
    (s.image f).card ≤ (s.image g).card := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨x₀, _⟩ := hs
    let lift : γ → β := fun z ↦
      if hex : ∃ x ∈ s, g x = z then f (Classical.choose hex) else f x₀
    have hsub : s.image f ⊆ (s.image g).image lift := by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      refine Finset.mem_image.mpr ⟨g x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
      have hex : ∃ y ∈ s, g y = g x := ⟨x, hx, rfl⟩
      simp only [lift, hex, ↓reduceDIte]
      have hy := Classical.choose_spec hex
      exact h _ hy.1 x hx hy.2
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs; simp

/-! ### Theorem `\ref{firstMain}` (`gacr.tex:952-1083`) -/

/-- **Theorem `\ref{firstMain}` (`gacr.tex:952-1083`)**: if an instance `(A, b) ∈ ECC_{n, k, d}`
over a prime field `𝔽_p` is `(s, r)`-robust for some `s < d / 2` (`2 * s < d`), then every
`BinRegDags^(p)` refutation `T` of `A x = b` has size at least `2 ^ (r / 2)` (`2 ^ Ω(r)`). -/
theorem binRegDag_size_lower_bound {p n k d s r : ℕ} [Fact p.Prime]
    (inst : ECCInstance p n k d) (hsd : 2 * s < d)
    (hrob : IsRobust p inst.mat inst.rhs s r)
    (T : BinRegDag p n (systemFinset inst.mat inst.rhs)) :
    (2 : ℝ) ^ ((r : ℝ) / 2) ≤ (T.size : ℝ) := by
  classical
  -- Trivial case `r = 0`: `T.root : Fin T.numNodes` already implies `1 ≤ T.size`.
  by_cases hr0 : r = 0
  · subst hr0
    have hpos : 0 < T.numNodes := Fin.pos T.root
    have h1 : (1 : ℝ) ≤ (T.size : ℝ) := by
      rw [BinRegDag.size_eq]
      exact_mod_cast hpos
    simpa using h1
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
  let F : Finset (LinEq p n) := systemFinset inst.mat inst.rhs
  let F_span : Submodule (ZMod p) (LinEq p n) := systemSpace inst.mat inst.rhs
  have hF_span : Submodule.span (ZMod p) (F : Set (LinEq p n)) = F_span :=
    span_systemFinset inst.mat inst.rhs
  have hmin : HasMinWeight F_span d := inst.minDist.hasMinWeight_systemSpace inst.rhs
  -- For each full Boolean assignment `ρ`, extract the critical node `v_ρ`, minimizing partial
  -- assignment `ρ̂` (`|supp(ρ̂)| = s`), and lifted subsystem `F_ρ ≤ F_span`.
  let validAssigns (ρ : Fin n → Bool) (v : Fin T.numNodes) : Finset (PartialAssign n) :=
    Finset.univ.filter fun σ ↦
      σ.Agrees ρ ∧
      Submodule.span (ZMod p) (T.sys v : Set (LinEq p n)) ≤ F_span.map (LinEq.restrictLin σ)
  have hvalid_root : ∀ ρ : Fin n → Bool, PartialAssign.empty n ∈ validAssigns ρ T.root := by
    intro ρ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, PartialAssign.agrees_empty ρ, ?_⟩
    rw [T.root_sys, hF_span]
    intro e he
    exact ⟨e, he, LinEq.restrictLin_empty e⟩
  have hvalid_step : ∀ (ρ : Fin n → Bool) (t : ℕ) (σ : PartialAssign n),
      σ ∈ validAssigns ρ (pathNode T ρ t) →
      ∃ σ' ∈ validAssigns ρ (pathNode T ρ (t + 1)), σ'.supp.card ≤ σ.supp.card + 1 := by
    intro ρ t σ hσ
    have ⟨hag, hsub⟩ := (Finset.mem_filter.mp hσ).2
    rw [pathNode_succ]
    cases hsp : T.splitVar (pathNode T ρ t) with
    | none =>
      refine ⟨σ, ?_, Nat.le_succ _⟩
      simpa [pathNext, hsp] using hσ
    | some i =>
      refine ⟨σ.setCoord i (ρ i), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, PartialAssign.agrees_setCoord hag, ?_⟩
        simp only [pathNext, hsp]
        have hedge := T.edge_restrict (pathNode T ρ t) i (ρ i) hsp
        refine hedge.trans ((Submodule.map_mono hsub).trans ?_)
        rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
        have hcomp : σ i = none ∨ σ i = some (ρ i) := by
          cases hσi : σ i with
          | none => exact Or.inl rfl
          | some b =>
            exact Or.inr (congrArg some (((PartialAssign.agrees_iff σ ρ).mp hag) i b hσi).symm)
        rw [LinEq.restrictLin_comp_setCoord hcomp e]
        exact Submodule.mem_map_of_mem he
      · rw [PartialAssign.supp_setCoord]
        exact Finset.card_insert_le _ _
  have hvalid_ne : ∀ (ρ : Fin n → Bool) (t : ℕ), (validAssigns ρ (pathNode T ρ t)).Nonempty := by
    intro ρ t
    induction t with
    | zero => exact ⟨PartialAssign.empty n, hvalid_root ρ⟩
    | succ t ih =>
      obtain ⟨σ, hσ⟩ := ih
      obtain ⟨σ', hσ', _⟩ := hvalid_step ρ t σ hσ
      exact ⟨σ', hσ'⟩
  have hleaf_ge_d : ∀ (ρ : Fin n → Bool) (σ : PartialAssign n),
      σ ∈ validAssigns ρ (pathNode T ρ (T.topo T.root + 1)) → d ≤ σ.supp.card := by
    intro ρ σ hσ
    by_contra hlt
    push Not at hlt
    have hsub := (Finset.mem_filter.mp hσ).2.2
    have hmin_map : HasMinWeight (F_span.map (LinEq.restrictLin σ)) (d - σ.supp.card) := by
      rw [hasMinWeight_iff]
      rintro _ ⟨e, he, rfl⟩ hne
      have he_ne : e ≠ 0 := by intro h0; apply hne; simp [h0]
      have h1 := hmin.le_weight he he_ne
      have h2 := LinEq.weight_le_weight_restrictLin_add_card_supp σ e
      omega
    have hsat_map : FieldSat ((F_span.map (LinEq.restrictLin σ) :
        Submodule (ZMod p) (LinEq p n)) : Set (LinEq p n)) :=
      hmin_map.fieldSat (by omega)
    obtain ⟨x, hx⟩ := (fieldSat_iff _).mp hsat_map
    have hsat_leaf : FieldSat (T.sys (pathNode T ρ (T.topo T.root + 1)) : Set (LinEq p n)) := by
      rw [← fieldSat_span_iff, fieldSat_iff]
      exact ⟨x, fun e he ↦ hx e (hsub he)⟩
    exact T.leaf_fieldUnsat _ (pathNode_reaches_leaf T ρ) hsat_leaf
  have hcrit : ∀ ρ : Fin n → Bool,
      ∃ (v : Fin T.numNodes) (ρhat : PartialAssign n) (Fρ : Submodule (ZMod p) (LinEq p n)),
        ρhat.Agrees ρ ∧
        ρhat.supp.card = s ∧
        Fρ ≤ F_span ∧
        Fρ.map (LinEq.restrictLin ρhat) = Submodule.span (ZMod p) (T.sys v : Set (LinEq p n)) ∧
        DependsOn Fρ ρhat.supp ∧
        r ≤ Module.finrank (ZMod p)
          ((Fρ.map (LinEq.linearPart p n)).map (coordRestrictLin p ρhat.supp)) := by
    intro ρ
    let m : ℕ → ℕ := fun t ↦
      (Classical.choose (Finset.exists_min_image (validAssigns ρ (pathNode T ρ t))
        (fun σ ↦ σ.supp.card) (hvalid_ne ρ t))).supp.card
    have hm_mem : ∀ t, ∃ σ ∈ validAssigns ρ (pathNode T ρ t), σ.supp.card = m t := fun t ↦
      ⟨_, (Classical.choose_spec (Finset.exists_min_image (validAssigns ρ (pathNode T ρ t))
        (fun σ ↦ σ.supp.card) (hvalid_ne ρ t))).1, rfl⟩
    have hm_le : ∀ t, ∀ σ ∈ validAssigns ρ (pathNode T ρ t), m t ≤ σ.supp.card := fun t ↦
      (Classical.choose_spec (Finset.exists_min_image (validAssigns ρ (pathNode T ρ t))
        (fun σ ↦ σ.supp.card) (hvalid_ne ρ t))).2
    have hm0 : m 0 = 0 :=
      Nat.eq_zero_of_le_zero (by simpa using hm_le 0 (PartialAssign.empty n) (hvalid_root ρ))
    have hm_step : ∀ t, m (t + 1) ≤ m t + 1 := by
      intro t
      obtain ⟨σ, hσ, hcard⟩ := hm_mem t
      obtain ⟨σ', hσ', hle'⟩ := hvalid_step ρ t σ hσ
      have h1 := hm_le (t + 1) σ' hσ'
      omega
    have hm_leaf : d ≤ m (T.topo T.root + 1) := by
      obtain ⟨σ, hσ, hcard⟩ := hm_mem (T.topo T.root + 1)
      have := hleaf_ge_d ρ σ hσ
      omega
    obtain ⟨t₀, _, hmt₀⟩ := exists_eq_of_step_le_add_one hm_step (T.topo T.root + 1) s
      (by omega) (by omega)
    let v := pathNode T ρ t₀
    obtain ⟨ρhat, hρhat_mem, hρhat_card_eq⟩ := hm_mem t₀
    have hρhat_card : ρhat.supp.card = s := hρhat_card_eq.trans hmt₀
    have ⟨hρhat_ag, hρhat_sub⟩ := (Finset.mem_filter.mp hρhat_mem).2
    let Fρ : Submodule (ZMod p) (LinEq p n) :=
      (Submodule.span (ZMod p) (T.sys v : Set (LinEq p n))).comap (LinEq.restrictLin ρhat) ⊓ F_span
    have hFρ_le : Fρ ≤ F_span := inf_le_right
    have hFρ_map : Fρ.map (LinEq.restrictLin ρhat) =
        Submodule.span (ZMod p) (T.sys v : Set (LinEq p n)) := by
      apply le_antisymm
      · rintro _ ⟨e, ⟨he1, _⟩, rfl⟩; exact he1
      · intro u hu
        obtain ⟨e, heF, rfl⟩ := Submodule.mem_map.mp (hρhat_sub hu)
        exact Submodule.mem_map_of_mem ⟨hu, heF⟩
    have hFρ_unsat : ¬ BoolSatSet ((Fρ.map (LinEq.restrictLin ρhat) :
        Submodule (ZMod p) (LinEq p n)) : Set (LinEq p n)) := by
      rw [hFρ_map, boolSatSet_span_iff]
      exact T.sys_boolUnsat v
    have hFρ_dep : DependsOn Fρ ρhat.supp := by
      rw [dependsOn_iff]
      intro i hi
      by_contra hall
      push Not at hall
      let σ' := ρhat.eraseCoord i
      have hσ'_ag : σ'.Agrees ρ :=
        PartialAssign.agrees_of_subAssign (PartialAssign.subAssign_eraseCoord ρhat i) hρhat_ag
      have hσ'_sub : Submodule.span (ZMod p) (T.sys v : Set (LinEq p n)) ≤
          F_span.map (LinEq.restrictLin σ') := by
        rw [← hFρ_map]
        rintro _ ⟨e, he, rfl⟩
        rw [← restrictLin_eraseCoord_eq ρhat i e (hall e he)]
        exact Submodule.mem_map_of_mem (hFρ_le he)
      have hσ'_mem : σ' ∈ validAssigns ρ v :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ'_ag, hσ'_sub⟩
      have hσ'_card : σ'.supp.card + 1 = s := by
        rw [PartialAssign.supp_eraseCoord, Finset.card_erase_add_one hi, hρhat_card]
      have hmin_ge := hm_le t₀ σ' hσ'_mem
      omega
    have hr_le := (isRobust_iff p inst.mat inst.rhs s r).mp hrob ρhat Fρ hρhat_card hFρ_le
      hFρ_unsat hFρ_dep
    exact ⟨v, ρhat, Fρ, hρhat_ag, hρhat_card, hFρ_le, hFρ_map, hFρ_dep, hr_le⟩
  choose vOf ρhatOf FOf hρhat_ag hρhat_card hF_le hF_map hF_dep hF_rank using hcrit
  -- Deduce `r ≤ s` (so `1 ≤ s` and `ε = r / (2 * s) ∈ (0, 1)`).
  have hr_le_s : r ≤ s := by
    let ρ₀ : Fin n → Bool := fun _ ↦ false
    calc r ≤ Module.finrank (ZMod p)
            ((FOf ρ₀ |>.map (LinEq.linearPart p n)).map (coordRestrictLin p (ρhatOf ρ₀).supp)) :=
          hF_rank ρ₀
      _ ≤ Module.finrank (ZMod p) ((ρhatOf ρ₀).supp → ZMod p) := Submodule.finrank_le _
      _ = (ρhatOf ρ₀).supp.card := by
        simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
          Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one]
      _ = s := hρhat_card ρ₀
  have hs_pos : 1 ≤ s := hr_pos.trans hr_le_s
  let ε : ℝ := (r : ℝ) / (2 * (s : ℝ))
  -- Claim (`gacr.tex:995-1035`): `vOf ρ` determines `(FOf ρ, (ρhatOf ρ).supp)`.
  have hclaim : ∀ ρ₁ ρ₂ : Fin n → Bool, vOf ρ₁ = vOf ρ₂ →
      FOf ρ₁ = FOf ρ₂ ∧ (ρhatOf ρ₁).supp = (ρhatOf ρ₂).supp ∧
      ∀ e ∈ FOf ρ₁, LinEq.restrictLin (ρhatOf ρ₁) e = LinEq.restrictLin (ρhatOf ρ₂) e := by
    intro ρ₁ ρ₂ hv
    exact binRegDag_node_determines_subspace_and_supp hmin hsd (hF_le ρ₁) (hF_le ρ₂)
      (hρhat_card ρ₁) (hρhat_card ρ₂) (hF_dep ρ₁) (by rw [hF_map ρ₁, hF_map ρ₂, hv])
  let X : Finset (Fin T.numNodes) := Finset.univ.image vOf
  let Y : Finset (Submodule (ZMod p) (LinEq p n) × Finset (Fin n)) :=
    Finset.univ.image fun ρ ↦ (FOf ρ, (ρhatOf ρ).supp)
  have hX_le_size : X.card ≤ T.size := by
    rw [BinRegDag.size_eq]
    exact (Finset.card_le_univ X).trans (by simp)
  have hY_le_X : Y.card ≤ X.card :=
    card_image_le_of_eq_imp Finset.univ (fun ρ ↦ (FOf ρ, (ρhatOf ρ).supp)) vOf
      fun ρ₁ _ ρ₂ _ hv ↦ by
        obtain ⟨hF, hS, _⟩ := hclaim ρ₁ ρ₂ hv
        exact Prod.ext hF hS
  -- Case split on `|Y| ≥ 2 ^ (r / 2)` vs `|Y| < 2 ^ (r / 2)`.
  by_cases hY_big : (2 : ℝ) ^ ((r : ℝ) / 2) ≤ (Y.card : ℝ)
  · have hYX : (Y.card : ℝ) ≤ (T.size : ℝ) := by exact_mod_cast hY_le_X.trans hX_le_size
    exact hY_big.trans hYX
  · push Not at hY_big
    -- Case 2: pigeonhole over `Y` yields a fiber `A₀` of size `≥ 2 ^ (n - r / 2)`.
    have hY_ne : Y.Nonempty := ⟨(FOf (fun _ ↦ false), (ρhatOf (fun _ ↦ false)).supp),
      Finset.mem_image.mpr ⟨fun _ ↦ false, Finset.mem_univ _, rfl⟩⟩
    have hfib_sum : ∑ y ∈ Y,
        (Finset.univ.filter fun ρ : Fin n → Bool ↦ (FOf ρ, (ρhatOf ρ).supp) = y).card = 2 ^ n := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (f := fun ρ : Fin n → Bool ↦ (FOf ρ, (ρhatOf ρ).supp))
        (s := Finset.univ) (t := Y) (fun ρ _ ↦ Finset.mem_image.mpr ⟨ρ, Finset.mem_univ _, rfl⟩)
      rw [← h1, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hfib_ex : ∃ y₀ ∈ Y,
        2 ^ n ≤ Y.card *
          (Finset.univ.filter fun ρ : Fin n → Bool ↦ (FOf ρ, (ρhatOf ρ).supp) = y₀).card := by
      by_contra hall
      push Not at hall
      have hsum_lt :
          (∑ y ∈ Y, (Finset.univ.filter fun ρ : Fin n → Bool ↦
            (FOf ρ, (ρhatOf ρ).supp) = y).card) * Y.card < Y.card * 2 ^ n := by
        have h1 : ∑ y ∈ Y, Y.card * (Finset.univ.filter fun ρ : Fin n → Bool ↦
            (FOf ρ, (ρhatOf ρ).supp) = y).card < ∑ _y ∈ Y, 2 ^ n :=
          Finset.sum_lt_sum_of_nonempty hY_ne fun y hy ↦ hall y hy
        rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_comm Y.card] at h1
        exact h1
      rw [hfib_sum, mul_comm] at hsum_lt
      exact lt_irrefl _ hsum_lt
    obtain ⟨⟨F₀, I₀⟩, hY₀_mem, hA₀_ge⟩ := hfib_ex
    let A₀ : Finset (Fin n → Bool) :=
      Finset.univ.filter fun ρ ↦ (FOf ρ, (ρhatOf ρ).supp) = (F₀, I₀)
    obtain ⟨ρ_star, _, hρ_star⟩ := Finset.mem_image.mp hY₀_mem
    have hF₀_eq : FOf ρ_star = F₀ := congrArg Prod.fst hρ_star
    have hI₀_eq : (ρhatOf ρ_star).supp = I₀ := congrArg Prod.snd hρ_star
    have hI₀_card : I₀.card = s := hI₀_eq ▸ hρhat_card ρ_star
    have hs_le_n : s ≤ n := by
      calc s = I₀.card := hI₀_card.symm
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ I₀
        _ = n := Fintype.card_fin n
    -- Project `A₀` onto `I₀ ≃ Fin s` to get `B₀ ⊆ (Fin s → Bool)` with `|B₀| ≥ 2^((1 - ε) * s)`.
    let eI : Fin s ≃ I₀ := (Fintype.equivFinOfCardEq (by simp [hI₀_card])).symm
    let proj : (Fin n → Bool) → (Fin s → Bool) := fun ρ j ↦ ρ (eI j).1
    let B₀ : Finset (Fin s → Bool) := A₀.image proj
    have hA₀_le_B₀ : A₀.card ≤ B₀.card * 2 ^ (n - s) := by
      have hsum := Finset.card_eq_sum_card_fiberwise (f := proj) (s := A₀) (t := B₀)
        (fun ρ hρ ↦ Finset.mem_image.mpr ⟨ρ, hρ, rfl⟩)
      rw [hsum]
      calc ∑ b ∈ B₀, (A₀.filter fun ρ ↦ proj ρ = b).card
          ≤ ∑ _b ∈ B₀, 2 ^ (n - s) := Finset.sum_le_sum fun b _ ↦ ?_
        _ = B₀.card * 2 ^ (n - s) := by simp
      let rest : (Fin n → Bool) → ((Finset.univ \ I₀ : Finset (Fin n)) → Bool) :=
        fun ρ i ↦ ρ i.1
      have hinj : Set.InjOn rest ((A₀.filter fun ρ ↦ proj ρ = b) : Set (Fin n → Bool)) := by
        intro ρ₁ hρ₁ ρ₂ hρ₂ hrest
        have hp1 : proj ρ₁ = b := (Finset.mem_filter.mp hρ₁).2
        have hp2 : proj ρ₂ = b := (Finset.mem_filter.mp hρ₂).2
        funext i
        by_cases hi : i ∈ I₀
        · let j : Fin s := eI.symm ⟨i, hi⟩
          have hj : (eI j).1 = i := congrArg Subtype.val (eI.apply_symm_apply ⟨i, hi⟩)
          have h1 := congrFun hp1 j
          have h2 := congrFun hp2 j
          simpa [proj, hj] using h1.trans h2.symm
        · exact congrFun hrest ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
      have hcard_rest : Fintype.card ((Finset.univ \ I₀ : Finset (Fin n)) → Bool) =
          2 ^ (n - s) := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
        have hsdiff : (Finset.univ \ I₀).card + I₀.card = (Finset.univ : Finset (Fin n)).card :=
          Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I₀)
        rw [Finset.card_univ, Fintype.card_fin, hI₀_card] at hsdiff
        congr 1
        omega
      calc (A₀.filter fun ρ ↦ proj ρ = b).card
          = ((A₀.filter fun ρ ↦ proj ρ = b).image rest).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card ((Finset.univ \ I₀ : Finset (Fin n)) → Bool) := Finset.card_le_univ _
        _ = 2 ^ (n - s) := hcard_rest
    have hB₀_card : (2 : ℝ) ^ ((1 - ε) * (s : ℝ)) ≤ (B₀.card : ℝ) := by
      have h2ns_pos : (0 : ℝ) < (2 : ℝ) ^ (n - s) := by positivity
      have h2r2_pos : (0 : ℝ) < (2 : ℝ) ^ ((r : ℝ) / 2) := by positivity
      have h1 : (2 : ℝ) ^ n ≤ (Y.card : ℝ) * ((B₀.card : ℝ) * (2 : ℝ) ^ (n - s)) := by
        have hnat : 2 ^ n ≤ Y.card * (B₀.card * 2 ^ (n - s)) :=
          hA₀_ge.trans (Nat.mul_le_mul_left Y.card hA₀_le_B₀)
        exact_mod_cast hnat
      have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ((r : ℝ) / 2) * ((B₀.card : ℝ) * (2 : ℝ) ^ (n - s)) :=
        h1.trans (mul_le_mul_of_nonneg_right hY_big.le (by positivity))
      have hmul_pos : (0 : ℝ) < (2 : ℝ) ^ ((r : ℝ) / 2) * (2 : ℝ) ^ (n - s) :=
        mul_pos h2r2_pos h2ns_pos
      rw [← mul_le_mul_iff_right₀ hmul_pos]
      have hexp : (2 : ℝ) ^ ((1 - ε) * (s : ℝ)) *
          ((2 : ℝ) ^ ((r : ℝ) / 2) * (2 : ℝ) ^ (n - s)) = (2 : ℝ) ^ n := by
        have hεs : ε * (s : ℝ) = (r : ℝ) / 2 := by
          dsimp [ε]
          have hs0 : (s : ℝ) ≠ 0 := by positivity
          field_simp [hs0]
        have hsub_cast : ((n - s : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) := Nat.cast_sub hs_le_n
        rw [← Real.rpow_natCast (2 : ℝ) (n - s), hsub_cast, ← Real.rpow_add (by norm_num),
          ← Real.rpow_add (by norm_num), ← Real.rpow_natCast (2 : ℝ) n]
        congr 1
        linarith
      rw [mul_comm ((2 : ℝ) ^ ((r : ℝ) / 2) * (2 : ℝ) ^ (n - s)) _, hexp]
      linarith [h2]
    -- Build the `l × s` column submatrix `M` of a basis of `F₀` restricted to `I₀`.
    let l := Module.finrank (ZMod p) F₀
    let B : Module.Basis (Fin l) (ZMod p) F₀ := Module.finBasisOfFinrankEq (ZMod p) F₀ rfl
    let M : Matrix (Fin l) (Fin s) (ZMod p) := Matrix.of fun a j ↦ (B a).1.coeff (eI j).1
    have hM_rank : r ≤ M.rank := by
      have hr0_F : r ≤ Module.finrank (ZMod p)
          ((F₀.map (LinEq.linearPart p n)).map (coordRestrictLin p I₀)) := by
        rw [← hF₀_eq, ← hI₀_eq]
        exact hF_rank ρ_star
      let eFun : (I₀ → ZMod p) ≃ₗ[ZMod p] (Fin s → ZMod p) :=
        LinearEquiv.funCongrLeft (ZMod p) (ZMod p) eI
      have hrange_eq :
          (((F₀.map (LinEq.linearPart p n)).map (coordRestrictLin p I₀)).map
            (eFun : (I₀ → ZMod p) →ₗ[ZMod p] (Fin s → ZMod p))) =
          LinearMap.range Mᵀ.mulVecLin := by
        ext v
        simp only [Submodule.mem_map, LinearMap.mem_range, Matrix.mulVecLin_apply]
        constructor
        · rintro ⟨_, ⟨_, ⟨e, heF₀, rfl⟩, rfl⟩, rfl⟩
          refine ⟨fun a ↦ B.repr ⟨e, heF₀⟩ a, funext fun j ↦ ?_⟩
          have hcomb : (⟨e, heF₀⟩ : F₀) = ∑ a : Fin l, B.repr ⟨e, heF₀⟩ a • B a :=
            (B.sum_repr ⟨e, heF₀⟩).symm
          have he_eq : e = ∑ a : Fin l, B.repr ⟨e, heF₀⟩ a • (B a).1 := by
            simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hcomb
          have he_coeff : e.coeff = ∑ a : Fin l, B.repr ⟨e, heF₀⟩ a • (B a).1.coeff := by
            have h := congrArg (LinEq.linearPart p n) he_eq
            simpa [map_sum, map_smul, LinEq.linearPart_apply] using h
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
            LinearEquiv.coe_coe, eFun, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
            coordRestrictLin_apply, LinEq.linearPart_apply]
          conv_rhs => rw [he_coeff]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
        · rintro ⟨y, rfl⟩
          let e : LinEq p n := ∑ a : Fin l, y a • (B a).1
          have heF₀ : e ∈ F₀ := Submodule.sum_mem _ fun a _ ↦ F₀.smul_mem _ (B a).2
          refine ⟨coordRestrictLin p I₀ (LinEq.linearPart p n e),
            ⟨LinEq.linearPart p n e, ⟨e, heF₀, rfl⟩, rfl⟩, ?_⟩
          funext j
          have he_coeff : e.coeff = ∑ a : Fin l, y a • (B a).1.coeff := by
            have h : LinEq.linearPart p n e = ∑ a : Fin l, y a • LinEq.linearPart p n (B a).1 := by
              simp [e, map_sum, map_smul]
            simpa [LinEq.linearPart_apply] using h
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
            LinearEquiv.coe_coe, eFun, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
            coordRestrictLin_apply, LinEq.linearPart_apply, he_coeff, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      have hdim_eq : Module.finrank (ZMod p)
          ((F₀.map (LinEq.linearPart p n)).map (coordRestrictLin p I₀)) = M.rank := by
        rw [← LinearEquiv.finrank_map_eq eFun, hrange_eq, ← Matrix.rank_transpose M, Matrix.rank]
      omega
    -- On `A₀`, `vOf ρ` determines `M *ᵥ boolVec p (proj ρ)`, so `|M(B₀)| ≤ |X| ≤ T.size`.
    have hMB_le_X : (B₀.image fun b ↦ M *ᵥ boolVec p b).card ≤ X.card := by
      have himg_eq : B₀.image (fun b ↦ M *ᵥ boolVec p b) =
          A₀.image (fun ρ ↦ M *ᵥ boolVec p (proj ρ)) := by
        ext z; simp [B₀]
      rw [himg_eq]
      have hle_A : (A₀.image fun ρ ↦ M *ᵥ boolVec p (proj ρ)).card ≤ (A₀.image vOf).card := by
        refine card_image_le_of_eq_imp A₀ (fun ρ ↦ M *ᵥ boolVec p (proj ρ)) vOf ?_
        intro ρ₁ hρ₁ ρ₂ hρ₂ hv
        have hF₁ : FOf ρ₁ = F₀ := congrArg Prod.fst (Finset.mem_filter.mp hρ₁).2
        have hI₁ : (ρhatOf ρ₁).supp = I₀ := congrArg Prod.snd (Finset.mem_filter.mp hρ₁).2
        have hI₂ : (ρhatOf ρ₂).supp = I₀ := congrArg Prod.snd (Finset.mem_filter.mp hρ₂).2
        have hrest_eq := (hclaim ρ₁ ρ₂ hv).2.2
        funext a
        have hBa : (B a).1 ∈ FOf ρ₁ := hF₁.symm ▸ (B a).2
        have heq_rhs := congrArg LinEq.rhs (hrest_eq (B a).1 hBa)
        simp only [LinEq.restrictLin_rhs] at heq_rhs
        have hsum_eq :
            (∑ i : Fin n, evalAssignTerm p ((B a).1.coeff i) (ρhatOf ρ₁ i)) =
            (∑ i : Fin n, evalAssignTerm p ((B a).1.coeff i) (ρhatOf ρ₂ i)) := by
          linear_combination -heq_rhs
        have hrewrite : ∀ (ρ : Fin n → Bool) (hI : (ρhatOf ρ).supp = I₀),
            (∑ i : Fin n, evalAssignTerm p ((B a).1.coeff i) (ρhatOf ρ i)) =
            (M *ᵥ boolVec p (proj ρ)) a := by
          intro ρ hI
          have hsub : (∑ i : Fin n, evalAssignTerm p ((B a).1.coeff i) (ρhatOf ρ i)) =
              ∑ i ∈ I₀, (B a).1.coeff i * boolVec p ρ i := by
            rw [← Finset.sum_subset (Finset.subset_univ I₀) (fun i _ hi ↦ by
              cases hρi : ρhatOf ρ i with
              | none => simp
              | some b =>
                have hmem : i ∈ I₀ := hI ▸ (PartialAssign.mem_supp_iff_exists _ i).mpr ⟨b, hρi⟩
                exact absurd hmem hi)]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            obtain ⟨b, hb⟩ := (PartialAssign.mem_supp_iff_exists (ρhatOf ρ) i).mp (hI ▸ hi)
            have hxb := ((PartialAssign.agrees_iff _ _).mp (hρhat_ag ρ)) i b hb
            simp [hb, boolVec_apply, hxb]
          rw [hsub]
          simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, proj, boolVec_apply]
          rw [← Finset.sum_coe_sort I₀ (fun i ↦ (B a).1.coeff i * boolToZMod p (ρ i))]
          exact (Fintype.sum_equiv eI _ _ (fun j ↦ rfl)).symm
        rw [← hrewrite ρ₁ hI₁, ← hrewrite ρ₂ hI₂, hsum_eq]
      exact hle_A.trans (Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ A₀)))
    -- Apply repaired Claim `\ref{imgLB}` (`card_image_matrix_bool_ge`).
    have himgLB := card_image_matrix_bool_ge M B₀ ε hB₀_card
    have hexp_le : (2 : ℝ) ^ ((r : ℝ) / 2) ≤ (2 : ℝ) ^ ((M.rank : ℝ) - ε * (s : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hεs : ε * (s : ℝ) = (r : ℝ) / 2 := by
        dsimp [ε]
        have hs0 : (s : ℝ) ≠ 0 := by positivity
        field_simp [hs0]
      have hM_rankR : (r : ℝ) ≤ (M.rank : ℝ) := by exact_mod_cast hM_rank
      linarith
    have hcard_le : ((B₀.image fun b ↦ M *ᵥ boolVec p b).card : ℝ) ≤ (T.size : ℝ) := by
      exact_mod_cast hMB_le_X.trans hX_le_size
    exact hexp_le.trans (himgLB.trans hcard_le)

/-- **Conditional superpolynomial corollary (`gacr.tex:1085`)**: Conjecture `\ref{robuConj}`
(`RobustnessConjecture p`) implies that for every degree `C : ℝ` and threshold `N`, there is an
instance `(A, b) ∈ ECC_{n, k, d}` with `n ≥ N` whose every `BinRegDags^(p)` refutation has size at
least `n ^ C`. -/
theorem binRegDag_superpolynomial_of_robustnessConjecture (p : ℕ) [Fact p.Prime]
    (hrob : RobustnessConjecture p) :
    ∀ (C : ℝ) (N : ℕ), ∃ n ≥ N, ∃ k d : ℕ, ∃ inst : ECCInstance p n k d,
      ∀ T : BinRegDag p n (systemFinset inst.mat inst.rhs),
        (n : ℝ) ^ C ≤ (T.size : ℝ) := by
  intro C N
  let C' : ℝ := max (2 * C / Real.log 2) 0
  obtain ⟨n, hn, k, d, s, r, inst, hsd, hr_log, hisrob⟩ :=
    (robustnessConjecture_iff p).mp hrob C' (max N 2)
  refine ⟨n, (le_max_left N 2).trans hn, k, d, inst, fun T ↦ ?_⟩
  have hlb := binRegDag_size_lower_bound inst hsd hisrob T
  have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hpow_le : (n : ℝ) ^ C ≤ (2 : ℝ) ^ ((r : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hC'_ge : 2 * C / Real.log 2 ≤ C' := le_max_left _ _
    have hmul1 : (2 * C / Real.log 2) * Real.log (n : ℝ) ≤ (r : ℝ) :=
      (mul_le_mul_of_nonneg_right hC'_ge hlogn_pos.le).trans hr_log
    have hmul2 := mul_le_mul_of_nonneg_left hmul1 (show (0 : ℝ) ≤ Real.log 2 / 2 by positivity)
    have hlhs : Real.log 2 / 2 * (2 * C / Real.log 2 * Real.log (n : ℝ)) =
        Real.log (n : ℝ) * C := by
      field_simp [hlog2_pos.ne']
    have hrhs : Real.log 2 / 2 * (r : ℝ) = Real.log 2 * ((r : ℝ) / 2) := by ring
    linarith
  exact hpow_le.trans hlb

/-! ### Non-degenerate intended-domain joint non-vacuity witnesses -/

/-- Explicit non-degenerate `ECCInstance 7 4 1 4` (`p = 7 ≥ 5`, `n = 4`, `k = 1`, `d = 4`) given by
the single equation `x_0 + x_1 + x_2 + x_3 = 5 (mod 7)`, which has code distance `4` and no
solution in `{0, 1}^4`. -/
def eccInstance_witness_seven : ECCInstance 7 4 1 4 where
  mat := Matrix.of fun _ _ ↦ (1 : ZMod 7)
  rhs := fun _ ↦ (5 : ZMod 7)
  minDist := by
    rw [hasMatrixMinDist_iff]
    intro y hy
    have hy0 : y 0 ≠ 0 := by
      intro h0
      exact hy (funext fun i ↦ by fin_cases i; exact h0)
    have hrow : y ᵥ* (Matrix.of fun (_ : Fin 1) (_ : Fin 4) ↦ (1 : ZMod 7)) =
        fun _ ↦ y 0 := by
      funext j
      simp [Matrix.vecMul, dotProduct]
    rw [hrow, hammingNorm]
    have hfilt : (Finset.univ.filter fun _ : Fin 4 ↦ y 0 ≠ 0) = Finset.univ := by
      ext j; simp [hy0]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  boolUnsat := by
    rw [boolSatSet_systemSpace_iff]
    rintro ⟨x, hx⟩
    have h0 := congrFun hx 0
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, Fin.sum_univ_four,
      boolVec_apply] at h0
    cases h00 : x 0 <;> cases h01 : x 1 <;> cases h02 : x 2 <;> cases h03 : x 3 <;>
      (simp only [h00, h01, h02, h03, boolToZMod_false, boolToZMod_true] at h0;
        exact absurd h0 (by decide))

/-- Joint non-vacuity witness on `eccInstance_witness_seven` (`p = 7 ≥ 5`, `n = 4`, `k = 1`,
`d = 4`, `s = 1`, `r = 1`): the hypotheses of Theorem `\ref{firstMain}` (`2 * s < d`, `IsRobust`,
and existence of a `BinRegDag` refutation) and Theorem `\ref{secondMain}` (`5 ≤ p` and
`ECCInstance`) are jointly inhabited on this non-degenerate intended-domain instance. -/
theorem binRegDag_witness_joint_nonvacuous :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    2 * 1 < 4 ∧
    IsRobust 7 eccInstance_witness_seven.mat eccInstance_witness_seven.rhs 1 1 ∧
    Nonempty (BinRegDag 7 4 (systemFinset eccInstance_witness_seven.mat
      eccInstance_witness_seven.rhs)) ∧
    Nonempty (LinTreeDelayer 7 4
      (systemSpace eccInstance_witness_seven.mat eccInstance_witness_seven.rhs :
        Set (LinEq 7 4))
      ⌊secondMainConst 7 * (4 : ℝ) ^ (1 / 5 : ℝ)⌋₊) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨by omega, ?_, ?_,
    exists_linTree_delayer_omega_d_pow_fifth (by decide : 5 ≤ 7) eccInstance_witness_seven⟩
  · rw [isRobust_iff]
    intro ρ G hcard _ _ hdep
    have hne : ρ.supp.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hne
    obtain ⟨e, heG, hci⟩ := (dependsOn_iff G ρ.supp).mp hdep i hi
    have hne_bot :
        (G.map (LinEq.linearPart 7 4)).map (coordRestrictLin 7 ρ.supp) ≠ ⊥ := by
      intro hbot
      have hmem : coordRestrictLin 7 ρ.supp (LinEq.linearPart 7 4 e) ∈
          (G.map (LinEq.linearPart 7 4)).map (coordRestrictLin 7 ρ.supp) :=
        Submodule.mem_map_of_mem (Submodule.mem_map_of_mem heG)
      rw [hbot, Submodule.mem_bot] at hmem
      exact hci (by simpa [coordRestrictLin_apply] using congrFun hmem ⟨i, hi⟩)
    exact Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hne_bot)
  · have hunsat : ¬ BoolSatSet (systemFinset eccInstance_witness_seven.mat
        eccInstance_witness_seven.rhs : Set (LinEq 7 4)) := by
      rw [← boolSatSet_span_iff, span_systemFinset]
      exact eccInstance_witness_seven.boolUnsat
    obtain ⟨T, _⟩ := exists_binRegDag_size_le _ hunsat
    exact ⟨T⟩

end Papers.arxiv_2202_08214
