module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svyatoslav Gryaznov, Pavel Pudlák, Navid
   Talebanfard, "Linear Branching Programs and Directional Affine Extractors", arXiv:2201.10997v1,
   https://arxiv.org/abs/2201.10997, DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.4. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2201_10997.AffineExtractor
public import Papers.arxiv_2201_10997.DepthExtension
public import Papers.arxiv_2201_10997.FullBP

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average-Case Lower Bounds for Strongly Read-Once Linear Branching Programs

This module formalizes Section 5 (Theorem 16, `mixedness.tex:501-503`; Claim 17,
`mixedness.tex:511-516`; and Corollary 18, `mixedness.tex:615-617`) and the Section 4 → Section 3
bridge (`IsDirectionalAffineDisperser.isAffineMixed`, `mixedness.tex:340`) from Gryaznov, Pudlák,
and Talebanfard, "Linear Branching Programs and Directional Affine Extractors"
(`arXiv:2201.10997v1`).

## Main declarations

- `IsDirectionalAffineDisperser.isAffineMixed`: every directional affine disperser for dimension
  `d` is `d`-affine mixed (Section 4 observation), together with worst-case lower bounds for
  `traceTripleFin`.
- `relDist`: relative Hamming distance between two Boolean functions `E → ZMod 2`.
- `wrongInputs_node_lower_bound`: Claim 17 (`mixedness.tex:511-516`), lower-bounding the number of
  wrong inputs passing through a depth-`(n - d)` node `v` with `k` incoming paths by
  `(k * 2 ^ d / 2) * (1 - Real.sqrt (ε + 1 / k))`.
- `IsDirectionalAffineExtractor.avgCase_lower_bound` and `avgCase_lower_bound_fin`: Theorem 16
  (`mixedness.tex:501-503`), proving `relDist f g ≥ (1 - Real.sqrt (2 * ε)) / 2` for every `g`
  computed by a strongly read-once linear BP of size at most `ε * 2 ^ (n - d - 1)`.
- `traceTripleFin_avgCase_lower_bound` and `traceTripleFin_avgCase_lower_bound_half`: Corollary 18
  (`mixedness.tex:615-617`), instantiating Theorem 16 with `traceTripleFin k`.
-/

public section

namespace Papers.arxiv_2201_10997

/-! ### Section 4 → Section 3 bridge: directional affine dispersers are affine mixed -/

section Bridge

/-- Every directional affine disperser for dimension `d` is `d`-affine mixed (Section 4). -/
theorem IsDirectionalAffineDisperser.isAffineMixed
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {d : ℕ} {f : E → ZMod 2} (hf : IsDirectionalAffineDisperser d f) :
    IsAffineMixed d f := by
  intro S hS hdim c hc
  have hc0 : c ≠ 0 := fun h ↦ hc (h ▸ S.direction.zero_mem)
  have hnc := hf c hc0 S hS hdim
  by_contra h
  push Not at h
  refine hnc ⟨0, fun x hx ↦ ?_⟩
  rw [directionalDeriv_apply, ← h x hx, CharTwo.add_self_eq_zero]

/-- The cubic trace function `traceTriple φ` is `(2 * finrank F + 1)`-affine mixed. -/
theorem traceTriple_isAffineMixed {E F : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Field F] [Finite F] [Algebra (ZMod 2) F] (φ : E ≃ₗ[ZMod 2] F) :
    IsAffineMixed (2 * Module.finrank (ZMod 2) F + 1) (traceTriple φ) :=
  (traceTriple_isDirectionalAffineDisperser φ).isAffineMixed

/-- The concrete cubic trace function `traceTripleFin k` is `(2 * k + 1)`-affine mixed. -/
theorem traceTripleFin_isAffineMixed (k : ℕ) [NeZero k] :
    IsAffineMixed (2 * k + 1) (traceTripleFin k) :=
  (traceTripleFin_isDirectionalAffineDisperser k).isAffineMixed

/-- Worst-case size lower bound for `traceTripleFin k`: any strongly read-once linear BP on
`Fin (3 * k) → ZMod 2` computing `traceTripleFin k` has at least `2 ^ (k - 1) - 1` vertices. -/
theorem traceTripleFin_worstCase_size_le (k : ℕ) [NeZero k] {V : Type*} [Fintype V]
    {P : LinearBP (Fin (3 * k) → ZMod 2) (ZMod 2) V}
    (hP : P.IsStronglyReadOnce) (hcomp : P.Computes (traceTripleFin k)) :
    2 ^ (k - 1) - 1 ≤ Fintype.card V := by
  have h := (traceTripleFin_isAffineMixed k).le_size_stronglyReadOnce_fin hP hcomp
  have heq : 3 * k - (2 * k + 1) = k - 1 := by omega
  rwa [heq] at h

end Bridge

/-! ### Relative Hamming distance -/

section RelDist

variable {E : Type*} [Fintype E]

/-- The relative Hamming distance `dist(f, g) = Pr_{x ∈ E}[f(x) ≠ g(x)]` between two Boolean
functions `f, g : E → ZMod 2`. -/
noncomputable def relDist (f g : E → ZMod 2) : ℝ :=
  ((Finset.univ.filter fun x : E ↦ f x ≠ g x).card : ℝ) / (Fintype.card E : ℝ)

/-- Definitional unfolding of `relDist`. -/
theorem relDist_def (f g : E → ZMod 2) :
    relDist f g = ((Finset.univ.filter fun x : E ↦ f x ≠ g x).card : ℝ) / (Fintype.card E : ℝ) :=
  by rfl

/-- `relDist` is nonnegative. -/
theorem relDist_nonneg (f g : E → ZMod 2) : 0 ≤ relDist f g := by
  rw [relDist_def]; positivity

/-- `relDist` is at most `1`. -/
theorem relDist_le_one (f g : E → ZMod 2) : relDist f g ≤ 1 := by
  rw [relDist_def]
  by_cases hc : Fintype.card E = 0
  · simp [hc]
  · have hpos : (0 : ℝ) < (Fintype.card E : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    rw [div_le_one hpos]
    exact_mod_cast (Finset.card_filter_le Finset.univ (fun x : E ↦ f x ≠ g x))

/-- `relDist` is symmetric. -/
theorem relDist_symm (f g : E → ZMod 2) : relDist f g = relDist g f := by
  simp only [relDist_def]
  have hfilt : (Finset.univ.filter fun x : E ↦ f x ≠ g x) =
      Finset.univ.filter fun x : E ↦ g x ≠ f x := by
    ext x; simp [ne_comm]
  rw [hfilt]

end RelDist

/-! ### Path partitioning at depth `m` and Claim 17 (`mixedness.tex:511-516`) -/

section AverageCaseCore

variable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]

private lemma zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem add_self_zmod2' (x : E) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x]
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_smul]

private theorem path_eq_of_follows_same_length {W : Type*} {Q : LinearBP E (ZMod 2) W}
    {u v₁ v₂ : W} (p₁ : Q.Path u v₁) (p₂ : Q.Path u v₂)
    {x : E} (hx₁ : p₁.Follows x) (hx₂ : p₂.Follows x) (hlen : p₁.length = p₂.length) :
    ∃ h : v₁ = v₂, h ▸ p₁ = p₂ := by
  induction p₁ with
  | nil u =>
    cases p₂ with
    | nil _ => exact ⟨rfl, rfl⟩
    | cons _ _ _ _ => simp at hlen
  | @cons u w₁ v₁ z₁ o₁ q₁ hl₁ b₁ hw₁ rest₁ ih =>
    cases p₂ with
    | nil _ => simp at hlen
    | @cons _ w₂ v₂ z₂ o₂ q₂ hl₂ b₂ hw₂ rest₂ =>
      injection hl₁.symm.trans hl₂ with hq hz ho
      subst hq; subst hz; subst ho
      rw [LinearBP.Path.follows_cons] at hx₁ hx₂
      have hb : b₁ = b₂ := hx₁.1.symm.trans hx₂.1
      subst hb
      have hw : w₁ = w₂ := hw₁.trans hw₂.symm
      subst hw
      have hrest_len : rest₁.length = rest₂.length := by simpa using hlen
      obtain ⟨hv, hp⟩ := ih rest₂ hx₁.2 hx₂.2 hrest_len
      subst hv
      exact ⟨rfl, by subst hp; rfl⟩

private theorem path_eq_of_bits {W : Type*} {Q : LinearBP E (ZMod 2) W}
    {u v₁ v₂ : W} (p₁ : Q.Path u v₁) (p₂ : Q.Path u v₂)
    (hbits : p₁.queryAnswers.map Prod.snd = p₂.queryAnswers.map Prod.snd) :
    ∃ h : v₁ = v₂, h ▸ p₁ = p₂ := by
  induction p₁ with
  | nil u =>
    cases p₂ with
    | nil _ => exact ⟨rfl, rfl⟩
    | cons _ _ _ _ => simp at hbits
  | @cons u w₁ v₁ z₁ o₁ q₁ hl₁ b₁ hw₁ rest₁ ih =>
    cases p₂ with
    | nil _ => simp at hbits
    | @cons _ w₂ v₂ z₂ o₂ q₂ hl₂ b₂ hw₂ rest₂ =>
      injection hl₁.symm.trans hl₂ with hq hz ho
      subst hq; subst hz; subst ho
      simp only [LinearBP.Path.queryAnswers_cons, List.map_cons, List.cons.injEq] at hbits
      rcases hbits with ⟨rfl, hrest⟩
      have hw : w₁ = w₂ := hw₁.trans hw₂.symm
      subst hw
      obtain ⟨hv, hp⟩ := ih rest₂ hrest
      subst hv
      exact ⟨rfl, by subst hp; rfl⟩

private theorem finite_path_to {W : Type*} {Q : LinearBP E (ZMod 2) W}
    (hw : Q.IsWeaklyReadOnce) (hfull : Q.IsFull) (v : W) :
    Finite (Q.Path Q.source v) := by
  let m := Module.finrank (ZMod 2) (Q.pre v)
  let toBits : Q.Path Q.source v → (Fin m → ZMod 2) := fun p i ↦
    have hlen : p.queryAnswers.length = m := by
      rw [LinearBP.Path.length_queryAnswers, hfull.path_length_eq_finrank_pre hw p]
    (p.queryAnswers[i.1]'(hlen.symm ▸ i.isLt)).2
  refine Finite.of_injective toBits fun p₁ p₂ heq ↦ ?_
  have hbits : p₁.queryAnswers.map Prod.snd = p₂.queryAnswers.map Prod.snd := by
    have hl₁ : p₁.queryAnswers.length = m := by
      rw [LinearBP.Path.length_queryAnswers, hfull.path_length_eq_finrank_pre hw p₁]
    have hl₂ : p₂.queryAnswers.length = m := by
      rw [LinearBP.Path.length_queryAnswers, hfull.path_length_eq_finrank_pre hw p₂]
    refine List.ext_getElem (by simp [hl₁, hl₂]) fun i hi₁ hi₂ ↦ ?_
    have him : i < m := by simpa [hl₁] using hi₁
    have h := congrFun heq ⟨i, him⟩
    simpa [toBits, List.getElem_map] using h
  obtain ⟨hv, hp⟩ := path_eq_of_bits p₁ p₂ hbits
  exact hp

private theorem exists_depth_path {W : Type*} {Q : LinearBP E (ZMod 2) W}
    (hw : Q.IsWeaklyReadOnce) (hfull : Q.IsFull) {m : ℕ}
    (hsink : ∀ v a, Q.label v = .sink a → m ≤ Module.finrank (ZMod 2) (Q.pre v))
    (x : E) :
    ∀ k ≤ m, ∃ (v : W) (p : Q.Path Q.source v), p.length = k ∧ p.Follows x := by
  intro k
  induction k with
  | zero => intro _; exact ⟨Q.source, .nil Q.source, LinearBP.Path.length_nil Q Q.source, by simp⟩
  | succ k ih =>
    intro hkm
    obtain ⟨v, p, hlen, hfol⟩ := ih (Nat.le_of_succ_le hkm)
    have hpre : Module.finrank (ZMod 2) (Q.pre v) = k := by
      rw [← hfull.path_length_eq_finrank_pre hw p, hlen]
    cases hlv : Q.label v with
    | sink a =>
      have hge := hsink v a hlv
      omega
    | query q z o =>
      let b : ZMod 2 := q x
      let w : W := if b = 0 then z else o
      refine ⟨w, p.append (.cons hlv b rfl (.nil w)), ?_, ?_⟩
      · rw [LinearBP.Path.length_append, LinearBP.Path.length_cons, LinearBP.Path.length_nil, hlen]
      · rw [LinearBP.Path.follows_append, LinearBP.Path.follows_cons]
        exact ⟨hfol, rfl, LinearBP.Path.follows_nil Q w x⟩

/-- Claim 17 (`mixedness.tex:511-516`): at a depth-`(n - d)` node `v` of an effectively strongly
read-once full linear BP `Q`, if `k` paths meet at `v` and `f` is a directional affine extractor
for dimension `d` with bias `ε ≥ 0`, then the number of wrong inputs passing through `v` is at
least `(k * 2 ^ d / 2) * (1 - Real.sqrt (ε + 1 / k))`. -/
theorem wrongInputs_node_lower_bound [Fintype E] {W : Type*} [Finite W]
    {Q : LinearBP E (ZMod 2) W}
    (heff : Q.IsEffectivelyStronglyReadOnce) (hfull : Q.IsFull)
    {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {f : E → ZMod 2}
    (hf : IsDirectionalAffineExtractor d ε f)
    {v : W} (hv_depth : Module.finrank (ZMod 2) (Q.pre v) + d = Module.finrank (ZMod 2) E)
    [Fintype (Q.Path Q.source v)] :
    let k : ℕ := Fintype.card (Q.Path Q.source v)
    let wrongCount : ℕ :=
      Nat.card {x : E // (∃ p : Q.Path Q.source v, p.Follows x) ∧ f x ≠ Q.eval x}
    ((k : ℝ) * (2 : ℝ) ^ d / 2) * (1 - Real.sqrt (ε + 1 / (k : ℝ))) ≤ (wrongCount : ℝ) := by
  classical
  have : Module.Finite (ZMod 2) E := Module.Finite.of_finite
  intro k wrongCount
  have hk_pos_nat : 0 < k := by
    obtain ⟨p₀⟩ := Q.nonempty_path_from_source v
    exact Fintype.card_pos_iff.mpr ⟨p₀⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos_nat
  -- Supporting subspace `V₀ = (Q.pre v).dualCoannihilator` of dimension `d`
  let V₀ : Submodule (ZMod 2) E := (Q.pre v).dualCoannihilator
  have hV₀_dim : Module.finrank (ZMod 2) V₀ = d := by
    have hsum := Subspace.finrank_add_finrank_dualCoannihilator_eq (K := ZMod 2) (V := E) (Q.pre v)
    change Module.finrank (ZMod 2) (Q.pre v).dualCoannihilator = d
    omega
  have hV₀_card : Fintype.card V₀ = 2 ^ d := by
    simpa [ZMod.card, hV₀_dim] using (Module.card_eq_pow_finrank (K := ZMod 2) (V := V₀))
  have hV₀_card_real : (Fintype.card V₀ : ℝ) = (2 : ℝ) ^ d := by
    rw [hV₀_card, Nat.cast_pow, Nat.cast_ofNat]
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  -- Effective canonical shift `a p` for each path `p : Q.Path Q.source v`
  let a : Q.Path Q.source v → E := fun p ↦ (heff.exists_effectiveCanonicalShift p).choose
  have ha_fol : ∀ p : Q.Path Q.source v, p.Follows (a p) :=
    fun p ↦ (heff.exists_effectiveCanonicalShift p).choose_spec.1
  have ha_post : ∀ p : Q.Path Q.source v, ∀ q ∈ Q.effectivePost v, q (a p) = 0 :=
    fun p ↦ (heff.exists_effectiveCanonicalShift p).choose_spec.2
  have hsupp_eq : ∀ p : Q.Path Q.source v, p.supportSpace = V₀ := by
    intro p; rw [LinearBP.Path.supportSpace_eq_dualCoannihilator, hfull v p]
  have hshift_fol : ∀ (p : Q.Path Q.source v) (x : V₀), p.Follows (x.1 + a p) := by
    intro p x
    rw [← LinearBP.Path.mem_affineSet, p.mem_affineSet_iff_add_mem_supportSpace (ha_fol p),
      add_assoc, add_self_zmod2', add_zero, hsupp_eq p]
    exact x.2
  have hshift_eval : ∀ (p : Q.Path Q.source v) (x : V₀),
      Q.eval (x.1 + a p) = Q.evalFrom v x.1 := by
    intro p x
    rw [p.eval_eq_evalFrom_of_follows (hshift_fol p x),
      LinearBP.evalFrom_add_of_effectivePost_eq_zero (ha_post p)]
  -- The map `(x, p) ↦ x.1 + a p` is injective on `V₀ × Q.Path Q.source v`
  have hinj : Function.Injective (fun xp : V₀ × Q.Path Q.source v ↦ xp.1.1 + a xp.2) := by
    rintro ⟨x₁, p₁⟩ ⟨x₂, p₂⟩ heq
    dsimp only at heq
    have hp : p₁ = p₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (LinearBP.Path.disjoint_affineSet_of_ne hne)
        (hshift_fol p₁ x₁) (heq ▸ hshift_fol p₂ x₂)
    subst hp
    have hx : x₁.1 = x₂.1 := add_right_cancel heq
    exact Prod.ext (Subtype.ext hx) rfl
  -- Directional extractor bound for distinct paths `p₁ ≠ p₂`
  have hcorr : ∀ p₁ p₂ : Q.Path Q.source v, p₁ ≠ p₂ →
      |∑ x : V₀, pmOne (f (x.1 + a p₁)) * pmOne (f (x.1 + a p₂))| ≤ ε * (2 : ℝ) ^ d := by
    intro p₁ p₂ hne
    have hdiff_ne : a p₁ + a p₂ ≠ 0 := by
      intro h0
      have ha_eq : a p₁ = a p₂ := by
        have h := congrArg (· + a p₂) h0
        simpa [add_assoc, add_self_zmod2'] using h
      exact Set.disjoint_left.mp (LinearBP.Path.disjoint_affineSet_of_ne hne)
        (ha_fol p₁) (ha_eq ▸ ha_fol p₂)
    let S : AffineSubspace (ZMod 2) E := AffineSubspace.mk' (a p₂) V₀
    have hSne : (S : Set E).Nonempty := ⟨a p₂, AffineSubspace.self_mem_mk' (a p₂) V₀⟩
    have hSdim : d ≤ Module.finrank (ZMod 2) S.direction := by
      rw [AffineSubspace.direction_mk', hV₀_dim]
    have hbias := hf (a p₁ + a p₂) hdiff_ne S hSne hSdim
    rw [biasOn_def, card_affineSubspace_eq_two_pow hSne, AffineSubspace.direction_mk', hV₀_dim,
      Nat.cast_pow, Nat.cast_ofNat, abs_div, abs_of_pos h2d_pos, div_le_iff₀ h2d_pos] at hbias
    have hsum_eq : ∑ x : V₀, pmOne (f (x.1 + a p₁)) * pmOne (f (x.1 + a p₂)) =
        ∑ y ∈ Finset.univ.filter (· ∈ S), pmOne (directionalDeriv (a p₁ + a p₂) f y) := by
      refine Finset.sum_bij (fun x _ ↦ x.1 + a p₂) ?_ ?_ ?_ ?_
      · intro x _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (by rw [AffineSubspace.direction_mk']; exact x.2)
          (AffineSubspace.self_mem_mk' (a p₂) V₀)
      · intro x₁ _ x₂ _ h
        ext
        exact add_right_cancel h
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hy
        have hy' : y + a p₂ ∈ V₀ := by
          rw [AffineSubspace.mem_mk', vsub_eq_sub] at hy
          have hsub : y - a p₂ = y + a p₂ := by
            rw [sub_eq_add_neg, add_right_inj]
            exact (eq_neg_of_add_eq_zero_left (add_self_zmod2' (a p₂))).symm
          rwa [← hsub]
        exact ⟨⟨y + a p₂, hy'⟩, Finset.mem_univ _, by simp [add_assoc, add_self_zmod2']⟩
      · intro x _
        have harg : (x.1 + a p₂) + (a p₁ + a p₂) = x.1 + a p₁ := by
          calc
            (x.1 + a p₂) + (a p₁ + a p₂) = x.1 + a p₁ + (a p₂ + a p₂) := by abel
            _ = x.1 + a p₁ := by rw [add_self_zmod2', add_zero]
        simp only [directionalDeriv_apply, harg, pmOne_add]
    rwa [hsum_eq]
  -- Define `m x = min (c0 x) (c1 x)` and total `M = ∑ x, m x`
  let c0 : V₀ → ℕ := fun x ↦ (Finset.univ.filter fun p : Q.Path Q.source v ↦ f (x.1 + a p) = 0).card
  let c1 : V₀ → ℕ := fun x ↦ (Finset.univ.filter fun p : Q.Path Q.source v ↦ f (x.1 + a p) = 1).card
  let mx : V₀ → ℕ := fun x ↦ min (c0 x) (c1 x)
  have hc01 : ∀ x : V₀, c0 x + c1 x = k := by
    intro x
    have hdisj : Disjoint
        (Finset.univ.filter fun p : Q.Path Q.source v ↦ f (x.1 + a p) = 0)
        (Finset.univ.filter fun p : Q.Path Q.source v ↦ f (x.1 + a p) = 1) := by
      rw [Finset.disjoint_filter]
      intro p _ h0 h1; rw [h0] at h1; exact zero_ne_one h1
    have hunion : (Finset.univ.filter fun p : Q.Path Q.source v ↦ f (x.1 + a p) = 0) ∪
        (Finset.univ.filter fun p : Q.Path Q.source v ↦ f (x.1 + a p) = 1) = Finset.univ := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact zmod2_cases (f (x.1 + a p))
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  -- Show `∑ x : V₀, mx x ≤ wrongCount`
  have hM_le_wrong : (∑ x : V₀, (mx x : ℝ)) ≤ (wrongCount : ℝ) := by
    suffices hnat : ∑ x : V₀, mx x ≤ wrongCount by exact_mod_cast hnat
    let S_wrong : Finset (V₀ × Q.Path Q.source v) :=
      Finset.univ.filter fun xp ↦ f (xp.1.1 + a xp.2) ≠ Q.eval (xp.1.1 + a xp.2)
    have hsub : S_wrong.image (fun xp ↦ xp.1.1 + a xp.2) ⊆
        Finset.univ.filter (fun x : E ↦
          (∃ p : Q.Path Q.source v, p.Follows x) ∧ f x ≠ Q.eval x) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨⟨x, p⟩, hmem, rfl⟩
      simp only [S_wrong, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, hshift_fol p x⟩, hmem⟩
    have hcard_img : S_wrong.card ≤ wrongCount := by
      have hwc : wrongCount = (Finset.univ.filter fun x : E ↦
          (∃ p : Q.Path Q.source v, p.Follows x) ∧ f x ≠ Q.eval x).card := by
        simp only [wrongCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [hwc, ← Finset.card_image_of_injective S_wrong hinj]
      exact Finset.card_le_card hsub
    have hsum_le : ∑ x : V₀, mx x ≤ S_wrong.card := by
      have hSw : S_wrong.card = ∑ x : V₀,
          (Finset.univ.filter fun p : Q.Path Q.source v ↦
            f (x.1 + a p) ≠ Q.eval (x.1 + a p)).card := by
        simp only [S_wrong, Finset.card_filter, Fintype.sum_prod_type]
      rw [hSw]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hconst : ∀ p : Q.Path Q.source v, Q.eval (x.1 + a p) = Q.evalFrom v x.1 :=
        fun p ↦ hshift_eval p x
      rcases zmod2_cases (Q.evalFrom v x.1) with hval | hval
      · have hfilt : (Finset.univ.filter fun p : Q.Path Q.source v ↦
            f (x.1 + a p) ≠ Q.eval (x.1 + a p)) =
            Finset.univ.filter fun p : Q.Path Q.source v ↦ f (x.1 + a p) = 1 := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hconst p, hval]
          rcases zmod2_cases (f (x.1 + a p)) with hb | hb <;> simp [hb]
        rw [hfilt]; exact Nat.min_le_right _ _
      · have hfilt : (Finset.univ.filter fun p : Q.Path Q.source v ↦
            f (x.1 + a p) ≠ Q.eval (x.1 + a p)) =
            Finset.univ.filter fun p : Q.Path Q.source v ↦ f (x.1 + a p) = 0 := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hconst p, hval]
          rcases zmod2_cases (f (x.1 + a p)) with hb | hb <;> simp [hb]
        rw [hfilt]; exact Nat.min_le_left _ _
    exact hsum_le.trans hcard_img
  -- Double counting `E_sum = ∑ x, ∑ p₁, ∑ p₂, [f(x + a p₁) ≠ f(x + a p₂)]`
  set M : ℝ := ∑ x : V₀, (mx x : ℝ)
  let E_sum : ℝ := ∑ x : V₀, ∑ p₁ : Q.Path Q.source v, ∑ p₂ : Q.Path Q.source v,
    if f (x.1 + a p₁) ≠ f (x.1 + a p₂) then (1 : ℝ) else 0
  have hE_upper : E_sum ≤ 2 * (k : ℝ) * M - 2 * M ^ 2 / (2 : ℝ) ^ d := by
    have hE_eq : E_sum = 2 * (k : ℝ) * M - 2 * ∑ x : V₀, (mx x : ℝ) ^ 2 := by
      have hinner : ∀ x : V₀,
          (∑ p₁ : Q.Path Q.source v, ∑ p₂ : Q.Path Q.source v,
            if f (x.1 + a p₁) ≠ f (x.1 + a p₂) then (1 : ℝ) else 0) =
          2 * (k : ℝ) * (mx x : ℝ) - 2 * (mx x : ℝ) ^ 2 := by
        intro x
        have hnat : (∑ p₁ : Q.Path Q.source v, ∑ p₂ : Q.Path Q.source v,
            if f (x.1 + a p₁) ≠ f (x.1 + a p₂) then (1 : ℕ) else 0) =
            2 * (c0 x * c1 x) := by
          have hpair : ∀ p₁ p₂ : Q.Path Q.source v,
              (if f (x.1 + a p₁) ≠ f (x.1 + a p₂) then (1 : ℕ) else 0) =
              (if f (x.1 + a p₁) = 0 ∧ f (x.1 + a p₂) = 1 then 1 else 0) +
              (if f (x.1 + a p₁) = 1 ∧ f (x.1 + a p₂) = 0 then 1 else 0) := by
            intro p₁ p₂
            rcases zmod2_cases (f (x.1 + a p₁)) with h1 | h1 <;>
              rcases zmod2_cases (f (x.1 + a p₂)) with h2 | h2 <;> simp [h1, h2]
          simp_rw [hpair, Finset.sum_add_distrib]
          have h01 : (∑ p₁ : Q.Path Q.source v, ∑ p₂ : Q.Path Q.source v,
              if f (x.1 + a p₁) = 0 ∧ f (x.1 + a p₂) = 1 then (1 : ℕ) else 0) = c0 x * c1 x := by
            simp only [c0, c1, Finset.card_filter]
            rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
            by_cases h1 : f (x.1 + a p₁) = 0 <;> by_cases h2 : f (x.1 + a p₂) = 1 <;> simp [h1, h2]
          have h10 : (∑ p₁ : Q.Path Q.source v, ∑ p₂ : Q.Path Q.source v,
              if f (x.1 + a p₁) = 1 ∧ f (x.1 + a p₂) = 0 then (1 : ℕ) else 0) = c1 x * c0 x := by
            simp only [c0, c1, Finset.card_filter]
            rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
            by_cases h1 : f (x.1 + a p₁) = 1 <;> by_cases h2 : f (x.1 + a p₂) = 0 <;> simp [h1, h2]
          rw [h01, h10]; ring
        have hreal : (∑ p₁ : Q.Path Q.source v, ∑ p₂ : Q.Path Q.source v,
            if f (x.1 + a p₁) ≠ f (x.1 + a p₂) then (1 : ℝ) else 0) =
            2 * ((c0 x : ℝ) * (c1 x : ℝ)) := by
          have hcast : ((∑ p₁ : Q.Path Q.source v, ∑ p₂ : Q.Path Q.source v,
              if f (x.1 + a p₁) ≠ f (x.1 + a p₂) then (1 : ℕ) else 0 : ℕ) : ℝ) =
              ∑ p₁ : Q.Path Q.source v, ∑ p₂ : Q.Path Q.source v,
                if f (x.1 + a p₁) ≠ f (x.1 + a p₂) then (1 : ℝ) else 0 := by
            push_cast; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
            split_ifs <;> simp
          rw [← hcast, hnat]; push_cast; ring
        rw [hreal]
        have hsum_k : (c0 x : ℝ) + (c1 x : ℝ) = (k : ℝ) := by exact_mod_cast hc01 x
        have hprod : (c0 x : ℝ) * (c1 x : ℝ) = (mx x : ℝ) * ((k : ℝ) - (mx x : ℝ)) := by
          dsimp only [mx]
          rcases le_total (c0 x) (c1 x) with hle | hle
          · rw [min_eq_left hle]; nlinarith
          · rw [min_eq_right hle]; nlinarith
        rw [hprod]; ring
      calc
        E_sum = ∑ x : V₀, (2 * (k : ℝ) * (mx x : ℝ) - 2 * (mx x : ℝ) ^ 2) :=
              Finset.sum_congr rfl fun x _ ↦ hinner x
        _ = 2 * (k : ℝ) * M - 2 * ∑ x : V₀, (mx x : ℝ) ^ 2 := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hcs : M ^ 2 ≤ (2 : ℝ) ^ d * ∑ x : V₀, (mx x : ℝ) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V₀)
        (fun _ ↦ (1 : ℝ)) (fun x ↦ (mx x : ℝ))
      simpa [M, hV₀_card_real] using h
    have hsq_ge : M ^ 2 / (2 : ℝ) ^ d ≤ ∑ x : V₀, (mx x : ℝ) ^ 2 :=
      (div_le_iff₀ h2d_pos).mpr (by linarith)
    have h2sq : 2 * M ^ 2 / (2 : ℝ) ^ d = 2 * (M ^ 2 / (2 : ℝ) ^ d) := by ring
    linarith
  have hE_lower : (k : ℝ) * ((k : ℝ) - 1) * (2 : ℝ) ^ d * (1 - ε) / 2 ≤ E_sum := by
    have hterm : ∀ (x : V₀) (p₁ p₂ : Q.Path Q.source v),
        (if f (x.1 + a p₁) ≠ f (x.1 + a p₂) then (1 : ℝ) else 0) =
          (1 - pmOne (f (x.1 + a p₁)) * pmOne (f (x.1 + a p₂))) / 2 := by
      intro x p₁ p₂
      rcases zmod2_cases (f (x.1 + a p₁)) with h1 | h1 <;>
        rcases zmod2_cases (f (x.1 + a p₂)) with h2 | h2 <;> simp [h1, h2]
    have hE_swap : E_sum = ∑ p₁ : Q.Path Q.source v, ∑ p₂ : Q.Path Q.source v,
        ∑ x : V₀, (1 - pmOne (f (x.1 + a p₁)) * pmOne (f (x.1 + a p₂))) / 2 := by
      calc
        E_sum = ∑ x : V₀, ∑ p₁ : Q.Path Q.source v, ∑ p₂ : Q.Path Q.source v,
            (1 - pmOne (f (x.1 + a p₁)) * pmOne (f (x.1 + a p₂))) / 2 := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun p₁ _ ↦
            Finset.sum_congr rfl fun p₂ _ ↦ hterm x p₁ p₂
        _ = ∑ p₁ : Q.Path Q.source v, ∑ x : V₀, ∑ p₂ : Q.Path Q.source v,
            (1 - pmOne (f (x.1 + a p₁)) * pmOne (f (x.1 + a p₂))) / 2 := Finset.sum_comm
        _ = ∑ p₁ : Q.Path Q.source v, ∑ p₂ : Q.Path Q.source v, ∑ x : V₀,
            (1 - pmOne (f (x.1 + a p₁)) * pmOne (f (x.1 + a p₂))) / 2 := by
          refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_comm
    rw [hE_swap]
    have hpair_ge : ∀ p₁ p₂ : Q.Path Q.source v,
        (if p₁ = p₂ then (0 : ℝ) else (2 : ℝ) ^ d * (1 - ε) / 2) ≤
        ∑ x : V₀, (1 - pmOne (f (x.1 + a p₁)) * pmOne (f (x.1 + a p₂))) / 2 := by
      intro p₁ p₂
      by_cases heq : p₁ = p₂
      · subst heq
        simp only [↓reduceIte, ← sq, pmOne_sq, sub_self, zero_div, Finset.sum_const_zero, le_refl]
      · simp only [heq, ↓reduceIte]
        have h1 : ∑ x : V₀, (1 - pmOne (f (x.1 + a p₁)) * pmOne (f (x.1 + a p₂))) / 2 =
            ((2 : ℝ) ^ d - ∑ x : V₀, pmOne (f (x.1 + a p₁)) * pmOne (f (x.1 + a p₂))) / 2 := by
          rw [show (∑ x : V₀, (1 - pmOne (f (x.1 + a p₁)) * pmOne (f (x.1 + a p₂))) / 2) =
              (∑ x : V₀, (1 - pmOne (f (x.1 + a p₁)) * pmOne (f (x.1 + a p₂)))) / 2 by
                simp only [div_eq_mul_inv, ← Finset.sum_mul]]
          rw [Finset.sum_sub_distrib]
          simp [hV₀_card_real]
        rw [h1]
        have hle := (abs_le.mp (hcorr p₁ p₂ heq)).2
        linarith
    calc
      (k : ℝ) * ((k : ℝ) - 1) * (2 : ℝ) ^ d * (1 - ε) / 2
          = ∑ p₁ : Q.Path Q.source v, ∑ p₂ : Q.Path Q.source v,
              if p₁ = p₂ then (0 : ℝ) else (2 : ℝ) ^ d * (1 - ε) / 2 := by
            have hinner : ∀ p₁ : Q.Path Q.source v,
                (∑ p₂ : Q.Path Q.source v,
                  if p₁ = p₂ then (0 : ℝ) else (2 : ℝ) ^ d * (1 - ε) / 2) =
                ((k : ℝ) - 1) * ((2 : ℝ) ^ d * (1 - ε) / 2) := by
              intro p₁
              have hadd := Finset.add_sum_erase (Finset.univ : Finset (Q.Path Q.source v))
                (fun p₂ ↦ if p₁ = p₂ then (0 : ℝ) else (2 : ℝ) ^ d * (1 - ε) / 2)
                (Finset.mem_univ p₁)
              simp only [↓reduceIte, zero_add] at hadd
              rw [← hadd]
              have hcongr : ∑ p₂ ∈ Finset.univ.erase p₁,
                    (if p₁ = p₂ then (0 : ℝ) else (2 : ℝ) ^ d * (1 - ε) / 2) =
                  ∑ _p₂ ∈ Finset.univ.erase p₁, ((2 : ℝ) ^ d * (1 - ε) / 2) := by
                refine Finset.sum_congr rfl fun p₂ hp₂ ↦ ?_
                simp [Ne.symm (Finset.ne_of_mem_erase hp₂)]
              rw [hcongr, Finset.sum_const, nsmul_eq_mul,
                Finset.card_erase_of_mem (Finset.mem_univ p₁),
                Finset.card_univ, Nat.cast_sub hk_pos_nat, Nat.cast_one]
            simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
      _ ≤ ∑ p₁ : Q.Path Q.source v, ∑ p₂ : Q.Path Q.source v,
            ∑ x : V₀, (1 - pmOne (f (x.1 + a p₁)) * pmOne (f (x.1 + a p₂))) / 2 :=
            Finset.sum_le_sum fun p₁ _ ↦ Finset.sum_le_sum fun p₂ _ ↦ hpair_ge p₁ p₂
  -- Combine upper and lower bounds on `E_sum` to lower-bound `M`
  have hcomb : (k : ℝ) * ((k : ℝ) - 1) * (2 : ℝ) ^ d * (1 - ε) / 2 ≤
      2 * (k : ℝ) * M - 2 * M ^ 2 / (2 : ℝ) ^ d := hE_lower.trans hE_upper
  have hsq_bound : (M - (k : ℝ) * (2 : ℝ) ^ d / 2) ^ 2 ≤
      ((k : ℝ) * (2 : ℝ) ^ d / 2) ^ 2 * (ε + 1 / (k : ℝ)) := by
    have hmul : (2 : ℝ) ^ d * ((k : ℝ) * ((k : ℝ) - 1) * (2 : ℝ) ^ d * (1 - ε) / 2) ≤
        (2 : ℝ) ^ d * (2 * (k : ℝ) * M - 2 * M ^ 2 / (2 : ℝ) ^ d) :=
      mul_le_mul_of_nonneg_left hcomb h2d_pos.le
    have hsimp : (2 : ℝ) ^ d * (2 * (k : ℝ) * M - 2 * M ^ 2 / (2 : ℝ) ^ d) =
        2 * (k : ℝ) * (2 : ℝ) ^ d * M - 2 * M ^ 2 := by
      field_simp
    rw [hsimp] at hmul
    have hnonneg : 0 ≤ ε * (k : ℝ) * ((2 : ℝ) ^ d) ^ 2 / 4 := by positivity
    have hdiv : ((k : ℝ) * (2 : ℝ) ^ d / 2) ^ 2 * (ε + 1 / (k : ℝ)) =
        (ε * (k : ℝ) ^ 2 + (k : ℝ)) * ((2 : ℝ) ^ d) ^ 2 / 4 := by
      field_simp
      ring
    rw [hdiv]
    nlinarith
  have hsqrt_le : (k : ℝ) * (2 : ℝ) ^ d / 2 - M ≤
      ((k : ℝ) * (2 : ℝ) ^ d / 2) * Real.sqrt (ε + 1 / (k : ℝ)) := by
    have hrad_nn : 0 ≤ ε + 1 / (k : ℝ) := by positivity
    have hcoeff_nn : 0 ≤ (k : ℝ) * (2 : ℝ) ^ d / 2 := by positivity
    have hrhs_sq : (((k : ℝ) * (2 : ℝ) ^ d / 2) * Real.sqrt (ε + 1 / (k : ℝ))) ^ 2 =
        ((k : ℝ) * (2 : ℝ) ^ d / 2) ^ 2 * (ε + 1 / (k : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt hrad_nn]
    have hle_sq : ((k : ℝ) * (2 : ℝ) ^ d / 2 - M) ^ 2 ≤
        (((k : ℝ) * (2 : ℝ) ^ d / 2) * Real.sqrt (ε + 1 / (k : ℝ))) ^ 2 := by
      rw [hrhs_sq]
      linarith [show ((k : ℝ) * (2 : ℝ) ^ d / 2 - M) ^ 2 =
        (M - (k : ℝ) * (2 : ℝ) ^ d / 2) ^ 2 by ring]
    have h2 : (k : ℝ) * (2 : ℝ) ^ d / 2 - M ≤
        |((k : ℝ) * (2 : ℝ) ^ d / 2) * Real.sqrt (ε + 1 / (k : ℝ))| := by
      have habs := sq_le_sq.mp hle_sq
      exact (le_abs_self _).trans habs
    rwa [abs_of_nonneg (mul_nonneg hcoeff_nn (Real.sqrt_nonneg _))] at h2
  linarith

/-- Theorem 16 (`mixedness.tex:501-503`): if `f : E → ZMod 2` is a directional affine extractor for
dimension `d` with bias `ε < 1 / 2`, then for every Boolean function `g : E → ZMod 2` computed by
a strongly read-once linear branching program `P` of size at most `ε * 2 ^ (n - d - 1)`, we have
`relDist f g ≥ (1 - Real.sqrt (2 * ε)) / 2`. -/
theorem IsDirectionalAffineExtractor.avgCase_lower_bound [Fintype E]
    {V : Type*} [Fintype V] {d : ℕ} {ε : ℝ} {f g : E → ZMod 2}
    (hf : IsDirectionalAffineExtractor d ε f) (hε_lt : ε < 1 / 2)
    {P : LinearBP E (ZMod 2) V} (hP : P.IsStronglyReadOnce) (hcomp : P.Computes g)
    (hsize : (Fintype.card V : ℝ) ≤
      ε * (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℤ) - (d : ℤ) - 1)) :
    (1 - Real.sqrt (2 * ε)) / 2 ≤ relDist f g := by
  classical
  have : Module.Finite (ZMod 2) E := Module.Finite.of_finite
  set n := Module.finrank (ZMod 2) E
  -- Deduce `0 < ε` and `d + 3 ≤ n` automatically from `1 ≤ card V ≤ ε * 2^(n - d - 1)` and `ε <
  -- 1/2`
  have hs_pos : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨P.source⟩)
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℤ) - (d : ℤ) - 1) :=
    zpow_pos (by norm_num) _
  have hε_pos : 0 < ε := by
    by_contra hle; push Not at hle
    have : ε * (2 : ℝ) ^ ((n : ℤ) - (d : ℤ) - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle h2pow_pos.le
    linarith
  have hd_lt_n : d + 2 < n := by
    by_contra hle; push Not at hle
    have hexp : (n : ℤ) - (d : ℤ) - 1 ≤ 1 := by omega
    have hpow_le : (2 : ℝ) ^ ((n : ℤ) - (d : ℤ) - 1) ≤ (2 : ℝ) ^ (1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) hexp
    rw [zpow_one] at hpow_le
    have : ε * (2 : ℝ) ^ ((n : ℤ) - (d : ℤ) - 1) < 1 := by nlinarith
    linarith
  set m : ℕ := n - d
  have hmd : m + d = n := by omega
  have hm_le : m ≤ n := by omega
  have h2s_le : 2 * (Fintype.card V : ℝ) ≤ ε * (2 : ℝ) ^ m := by
    have hpow : (2 : ℝ) ^ ((n : ℤ) - (d : ℤ) - 1) * 2 = (2 : ℝ) ^ m := by
      have hexp : (n : ℤ) - (d : ℤ) - 1 + 1 = (m : ℤ) := by omega
      rw [← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), hexp, zpow_natCast]
    nlinarith
  -- Step 1: Convert `P` to full `P₁ = P.toFull`, then extend shallow leaves to depth `m`
  let P₁ := P.toFull hP.isWeaklyReadOnce
  have hP₁_eff : P₁.IsEffectivelyStronglyReadOnce :=
    LinearBP.toFull_isEffectivelyStronglyReadOnce hP
  have hP₁_full : P₁.IsFull := LinearBP.toFull_isFull P hP.isWeaklyReadOnce
  let Q := P₁.extendToDepth m
  have hQ_eff : Q.IsEffectivelyStronglyReadOnce :=
    LinearBP.extendToDepth_isEffectivelyStronglyReadOnce hP₁_eff hm_le
  have hQ_full : Q.IsFull := LinearBP.extendToDepth_isFull hP₁_full m
  have hQ_sink : ∀ x a, Q.label x = .sink a → m ≤ Module.finrank (ZMod 2) (Q.pre x) :=
    fun _ _ h ↦ LinearBP.extendToDepth_sink_finrank_ge hm_le h
  have hQ_eval : ∀ x : E, Q.eval x = g x := fun x ↦ by
    rw [LinearBP.extendToDepth_eval, LinearBP.toFull_eval, hcomp x]
  -- Step 2: Consider the layer `A` of vertices of `Q` at depth `m`
  let A : Finset (LinearBP.ExtVert P₁ m) :=
    Finset.univ.filter fun v ↦ Module.finrank (ZMod 2) (Q.pre v) = m
  have hA_card : A.card ≤ 2 * Fintype.card V :=
    LinearBP.extendToDepth_depthLayer_card_le hP₁_eff.1 hP₁_full hm_le
      (fun B hB ↦ LinearBP.toFull_antichain_card_le P hP.isWeaklyReadOnce hB)
  -- Step 3: For each `v ∈ A`, let `k v` be the number of paths to `v`
  have hfinPath : ∀ v : LinearBP.ExtVert P₁ m, Finite (Q.Path Q.source v) :=
    fun v ↦ finite_path_to hQ_eff.1 hQ_full v
  let _ : ∀ v : LinearBP.ExtVert P₁ m, Fintype (Q.Path Q.source v) :=
    fun v ↦ @Fintype.ofFinite _ (hfinPath v)
  let kv : LinearBP.ExtVert P₁ m → ℕ := fun v ↦ Fintype.card (Q.Path Q.source v)
  -- Every input `x : E` passes through a unique `v ∈ A`
  have huniq_v : ∀ x : E, ∃! v : LinearBP.ExtVert P₁ m,
      v ∈ A ∧ ∃ p : Q.Path Q.source v, p.Follows x := by
    intro x
    obtain ⟨v, p, hlen, hfol⟩ := exists_depth_path hQ_eff.1 hQ_full hQ_sink x m le_rfl
    have hvA : v ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hQ_full.path_length_eq_finrank_pre hQ_eff.1 p, hlen]
    refine ⟨v, ⟨hvA, p, hfol⟩, ?_⟩
    rintro v' ⟨hv'A, p', hp'fol⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hv'A
    have hlen' : p'.length = m := by
      rw [hQ_full.path_length_eq_finrank_pre hQ_eff.1 p', hv'A]
    obtain ⟨heq, _⟩ := path_eq_of_follows_same_length p' p hp'fol hfol (hlen'.trans hlen.symm)
    exact heq
  -- Cardinality of `{x | x reaches v}` is `kv v * 2 ^ d`
  have hreach_card : ∀ v ∈ A,
      (Finset.univ.filter fun x : E ↦ ∃ p : Q.Path Q.source v, p.Follows x).card =
        kv v * 2 ^ d := by
    intro v hvA
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hvA
    have hbiUnion : (Finset.univ.filter fun x : E ↦ ∃ p : Q.Path Q.source v, p.Follows x) =
        (Finset.univ : Finset (Q.Path Q.source v)).biUnion
          (fun p ↦ Finset.univ.filter fun x : E ↦ p.Follows x) := by
      ext x; simp
    rw [hbiUnion, Finset.card_biUnion]
    · have hpath_card : ∀ p : Q.Path Q.source v,
          (Finset.univ.filter fun x : E ↦ p.Follows x).card = 2 ^ d := by
        intro p
        obtain ⟨b, hb_fol⟩ := hQ_eff.1.exists_follows p
        have hsub : (Finset.univ.filter fun x : E ↦ p.Follows x) =
            Finset.univ.filter (· ∈ p.affineSubspace b) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← SetLike.mem_coe, p.coe_affineSubspace hb_fol, LinearBP.Path.mem_affineSet]
        rw [hsub, card_affineSubspace_eq_two_pow ⟨b, by
          rw [p.coe_affineSubspace hb_fol]; exact hb_fol⟩,
          LinearBP.Path.direction_affineSubspace]
        have hdim := hQ_eff.1.finrank_supportSpace p
        have hplen := hQ_full.path_length_eq_finrank_pre hQ_eff.1 p
        rw [hvA] at hplen
        have hfd : Module.finrank (ZMod 2) p.supportSpace = d := by omega
        rw [hfd]
      simp_rw [hpath_card]
      simp [kv]
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro x _ h1 h2
      exact Set.disjoint_left.mp (LinearBP.Path.disjoint_affineSet_of_ne hne) h1 h2
  -- Total path count `∑ v ∈ A, kv v = 2 ^ m`
  have hsum_k_nat : ∑ v ∈ A, kv v = 2 ^ m := by
    have hpart : (Finset.univ : Finset E) =
        A.biUnion (fun v ↦ Finset.univ.filter fun x : E ↦ ∃ p : Q.Path Q.source v,
          p.Follows x) := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      obtain ⟨v, hv, _⟩ := huniq_v x
      exact ⟨v, hv.1, hv.2⟩
    have hdisj : (A : Set (LinearBP.ExtVert P₁ m)).PairwiseDisjoint
        (fun v ↦ Finset.univ.filter fun x : E ↦ ∃ p : Q.Path Q.source v, p.Follows x) := by
      intro v₁ hv₁ v₂ hv₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro x _ h1 h2
      obtain ⟨v, _, huniq⟩ := huniq_v x
      exact hne ((huniq v₁ ⟨hv₁, h1⟩).trans (huniq v₂ ⟨hv₂, h2⟩).symm)
    have hcardE : Fintype.card E = (∑ v ∈ A, kv v) * 2 ^ d := by
      rw [← Finset.card_univ, hpart, Finset.card_biUnion hdisj, Finset.sum_mul]
      exact Finset.sum_congr rfl fun v hv ↦ hreach_card v hv
    have hcardE2 : Fintype.card E = 2 ^ m * 2 ^ d := by
      have h1 : Fintype.card E = 2 ^ n := by
        simpa [ZMod.card, n] using (Module.card_eq_pow_finrank (K := ZMod 2) (V := E))
      rw [h1, ← pow_add, hmd]
    have hmul_eq : (∑ v ∈ A, kv v) * 2 ^ d = 2 ^ m * 2 ^ d := hcardE.symm.trans hcardE2
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul_eq
  have hsum_k : (∑ v ∈ A, (kv v : ℝ)) = (2 : ℝ) ^ m := by
    have h : ((∑ v ∈ A, kv v : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) := congrArg Nat.cast hsum_k_nat
    simpa using h
  -- Partition total wrong inputs over `v ∈ A`
  have hwrong_split :
      (Finset.univ.filter fun x : E ↦ f x ≠ g x).card =
        ∑ v ∈ A, (Finset.univ.filter fun x : E ↦
          (∃ p : Q.Path Q.source v, p.Follows x) ∧ f x ≠ Q.eval x).card := by
    have hpart : (Finset.univ.filter fun x : E ↦ f x ≠ g x) =
        A.biUnion (fun v ↦ Finset.univ.filter fun x : E ↦
          (∃ p : Q.Path Q.source v, p.Follows x) ∧ f x ≠ Q.eval x) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, hQ_eval x]
      constructor
      · intro hne
        obtain ⟨v, ⟨hvA, hp⟩, _⟩ := huniq_v x
        exact ⟨v, hvA, hp, hne⟩
      · rintro ⟨_, _, _, hne⟩; exact hne
    have hdisj : (A : Set (LinearBP.ExtVert P₁ m)).PairwiseDisjoint
        (fun v ↦ Finset.univ.filter fun x : E ↦
          (∃ p : Q.Path Q.source v, p.Follows x) ∧ f x ≠ Q.eval x) := by
      intro v₁ hv₁ v₂ hv₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro x _ h1 h2
      obtain ⟨v, _, huniq⟩ := huniq_v x
      exact hne ((huniq v₁ ⟨hv₁, h1.1⟩).trans (huniq v₂ ⟨hv₂, h2.1⟩).symm)
    rw [hpart, Finset.card_biUnion hdisj]
  -- Apply Claim 17 at every `v ∈ A` and sum
  have hsum_claim :
      ∑ v ∈ A, ((kv v : ℝ) * (2 : ℝ) ^ d / 2) * (1 - Real.sqrt (ε + 1 / (kv v : ℝ))) ≤
        ((Finset.univ.filter fun x : E ↦ f x ≠ g x).card : ℝ) := by
    rw [hwrong_split, Nat.cast_sum]
    refine Finset.sum_le_sum fun v hvA ↦ ?_
    have hv_dim : Module.finrank (ZMod 2) (Q.pre v) + d = n := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hvA
      omega
    have h := wrongInputs_node_lower_bound hQ_eff hQ_full hε_pos.le hf hv_dim
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using h
  -- Cauchy-Schwarz replacement for Jensen's inequality on `k * √(ε + 1 / k)`
  have hcs_sum : ∑ v ∈ A, (kv v : ℝ) * Real.sqrt (ε + 1 / (kv v : ℝ)) ≤
      (2 : ℝ) ^ m * Real.sqrt (ε + (A.card : ℝ) / (2 : ℝ) ^ m) := by
    have hrewrite : ∀ v ∈ A, (kv v : ℝ) * Real.sqrt (ε + 1 / (kv v : ℝ)) =
        Real.sqrt (kv v : ℝ) * Real.sqrt (ε * (kv v : ℝ) + 1) := by
      intro v _
      have hk_pos_v : 0 < kv v := by
        obtain ⟨p₀⟩ := Q.nonempty_path_from_source v
        exact Fintype.card_pos_iff.mpr ⟨p₀⟩
      have hk_r : (0 : ℝ) < (kv v : ℝ) := Nat.cast_pos.mpr hk_pos_v
      rw [← Real.sqrt_mul hk_r.le]
      have harg : (kv v : ℝ) * (ε * (kv v : ℝ) + 1) = (kv v : ℝ) ^ 2 * (ε + 1 / (kv v : ℝ)) := by
        field_simp
      rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk_r.le]
    rw [Finset.sum_congr rfl hrewrite]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq A
      (fun v ↦ Real.sqrt (kv v : ℝ)) (fun v ↦ Real.sqrt (ε * (kv v : ℝ) + 1))
    have h1 : ∑ v ∈ A, Real.sqrt (kv v : ℝ) ^ 2 = (2 : ℝ) ^ m := by
      calc
        ∑ v ∈ A, Real.sqrt (kv v : ℝ) ^ 2 = ∑ v ∈ A, (kv v : ℝ) :=
          Finset.sum_congr rfl fun v _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
        _ = (2 : ℝ) ^ m := hsum_k
    have h2 : ∑ v ∈ A, Real.sqrt (ε * (kv v : ℝ) + 1) ^ 2 =
        ε * (2 : ℝ) ^ m + (A.card : ℝ) := by
      calc
        ∑ v ∈ A, Real.sqrt (ε * (kv v : ℝ) + 1) ^ 2 =
            ∑ v ∈ A, (ε * (kv v : ℝ) + 1) :=
          Finset.sum_congr rfl fun v _ ↦ Real.sq_sqrt (by positivity)
        _ = ε * ∑ v ∈ A, (kv v : ℝ) + (A.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
        _ = ε * (2 : ℝ) ^ m + (A.card : ℝ) := by rw [hsum_k]
    rw [h1, h2] at hsq
    have hrhs_sq : ((2 : ℝ) ^ m * Real.sqrt (ε + (A.card : ℝ) / (2 : ℝ) ^ m)) ^ 2 =
        (2 : ℝ) ^ m * (ε * (2 : ℝ) ^ m + (A.card : ℝ)) := by
      have hrad : 0 ≤ ε + (A.card : ℝ) / (2 : ℝ) ^ m := by positivity
      rw [mul_pow, Real.sq_sqrt hrad]
      have h2m_ne : ((2 : ℝ) ^ m) ≠ 0 := by positivity
      field_simp
    rw [← hrhs_sq] at hsq
    have hnn1 : 0 ≤ ∑ v ∈ A, Real.sqrt (kv v : ℝ) * Real.sqrt (ε * (kv v : ℝ) + 1) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hnn2 : 0 ≤ (2 : ℝ) ^ m * Real.sqrt (ε + (A.card : ℝ) / (2 : ℝ) ^ m) := by positivity
    nlinarith
  -- Bound `ε + |A| / 2^m ≤ 2 * ε`
  have hrad_le : ε + (A.card : ℝ) / (2 : ℝ) ^ m ≤ 2 * ε := by
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hA_real : (A.card : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by exact_mod_cast hA_card
    have hdiv : (A.card : ℝ) / (2 : ℝ) ^ m ≤ ε :=
      (div_le_iff₀ h2m_pos).mpr (hA_real.trans h2s_le)
    linarith
  have hsqrt_mono : Real.sqrt (ε + (A.card : ℝ) / (2 : ℝ) ^ m) ≤ Real.sqrt (2 * ε) :=
    Real.sqrt_le_sqrt hrad_le
  -- Put everything together and divide by `|E| = 2^n = 2^m * 2^d`
  have h2n_eq : (Fintype.card E : ℝ) = (2 : ℝ) ^ m * (2 : ℝ) ^ d := by
    have h1 : Fintype.card E = 2 ^ n := by
      simpa [ZMod.card, n] using (Module.card_eq_pow_finrank (K := ZMod 2) (V := E))
    rw [h1, ← hmd, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hcardE_pos : (0 : ℝ) < (Fintype.card E : ℝ) := by rw [h2n_eq]; positivity
  have htotal : (1 - Real.sqrt (2 * ε)) / 2 * (Fintype.card E : ℝ) ≤
      ((Finset.univ.filter fun x : E ↦ f x ≠ g x).card : ℝ) := by
    have hsum_expand :
        ∑ v ∈ A, ((kv v : ℝ) * (2 : ℝ) ^ d / 2) * (1 - Real.sqrt (ε + 1 / (kv v : ℝ))) =
          ((2 : ℝ) ^ d / 2) * ((2 : ℝ) ^ m -
            ∑ v ∈ A, (kv v : ℝ) * Real.sqrt (ε + 1 / (kv v : ℝ))) := by
      have h1 : ∀ v ∈ A, ((kv v : ℝ) * (2 : ℝ) ^ d / 2) * (1 - Real.sqrt (ε + 1 / (kv v : ℝ))) =
          ((2 : ℝ) ^ d / 2) * ((kv v : ℝ) - (kv v : ℝ) * Real.sqrt (ε + 1 / (kv v : ℝ))) := by
        intro v _; ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_k]
    rw [hsum_expand] at hsum_claim
    have hstep1 : ((2 : ℝ) ^ d / 2) * ((2 : ℝ) ^ m * (1 - Real.sqrt (2 * ε))) ≤
        ((2 : ℝ) ^ d / 2) * ((2 : ℝ) ^ m -
          ∑ v ∈ A, (kv v : ℝ) * Real.sqrt (ε + 1 / (kv v : ℝ))) := by
      have hinner : (2 : ℝ) ^ m * Real.sqrt (ε + (A.card : ℝ) / (2 : ℝ) ^ m) ≤
          (2 : ℝ) ^ m * Real.sqrt (2 * ε) :=
        mul_le_mul_of_nonneg_left hsqrt_mono h2m_pos.le
      nlinarith
    have hstep2 : (1 - Real.sqrt (2 * ε)) / 2 * (Fintype.card E : ℝ) =
        ((2 : ℝ) ^ d / 2) * ((2 : ℝ) ^ m * (1 - Real.sqrt (2 * ε))) := by
      rw [h2n_eq]; ring
    linarith
  rw [relDist_def, le_div_iff₀ hcardE_pos]
  exact htotal

/-- Concrete specialization of Theorem 16 (`mixedness.tex:501-503`) to `E = Fin n → ZMod 2`. -/
theorem IsDirectionalAffineExtractor.avgCase_lower_bound_fin
    {n d : ℕ} {V : Type*} [Fintype V] {ε : ℝ} {f g : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsDirectionalAffineExtractor d ε f) (hε_lt : ε < 1 / 2)
    {P : LinearBP (Fin n → ZMod 2) (ZMod 2) V}
    (hP : P.IsStronglyReadOnce) (hcomp : P.Computes g)
    (hsize : (Fintype.card V : ℝ) ≤ ε * (2 : ℝ) ^ ((n : ℤ) - (d : ℤ) - 1)) :
    (1 - Real.sqrt (2 * ε)) / 2 ≤ relDist f g := by
  have h := hf.avgCase_lower_bound hε_lt hP hcomp
  rw [Module.finrank_fin_fun] at h
  exact h hsize

end AverageCaseCore

/-! ### Section 5 Corollary: Average-case hardness for `traceTripleFin` -/

section CubicCorollary

/-- Quantitative Section 5 Corollary: for `f = traceTripleFin k` on `3 * k` variables and any
integer `c ≥ 2`, every Boolean function `g` computed by a strongly read-once linear BP of size at
most `2 ^ (k - 2 * c - 1)` satisfies `relDist (traceTripleFin k) g ≥ (1 - √(2 ^ (1 - c))) / 2`. -/
theorem traceTripleFin_avgCase_lower_bound (k : ℕ) [NeZero k] {c : ℕ} (hc : 2 ≤ c)
    {V : Type*} [Fintype V] {g : (Fin (3 * k) → ZMod 2) → ZMod 2}
    {P : LinearBP (Fin (3 * k) → ZMod 2) (ZMod 2) V}
    (hP : P.IsStronglyReadOnce) (hcomp : P.Computes g)
    (hsize : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((k : ℤ) - 2 * (c : ℤ) - 1)) :
    (1 - Real.sqrt ((2 : ℝ) ^ (1 - (c : ℤ)))) / 2 ≤ relDist (traceTripleFin k) g := by
  have hf := traceTripleFin_isDirectionalAffineExtractor k c
  have hε_lt : (2 : ℝ) ^ (-(c : ℤ)) < 1 / 2 := by
    have h1 : (2 : ℝ) ^ (-(c : ℤ)) ≤ (2 : ℝ) ^ (-(2 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at h1 ⊢
    linarith
  have hsize' : (Fintype.card V : ℝ) ≤
      (2 : ℝ) ^ (-(c : ℤ)) * (2 : ℝ) ^ (((3 * k : ℕ) : ℤ) - ((2 * k + c : ℕ) : ℤ) - 1) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : -(c : ℤ) + (((3 * k : ℕ) : ℤ) - ((2 * k + c : ℕ) : ℤ) - 1) =
        (k : ℤ) - 2 * (c : ℤ) - 1 := by push_cast; omega
    rwa [hexp]
  have hbound := hf.avgCase_lower_bound_fin hε_lt hP hcomp hsize'
  have h2e : 2 * (2 : ℝ) ^ (-(c : ℤ)) = (2 : ℝ) ^ (1 - (c : ℤ)) := by
    calc
      (2 : ℝ) * (2 : ℝ) ^ (-(c : ℤ)) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-(c : ℤ)) := by norm_num
      _ = (2 : ℝ) ^ ((1 : ℤ) + -(c : ℤ)) := (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) _ _).symm
      _ = (2 : ℝ) ^ (1 - (c : ℤ)) := by rw [sub_eq_add_neg]
  rwa [h2e] at hbound

/-- Simplified exponential error form of the Section 5 Corollary: for `c ≥ 2` and strongly
read-once linear BPs of size at most `2 ^ (k - 2 * c - 1)`,
`relDist (traceTripleFin k) g ≥ 1 / 2 - 2 ^ (-(c / 2))`. -/
theorem traceTripleFin_avgCase_lower_bound_half (k : ℕ) [NeZero k] {c : ℕ} (hc : 2 ≤ c)
    {V : Type*} [Fintype V] {g : (Fin (3 * k) → ZMod 2) → ZMod 2}
    {P : LinearBP (Fin (3 * k) → ZMod 2) (ZMod 2) V}
    (hP : P.IsStronglyReadOnce) (hcomp : P.Computes g)
    (hsize : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((k : ℤ) - 2 * (c : ℤ) - 1)) :
    1 / 2 - (2 : ℝ) ^ (-((c / 2 : ℕ) : ℤ)) ≤ relDist (traceTripleFin k) g := by
  have h := traceTripleFin_avgCase_lower_bound k hc hP hcomp hsize
  have hsqrt : Real.sqrt ((2 : ℝ) ^ (1 - (c : ℤ))) ≤ 2 * (2 : ℝ) ^ (-((c / 2 : ℕ) : ℤ)) := by
    have hrhs_nn : 0 ≤ 2 * (2 : ℝ) ^ (-((c / 2 : ℕ) : ℤ)) :=
      mul_nonneg (by norm_num) (zpow_nonneg (by norm_num) _)
    rw [Real.sqrt_le_iff]
    refine ⟨hrhs_nn, ?_⟩
    have hsq : (2 * (2 : ℝ) ^ (-((c / 2 : ℕ) : ℤ))) ^ 2 =
        (2 : ℝ) ^ ((2 : ℤ) - 2 * ((c / 2 : ℕ) : ℤ)) := by
      rw [mul_pow, ← zpow_natCast ((2 : ℝ) ^ _) 2, ← zpow_mul,
        show (2 : ℝ) ^ 2 = (2 : ℝ) ^ (2 : ℤ) by norm_num,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; push_cast; omega
    rw [hsq]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  linarith

/-- Non-vacuity witness showing that the hypotheses of `traceTripleFin_avgCase_lower_bound` are
jointly inhabited by a concrete 3-vertex strongly read-once linear BP on `3 * 7 = 21` variables
computing the non-constant coordinate function `x ↦ x 0`. -/
theorem traceTripleFin_avgCase_nonvacuous :
    ∃ (P : LinearBP (Fin (3 * 7) → ZMod 2) (ZMod 2) (Fin 3)),
      P.IsStronglyReadOnce ∧
      P.Computes (fun x ↦ x 0) ∧
      (Fintype.card (Fin 3) : ℝ) ≤ (2 : ℝ) ^ ((7 : ℤ) - 2 * (2 : ℤ) - 1) ∧
      (1 - Real.sqrt ((2 : ℝ) ^ (1 - (2 : ℤ)))) / 2 ≤
        relDist (traceTripleFin 7) (fun x ↦ x 0) := by
  let q₀ : Module.Dual (ZMod 2) (Fin (3 * 7) → ZMod 2) := LinearMap.proj 0
  let lbl : Fin 3 → NodeKind (Fin (3 * 7) → ZMod 2) (Fin 3) (ZMod 2)
    | 0 => .query q₀ 1 2
    | 1 => .sink 0
    | 2 => .sink 1
  have hlt : ∀ {u v : Fin 3}, HasEdge lbl u v → u.1 < v.1 := by
    rintro u v ⟨q, z, o, hl, hmem⟩
    fin_cases u <;> simp only [lbl] at hl <;> cases hl
    rcases hmem with rfl | rfl <;> decide
  have htr : ∀ {u v : Fin 3}, Relation.TransGen (HasEdge lbl) u v → u.1 < v.1 := fun h ↦ by
    induction h with
    | single he => exact hlt he
    | tail _ he ih => exact ih.trans (hlt he)
  let P : LinearBP (Fin (3 * 7) → ZMod 2) (ZMod 2) (Fin 3) :=
    { source := 0
      label := lbl
      acyclic := fun v hv ↦ Nat.lt_irrefl _ (htr hv)
      reachable := fun v ↦ by
        fin_cases v
        · exact .refl
        · exact .single ⟨q₀, 1, 2, rfl, Or.inl rfl⟩
        · exact .single ⟨q₀, 1, 2, rfl, Or.inr rfl⟩ }
  have hP : P.IsStronglyReadOnce := by
    rw [LinearBP.isStronglyReadOnce_iff_ne_zero_and_disjoint]
    refine ⟨fun v q z o hl hq ↦ ?_, fun v ↦ ?_⟩
    · fin_cases v <;> simp only [P, lbl] at hl <;> cases hl
      have h1 := LinearMap.congr_fun hq (Pi.single 0 1)
      simp [q₀] at h1
    · fin_cases v
      · change P.pre 0 ⊓ P.post 0 = ⊥
        have hpre : P.pre 0 = ⊥ := by
          rw [eq_bot_iff]; exact Submodule.span_le.mpr fun _ ⟨u, _, _, _, hu0⟩ ↦ by
            have := htr hu0; exact absurd this (Nat.not_lt_zero _)
        rw [hpre, bot_inf_eq]
      · change P.pre 1 ⊓ P.post 1 = ⊥
        have hpost : P.post 1 = ⊥ := by
          rw [eq_bot_iff]; exact Submodule.span_le.mpr fun _ ⟨u, _, _, hl, h1u⟩ ↦ by
            rcases Relation.ReflTransGen.cases_head h1u with rfl | ⟨w, hw, _⟩
            · simp [P, lbl] at hl
            · obtain ⟨_, _, _, hw', _⟩ := hw; simp [P, lbl] at hw'
        rw [hpost, inf_bot_eq]
      · change P.pre 2 ⊓ P.post 2 = ⊥
        have hpost : P.post 2 = ⊥ := by
          rw [eq_bot_iff]; exact Submodule.span_le.mpr fun _ ⟨u, _, _, hl, h2u⟩ ↦ by
            rcases Relation.ReflTransGen.cases_head h2u with rfl | ⟨w, hw, _⟩
            · simp [P, lbl] at hl
            · obtain ⟨_, _, _, hw', _⟩ := hw; simp [P, lbl] at hw'
        rw [hpost, inf_bot_eq]
  have hcomp : P.Computes (fun x ↦ x 0) := fun x ↦ by
    have hl0 : P.label 0 = .query q₀ 1 2 := rfl
    have hl1 : P.label 1 = .sink 0 := rfl
    have hl2 : P.label 2 = .sink 1 := rfl
    rw [LinearBP.eval_def, show P.source = 0 from rfl, LinearBP.evalFrom_query P hl0]
    split_ifs with hq
    · rw [LinearBP.evalFrom_sink P hl1]; exact hq.symm
    · rw [LinearBP.evalFrom_sink P hl2]
      exact ((zmod2_cases (x 0)).resolve_left hq).symm
  have hsize : (Fintype.card (Fin 3) : ℝ) ≤ (2 : ℝ) ^ ((7 : ℤ) - 2 * (2 : ℤ) - 1) := by norm_num
  exact ⟨P, hP, hcomp, hsize,
    traceTripleFin_avgCase_lower_bound 7 (c := 2) (by decide) hP hcomp hsize⟩

end CubicCorollary

attribute [nolint defsWithUnderscore] relDist

end Papers.arxiv_2201_10997
