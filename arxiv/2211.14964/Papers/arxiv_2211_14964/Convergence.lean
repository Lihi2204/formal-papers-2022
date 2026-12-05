module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriaan de Clercq, "The Daniell Integral:
   Integration without measure", arXiv:2211.14964v1, https://arxiv.org/abs/2211.14964. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2211_14964.Extension

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Data.EReal.Operations

/-!
# Section 3.2 (Part 2): Fatou's Lemma, Dominated Convergence, Approximation, and `T₂`

This module formalizes the second half of Section 3.2 of Adriaan de Clercq, *The Daniell Integral:
Integration without measure* (`arXiv:2211.14964v1`), under standard Lean axioms:

* Countable infima (`iInf_mem_integrableClass_of_nonneg`), Fatou's Lemma
  (`daniellIntegral_liminf_le`), Dominated Convergence (`daniellIntegral_tendsto_of_dominated`),
  and `T₀`-approximation (`mem_integrableClass_iff_forall_approx`).
* Null functions (`IsNullFn`, `IsNullFn.mono`), the class `T₂` (`seqDecClass`,
  `exists_seqIncClass_ne_top_dec_of_mem_seqDecClass`), and the Characterisation Theorem
  (`exists_seqDecClass_sub_null_of_mem`, `mem_integrableClass_iff_seqDecClass_sub_null`,
  `exists_seqDecClass_fnSub_of_le_ne_top`, `exists_counterexample_thm_char`).

## Source correspondence & formalization notes

* `Amalgamation.tex` (`arXiv:2211.14964v1`, lines 1350–1572):
  `\label{lemma:inf_int}`, `\label{thm:Fatou}`, `\label{thm:dom}`, `\label{thm:approximation}`,
  `\label{prop:null}`, `\label{def:T2}`, `\label{prop:T2}`, `\label{thm:char}`.
* Errata (`README.md#formalization-notes`): `\label{thm:char}` holds outside `{y = ⊤}` in
  general and everywhere under a finite-top `T₁` bound (`exists_counterexample_thm_char`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_14964

open Filter Set
open scoped Topology

private theorem coe_toReal_of_fnAbs_ne_top {X : Type*} {x : X → EReal} {t : X}
    (h : fnAbs x t ≠ ⊤) : ((x t).toReal : EReal) = x t :=
  EReal.coe_toReal (fun ht ↦ h (by simp [ht])) (fun hb ↦ h (by simp [hb]))

private theorem erealAdd_eq_top_of_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥)
    (ht : a = ⊤ ∨ b = ⊤) : erealAdd a b = ⊤ := by
  rw [erealAdd_eq_add_of_ne_bot ha hb]
  rcases ht with rfl | rfl
  · exact EReal.top_add_of_ne_bot hb
  · rw [add_comm]; exact EReal.top_add_of_ne_bot ha

/-! ### Fatou's Lemma, Dominated Convergence, and Approximation (3.18–3.21) -/

section ConvergenceAndApproximation

variable {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}

/-- Countable infima of nonnegative functions in `ℒ` remain in `ℒ`. -/
theorem iInf_mem_integrableClass_of_nonneg (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) (u : ℕ → integrableClass I) (hu : ∀ n, 0 ≤ (u n).1) :
    (⨅ n, (u n).1) ∈ integrableClass I := by
  have hℒ := isExtendedVectorLattice_integrableClass hT₀ hI
  have hS : ∀ n : ℕ, (Finset.Iic n).Nonempty := fun n ↦ ⟨0, by simp⟩
  let φ : ℕ → integrableClass I := fun n ↦
    ⟨(Finset.Iic n).inf' (hS n) (fun k ↦ (u k).1),
      hℒ.finsetInf'_mem (hS n) fun k _ ↦ (u k).2⟩
  have hanti : Antitone fun n ↦ (φ n).1 := fun m n hmn t ↦
    Finset.inf'_mono (fun k ↦ (u k).1) (Finset.Iic_subset_Iic.mpr hmn) (hS m) t
  have h0 : ∀ n, 0 ≤ (φ n).1 := fun n t ↦ by
    simp only [φ, Finset.inf'_apply]
    exact (Finset.le_inf'_iff (hS n) _).mpr fun k _ ↦ hu k t
  have heq : (⨅ n, (φ n).1) = ⨅ n, (u n).1 := by
    refine le_antisymm (le_iInf fun k ↦ (iInf_le (fun n ↦ (φ n).1) k).trans fun t ↦ ?_)
      (le_iInf fun n t ↦ ?_)
    · simp only [φ, Finset.inf'_apply]
      exact Finset.inf'_le (fun j ↦ (u j).1 t) (by simp)
    · simp only [iInf_apply, φ, Finset.inf'_apply]
      exact (Finset.le_inf'_iff (hS n) _).mpr fun k _ ↦ iInf_le (fun j ↦ (u j).1 t) k
  have hbdd : BddBelow (range fun n ↦ daniellIntegral I (φ n)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact daniellIntegral_nonneg hT₀ hI (φ n) (h0 n)⟩
  exact (daniellIntegral_tendsto_of_dec hT₀ hI φ
    (tendstoDec_iff_iInf_eq.mpr ⟨hanti, heq⟩) hbdd).1

/-- Fatou's Lemma for the Daniell Integral: if `(u_n)` is a sequence of nonnegative functions in
`ℒ` with `liminf ∫ u_n < ∞`, then `liminf u_n ∈ ℒ` and `∫ (liminf u_n) ≤ liminf ∫ u_n`. -/
theorem daniellIntegral_liminf_le (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    (u : ℕ → integrableClass I) (hu : ∀ n, 0 ≤ (u n).1)
    (hlim : liminf (fun n ↦ (daniellIntegral I (u n) : EReal)) atTop < ⊤) :
    ∃ hx : (fun t ↦ liminf (fun n ↦ (u n).1 t) atTop) ∈ integrableClass I,
      (daniellIntegral I ⟨fun t ↦ liminf (fun n ↦ (u n).1 t) atTop, hx⟩ : EReal) ≤
        liminf (fun n ↦ (daniellIntegral I (u n) : EReal)) atTop := by
  let ψ : ℕ → integrableClass I := fun n ↦
    ⟨⨅ k, (u (k + n)).1,
      iInf_mem_integrableClass_of_nonneg hT₀ hI (fun k ↦ u (k + n)) (fun k ↦ hu _)⟩
  have hψ_mono : Monotone fun n ↦ (ψ n).1 := fun m n hmn ↦
    le_iInf fun k ↦ (iInf_le (fun j ↦ (u (j + m)).1) (k + (n - m))).trans_eq
      (by rw [add_assoc, Nat.sub_add_cancel hmn])
  have hψ_sup : (⨆ n, (ψ n).1) = fun t ↦ liminf (fun n ↦ (u n).1 t) atTop := by
    ext t; simp only [iSup_apply, ψ, iInf_apply, liminf_eq_iSup_iInf_of_nat']
  set L_er := liminf (fun n ↦ (daniellIntegral I (u n) : EReal)) atTop
  have hψ_le_L : ∀ n, (daniellIntegral I (ψ n) : EReal) ≤ L_er := fun n ↦ by
    have hle_inf : (daniellIntegral I (ψ n) : EReal) ≤
        ⨅ k, (daniellIntegral I (u (k + n)) : EReal) :=
      le_iInf fun k ↦ EReal.coe_le_coe_iff.mpr
        (daniellIntegral_mono (iInf_le (fun j ↦ (u (j + n)).1) k))
    exact hle_inf.trans (by
      rw [show L_er = ⨆ m, ⨅ k, (daniellIntegral I (u (k + m)) : EReal) from
        liminf_eq_iSup_iInf_of_nat']
      exact le_iSup (fun m ↦ ⨅ k, (daniellIntegral I (u (k + m)) : EReal)) n)
  have hL_nbot : L_er ≠ ⊥ := fun hb ↦
    not_le_of_gt (EReal.bot_lt_coe 0)
      ((EReal.coe_le_coe_iff.mpr (daniellIntegral_nonneg hT₀ hI (ψ 0)
        (le_iInf fun k ↦ hu _))).trans ((hψ_le_L 0).trans_eq hb))
  set M := L_er.toReal
  have hM : (M : EReal) = L_er := EReal.coe_toReal hlim.ne hL_nbot
  have hbdd : BddAbove (range fun n ↦ daniellIntegral I (ψ n)) := by
    refine ⟨M, ?_⟩; rintro _ ⟨n, rfl⟩
    exact EReal.coe_le_coe_iff.mp ((hψ_le_L n).trans_eq hM.symm)
  obtain ⟨hx, hItend⟩ := daniellIntegral_tendsto_of_inc hT₀ hI ψ
    (tendstoInc_iff_iSup_eq.mpr ⟨hψ_mono, hψ_sup⟩) hbdd
  exact ⟨hx, le_of_tendsto (EReal.tendsto_coe.mpr hItend) (Eventually.of_forall hψ_le_L)⟩

private def addCoeOrderIso (r : ℝ) : EReal ≃o EReal where
  toFun a := a + (r : EReal)
  invFun a := a + ((-r : ℝ) : EReal)
  left_inv a := by
    induction a with
    | bot => simp
    | top => simp
    | coe s => dsimp only; rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  right_inv a := by
    induction a with
    | top => simp
    | bot => simp
    | coe s => dsimp only; rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  map_rel_iff' {a b} := by
    induction a <;> induction b <;>
      simp [← EReal.coe_add]

private theorem ereal_liminf_neg (a : ℕ → EReal) :
    liminf (fun n ↦ -a n) atTop = -limsup a atTop := by
  rw [liminf_eq_iSup_iInf_of_nat', limsup_eq_iInf_iSup_of_nat']
  refine le_antisymm (iSup_le fun m ↦ EReal.le_neg.mpr ?_) (EReal.neg_le.mpr (le_iInf fun m ↦ ?_))
  · exact iInf_le_of_le m (iSup_le fun k ↦ EReal.le_neg.mpr (iInf_le (fun j ↦ -a (j + m)) k))
  · exact EReal.neg_le.mpr (le_iSup_of_le m
      (le_iInf fun k ↦ EReal.neg_le_neg_iff.mpr (le_iSup (fun j ↦ a (j + m)) k)))

/-- Lebesgue's Dominated Convergence Theorem for the Daniell Integral: if `|u_n| ≤ z` for some
`z ∈ ℒ` and `u_n → x` pointwise, then `x ∈ ℒ` and `∫ u_n → ∫ x`. -/
theorem daniellIntegral_tendsto_of_dominated (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) {x : X → EReal} (u : ℕ → integrableClass I)
    (z : integrableClass I) (hdom : ∀ n, fnAbs (u n).1 ≤ z.1)
    (hlim : ∀ t, Tendsto (fun n ↦ (u n).1 t) atTop (𝓝 (x t))) :
    ∃ hx : x ∈ integrableClass I,
      Tendsto (fun n ↦ daniellIntegral I (u n)) atTop (𝓝 (daniellIntegral I ⟨x, hx⟩)) := by
  have hz0 : 0 ≤ z.1 := (fnAbs_nonneg (u 0).1).trans (hdom 0)
  have hz_abs : fnAbs z.1 = z.1 := fnAbs_of_nonneg hz0
  obtain ⟨hz', _⟩ := daniellIntegral_finPart hT₀ hI z
  let z' : integrableClass I := ⟨finPart z.1, hz'⟩
  let u'f : ℕ → X → EReal := fun n t ↦ if z.1 t = ⊤ then 0 else (u n).1 t
  let x' : X → EReal := fun t ↦ if z.1 t = ⊤ then 0 else x t
  have hu'_real : ∀ n t, u'f n t = (((u'f n t).toReal : ℝ) : EReal) := fun n t ↦ by
    dsimp only [u'f]; split_ifs with hzt
    · simp
    · have hun_nt : fnAbs (u n).1 t ≠ ⊤ := fun ht ↦
        hzt (top_le_iff.mp (ht ▸ hdom n t))
      exact (coe_toReal_of_fnAbs_ne_top hun_nt).symm
  have hu'_int : ∀ n, ∃ hm : u'f n ∈ integrableClass I,
      daniellIntegral I ⟨u'f n, hm⟩ = daniellIntegral I (u n) := by
    intro n
    obtain ⟨hfp, hIfp⟩ := daniellIntegral_finPart hT₀ hI (u n)
    let f : X → ℝ := fun t ↦ ((u n).1 t).toReal
    have hf_eq : realToERealFn f = finPart (u n).1 := by ext t; simp [f]
    obtain ⟨hm, hIm⟩ := mem_integrableClass_of_eq_off_inf hT₀ hI (z := u'f n) z.2 (u n).2
      (hf_eq ▸ hfp) fun t hzt hut ↦ by
        have hzt' : z.1 t ≠ ⊤ := fun h ↦ hzt (by rw [hz_abs, h])
        dsimp only [u'f, f]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hzt', coe_toReal_of_fnAbs_ne_top hut]
    have hsub : (⟨realToERealFn f, hf_eq ▸ hfp⟩ : integrableClass I) = ⟨finPart (u n).1, hfp⟩ :=
      Subtype.ext hf_eq
    exact ⟨hm, hIm.trans ((congrArg (daniellIntegral I) hsub).trans hIfp)⟩
  let u' : ℕ → integrableClass I := fun n ↦ ⟨u'f n, (hu'_int n).1⟩
  have hu'_dom : ∀ n, -z'.1 ≤ (u' n).1 ∧ (u' n).1 ≤ z'.1 := fun n ↦ ⟨fun t ↦ by
    change -(finPart z.1 t) ≤ u'f n t
    dsimp only [u'f]
    split_ifs with hzt
    · simp [hzt]
    · have hzt_abs : fnAbs z.1 t ≠ ⊤ := by rwa [hz_abs]
      rw [finPart_apply_eq_coe, coe_toReal_of_fnAbs_ne_top hzt_abs]
      exact EReal.neg_le.mp ((neg_le_fnAbs_self (u n).1 t).trans (hdom n t)),
    fun t ↦ by
      change u'f n t ≤ finPart z.1 t
      dsimp only [u'f]
      split_ifs with hzt
      · simp [hzt]
      · have hzt_abs : fnAbs z.1 t ≠ ⊤ := by rwa [hz_abs]
        rw [finPart_apply_eq_coe, coe_toReal_of_fnAbs_ne_top hzt_abs]
        exact (le_fnAbs_self (u n).1 t).trans (hdom n t)⟩
  have hu'_lim : ∀ t, Tendsto (fun n ↦ (u' n).1 t) atTop (𝓝 (x' t)) := fun t ↦ by
    change Tendsto (fun n ↦ u'f n t) atTop (𝓝 (x' t))
    dsimp only [u'f, x']
    split_ifs with hzt
    · exact tendsto_const_nhds
    · exact hlim t
  have hx'_le : -z'.1 ≤ x' ∧ x' ≤ z'.1 :=
    ⟨fun t ↦ ge_of_tendsto (hu'_lim t) (Eventually.of_forall fun n ↦ (hu'_dom n).1 t),
     fun t ↦ le_of_tendsto (hu'_lim t) (Eventually.of_forall fun n ↦ (hu'_dom n).2 t)⟩
  have hx'_real : ∀ t, x' t = (((x' t).toReal : ℝ) : EReal) := fun t ↦ by
    refine (EReal.coe_toReal (fun ht ↦ ?_) (fun hb ↦ ?_)).symm
    · exact finPart_ne_top z.1 t (top_le_iff.mp (ht ▸ hx'_le.2 t))
    · have hle : -(finPart z.1 t) ≤ x' t := hx'_le.1 t
      rw [hb, finPart_apply_eq_coe, ← EReal.coe_neg] at hle
      exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
  let v₁ : ℕ → integrableClass I := fun n ↦
    ⟨fnAdd (u' n).1 z'.1, integrableClass_add_mem hT₀ hI (u' n).2 z'.2⟩
  let v₂ : ℕ → integrableClass I := fun n ↦
    ⟨fnSub z'.1 (u' n).1, integrableClass_sub_mem hT₀ hI z'.2 (u' n).2⟩
  have hv₁_nonneg : ∀ n, 0 ≤ (v₁ n).1 := fun n t ↦ by
    change (0 : EReal) ≤ fnAdd (u'f n) (finPart z.1) t
    rw [fnAdd_apply, hu'_real n t, finPart_apply_eq_coe, erealAdd_coe_coe]
    have h : -(finPart z.1 t) ≤ u'f n t := (hu'_dom n).1 t
    rw [finPart_apply_eq_coe, hu'_real n t, ← EReal.coe_neg, EReal.coe_le_coe_iff] at h
    exact EReal.coe_nonneg.mpr (by linarith)
  have hv₂_nonneg : ∀ n, 0 ≤ (v₂ n).1 := fun n ↦ fnSub_nonneg_of_le (hu'_dom n).2
  have hv₁_lim : (fun t ↦ liminf (fun n ↦ (v₁ n).1 t) atTop) = fnAdd x' z'.1 := by
    ext t; refine Tendsto.liminf_eq ?_
    have hz'eq : z'.1 = finPart z.1 := rfl
    rw [fnAdd_apply, hz'eq, finPart_apply_eq_coe, erealAdd_coe_right]
    have hadd := tendsto_ereal_add (hu'_lim t)
      (tendsto_const_nhds (x := (((z.1 t).toReal : ℝ) : EReal)))
      (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
    refine hadd.congr fun n ↦ ?_
    change (u' n).1 t + ((z.1 t).toReal : EReal) = fnAdd (u' n).1 (finPart z.1) t
    rw [fnAdd_apply, finPart_apply_eq_coe, erealAdd_coe_right]
  have hv₂_lim : (fun t ↦ liminf (fun n ↦ (v₂ n).1 t) atTop) = fnSub z'.1 x' := by
    ext t; refine Tendsto.liminf_eq ?_
    have hz'eq : z'.1 = finPart z.1 := rfl
    rw [fnSub_apply, erealSub_def, hz'eq, finPart_apply_eq_coe, erealAdd_coe_left]
    have hneg : Tendsto (fun n ↦ -(u' n).1 t) atTop (𝓝 (-x' t)) :=
      (continuous_neg.tendsto (x' t)).comp (hu'_lim t)
    have hadd := tendsto_ereal_add
      (tendsto_const_nhds (x := (((z.1 t).toReal : ℝ) : EReal))) hneg
      (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))
    refine hadd.congr fun n ↦ ?_
    change ((z.1 t).toReal : EReal) + -(u' n).1 t = fnSub (finPart z.1) (u' n).1 t
    rw [fnSub_apply, erealSub_def, finPart_apply_eq_coe, erealAdd_coe_left]
  have hv₁_bdd : liminf (fun n ↦ (daniellIntegral I (v₁ n) : EReal)) atTop < ⊤ := by
    refine lt_of_le_of_lt (liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_))
      (EReal.coe_lt_top (2 * daniellIntegral I z'))
    rw [EReal.coe_le_coe_iff, daniellIntegral_add hT₀ hI (u' n) z']
    linarith [daniellIntegral_mono (hu'_dom n).2]
  have hv₂_bdd : liminf (fun n ↦ (daniellIntegral I (v₂ n) : EReal)) atTop < ⊤ := by
    refine lt_of_le_of_lt (liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_))
      (EReal.coe_lt_top (2 * daniellIntegral I z'))
    rw [EReal.coe_le_coe_iff, daniellIntegral_sub hT₀ hI z' (u' n)]
    have h := daniellIntegral_mono (I := I)
      (x := ⟨-z'.1, integrableClass_neg_mem z'.2⟩) (y := u' n) (hu'_dom n).1
    rw [daniellIntegral_neg z'] at h; linarith
  obtain ⟨hxz_mem, hfatou₁⟩ := daniellIntegral_liminf_le hT₀ hI v₁ hv₁_nonneg hv₁_bdd
  obtain ⟨hzx_mem, hfatou₂⟩ := daniellIntegral_liminf_le hT₀ hI v₂ hv₂_nonneg hv₂_bdd
  have hx'_eq : fnSub (fnAdd x' z'.1) z'.1 = x' := by
    ext t
    change fnSub (fnAdd x' (finPart z.1)) (finPart z.1) t = x' t
    rw [fnSub_apply, fnAdd_apply, hx'_real t, finPart_apply_eq_coe,
      erealAdd_coe_coe, erealSub_coe_coe]
    congr 1; ring
  have hxz_mem' : fnAdd x' z'.1 ∈ integrableClass I := hv₁_lim ▸ hxz_mem
  have hzx_mem' : fnSub z'.1 x' ∈ integrableClass I := hv₂_lim ▸ hzx_mem
  have hx'_mem : x' ∈ integrableClass I :=
    hx'_eq ▸ integrableClass_sub_mem hT₀ hI hxz_mem' z'.2
  have hIx'_add : daniellIntegral I ⟨fnAdd x' z'.1, hxz_mem'⟩ =
      daniellIntegral I ⟨x', hx'_mem⟩ + daniellIntegral I z' :=
    daniellIntegral_add hT₀ hI ⟨x', hx'_mem⟩ z'
  have hIz_sub : daniellIntegral I ⟨fnSub z'.1 x', hzx_mem'⟩ =
      daniellIntegral I z' - daniellIntegral I ⟨x', hx'_mem⟩ :=
    daniellIntegral_sub hT₀ hI z' ⟨x', hx'_mem⟩
  let a : ℕ → EReal := fun n ↦ (daniellIntegral I (u n) : EReal)
  have hv₁_seq : (fun n ↦ (daniellIntegral I (v₁ n) : EReal)) =
      fun n ↦ addCoeOrderIso (daniellIntegral I z') (a n) := by
    ext n
    change (daniellIntegral I (v₁ n) : EReal) = a n + (daniellIntegral I z' : EReal)
    rw [daniellIntegral_add hT₀ hI (u' n) z', (hu'_int n).2, EReal.coe_add]
  have hv₂_seq : (fun n ↦ (daniellIntegral I (v₂ n) : EReal)) =
      fun n ↦ addCoeOrderIso (daniellIntegral I z') (-a n) := by
    ext n
    change (daniellIntegral I (v₂ n) : EReal) = -a n + (daniellIntegral I z' : EReal)
    rw [daniellIntegral_sub hT₀ hI z' (u' n), (hu'_int n).2]
    dsimp only [a]; rw [← EReal.coe_neg, ← EReal.coe_add]
    congr 1; ring
  have hle_liminf : (daniellIntegral I ⟨x', hx'_mem⟩ : EReal) ≤ liminf a atTop := by
    have hsub1 : (⟨fnAdd x' z'.1, hxz_mem'⟩ : integrableClass I) =
        ⟨fun t ↦ liminf (fun n ↦ (v₁ n).1 t) atTop, hxz_mem⟩ := Subtype.ext hv₁_lim.symm
    have hf1 : ((daniellIntegral I ⟨x', hx'_mem⟩ + daniellIntegral I z' : ℝ) : EReal) ≤
        liminf a atTop + (daniellIntegral I z' : EReal) := by
      have h0 : (daniellIntegral I ⟨fnAdd x' z'.1, hxz_mem'⟩ : EReal) ≤
          liminf (fun n ↦ (daniellIntegral I (v₁ n) : EReal)) atTop := hsub1 ▸ hfatou₁
      rw [hIx'_add, hv₁_seq, ← (addCoeOrderIso (daniellIntegral I z')).liminf_apply] at h0
      exact h0
    rw [EReal.coe_add] at hf1
    exact (addCoeOrderIso (daniellIntegral I z')).le_iff_le.mp hf1
  have hlimsup_le : limsup a atTop ≤ (daniellIntegral I ⟨x', hx'_mem⟩ : EReal) := by
    have hsub2 : (⟨fnSub z'.1 x', hzx_mem'⟩ : integrableClass I) =
        ⟨fun t ↦ liminf (fun n ↦ (v₂ n).1 t) atTop, hzx_mem⟩ := Subtype.ext hv₂_lim.symm
    have hf2 : ((-daniellIntegral I ⟨x', hx'_mem⟩ + daniellIntegral I z' : ℝ) : EReal) ≤
        -(limsup a atTop) + (daniellIntegral I z' : EReal) := by
      have h0 : (daniellIntegral I ⟨fnSub z'.1 x', hzx_mem'⟩ : EReal) ≤
          liminf (fun n ↦ (daniellIntegral I (v₂ n) : EReal)) atTop := hsub2 ▸ hfatou₂
      rw [hIz_sub, sub_eq_neg_add, hv₂_seq,
        ← (addCoeOrderIso (daniellIntegral I z')).liminf_apply] at h0
      change ((-daniellIntegral I ⟨x', hx'_mem⟩ + daniellIntegral I z' : ℝ) : EReal) ≤
        liminf (fun n ↦ -a n) atTop + (daniellIntegral I z' : EReal) at h0
      rwa [ereal_liminf_neg] at h0
    rw [EReal.coe_add, EReal.coe_neg] at hf2
    have hneg_le : -(daniellIntegral I ⟨x', hx'_mem⟩ : EReal) ≤ -limsup a atTop :=
      (addCoeOrderIso (daniellIntegral I z')).le_iff_le.mp hf2
    exact EReal.neg_le_neg_iff.mp hneg_le
  have ha_tendsto : Tendsto a atTop (𝓝 (daniellIntegral I ⟨x', hx'_mem⟩ : EReal)) :=
    tendsto_of_le_liminf_of_limsup_le hle_liminf hlimsup_le
  let fx' : X → ℝ := fun t ↦ (x' t).toReal
  have hfx'_eq : realToERealFn fx' = x' := by
    ext t; rw [realToERealFn_apply]; exact (hx'_real t).symm
  obtain ⟨hx, hIx⟩ := mem_integrableClass_of_eq_off_inf hT₀ hI (z := x) z.2 z.2
    (hfx'_eq ▸ hx'_mem) fun t hzt _ ↦ by
      have hzt' : z.1 t ≠ ⊤ := fun h ↦ hzt (by rw [hz_abs, h])
      change x t = (((x' t).toReal : ℝ) : EReal)
      rw [← hx'_real t]
      dsimp only [x']
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hzt']
  have hsub : (⟨realToERealFn fx', hfx'_eq ▸ hx'_mem⟩ : integrableClass I) = ⟨x', hx'_mem⟩ :=
    Subtype.ext hfx'_eq
  rw [congrArg (daniellIntegral I) hsub] at hIx
  exact ⟨hx, hIx ▸ EReal.tendsto_coe.mp ha_tendsto⟩

private theorem fnAbs_fnSub_le_fnAdd (a b c : X → EReal) :
    fnAbs (fnSub a c) ≤ fnAdd (fnAbs (fnSub a b)) (fnAbs (fnSub b c)) := fun t ↦ by
  have hab0 : 0 ≤ fnAbs (fnSub a b) t := fnAbs_nonneg _ t
  have hbc0 : 0 ≤ fnAbs (fnSub b c) t := fnAbs_nonneg _ t
  have hab_nb : fnAbs (fnSub a b) t ≠ ⊥ :=
    fun h ↦ not_le_of_gt (EReal.bot_lt_coe 0) (h ▸ hab0)
  have hbc_nb : fnAbs (fnSub b c) t ≠ ⊥ :=
    fun h ↦ not_le_of_gt (EReal.bot_lt_coe 0) (h ▸ hbc0)
  rw [fnAdd_apply]
  by_cases htop : fnAbs (fnSub a b) t = ⊤ ∨ fnAbs (fnSub b c) t = ⊤
  · rw [erealAdd_eq_top_of_ne_bot hab_nb hbc_nb htop]; exact le_top
  · push Not at htop
    rcases htop with ⟨h1, h2⟩
    simp only [fnAbs_apply, fnSub_apply] at h1 h2 ⊢
    induction ha : a t with
    | bot =>
      rw [ha] at h1
      induction hb : b t with
      | bot =>
        rw [hb] at h2
        induction hc : c t with
        | bot => simp
        | coe rc => rw [hc] at h2; exfalso; exact h2 (by simp [erealSub_def])
        | top => rw [hc] at h2; exfalso; exact h2 (by simp [erealSub_def])
      | coe rb => rw [hb] at h1; exfalso; exact h1 (by simp [erealSub_def])
      | top => rw [hb] at h1; exfalso; exact h1 (by simp [erealSub_def])
    | coe ra =>
      rw [ha] at h1
      induction hb : b t with
      | bot => rw [hb] at h1; exfalso; exact h1 (by simp [erealSub_def])
      | coe rb =>
        rw [hb] at h2
        induction hc : c t with
        | bot => rw [hc] at h2; exfalso; exact h2 (by simp [erealSub_def])
        | coe rc =>
          simp only [erealSub_coe_coe, ← EReal.coe_neg, ← ereal_coe_max, erealAdd_coe_coe,
            EReal.coe_le_coe_iff, ← abs_eq_max_neg]
          linarith [abs_sub_le ra rb rc]
        | top => rw [hc] at h2; exfalso; exact h2 (by simp [erealSub_def])
      | top => rw [hb] at h1; exfalso; exact h1 (by simp [erealSub_def])
    | top =>
      rw [ha] at h1
      induction hb : b t with
      | bot => rw [hb] at h1; exfalso; exact h1 (by simp [erealSub_def])
      | coe rb => rw [hb] at h1; exfalso; exact h1 (by simp [erealSub_def, ← EReal.coe_neg])
      | top =>
        rw [hb] at h2
        induction hc : c t with
        | bot => rw [hc] at h2; exfalso; exact h2 (by simp [erealSub_def])
        | coe rc => rw [hc] at h2; exfalso; exact h2 (by simp [erealSub_def, ← EReal.coe_neg])
        | top => simp

/-- `T₀`-approximation criterion: `x ∈ ℒ` if and only if for every `ε > 0` there exists `x_ε ∈ T₀`
with `\overline{I}(|x - x_ε|) < ε`. -/
theorem mem_integrableClass_iff_forall_approx (hT₀ : IsExtendedVectorLattice T₀)
    (hI : IsIIntegral T₀ I) {x : X → EReal} :
    x ∈ integrableClass I ↔
      ∀ ε : ℝ, 0 < ε → ∃ x_ε : T₀, upperIntegral I (fnAbs (fnSub x x_ε.1)) < (ε : EReal) := by
  refine ⟨fun hx ε hε ↦ ?_, fun happrox ↦ ?_⟩
  · have hlt : upperIntegral I x < ((daniellIntegral I ⟨x, hx⟩ + ε / 2 : ℝ) : EReal) := by
      rw [(coe_daniellIntegral_eq_upperIntegral I ⟨x, hx⟩).symm, EReal.coe_lt_coe_iff]
      linarith
    rw [upperIntegral_def, sInf_lt_iff] at hlt
    obtain ⟨_, ⟨φ, hφ, rfl⟩, hIφ⟩ := hlt
    obtain ⟨hφm, hIφ_eq⟩ := mem_integrableClass_of_mem_seqIncClass_of_ne_top hT₀ hI φ
      (hIφ.trans (EReal.coe_lt_top _)).ne
    have hdiff1 : fnAbs (fnSub x φ.1) = fnSub φ.1 x := by
      rw [← neg_fnSub φ.1 x, fnAbs_neg, fnAbs_of_nonneg (fnSub_nonneg_of_le hφ)]
    have hU1 : upperIntegral I (fnAbs (fnSub x φ.1)) < ((ε / 2 : ℝ) : EReal) := by
      rw [hdiff1, (coe_daniellIntegral_eq_upperIntegral I
        ⟨fnSub φ.1 x, integrableClass_sub_mem hT₀ hI hφm hx⟩).symm,
        daniellIntegral_sub hT₀ hI ⟨φ.1, hφm⟩ ⟨x, hx⟩, EReal.coe_lt_coe_iff]
      rw [← hIφ_eq, EReal.coe_lt_coe_iff] at hIφ; linarith
    let u := (mem_seqIncClass_iff.mp φ.2).choose
    have hu := (mem_seqIncClass_iff.mp φ.2).choose_spec
    have htend : Tendsto (fun n ↦ I (u n)) atTop (𝓝 (daniellIntegral I ⟨φ.1, hφm⟩)) :=
      EReal.tendsto_coe.mp (hIφ_eq.symm ▸ tendsto_seqIntegral hT₀ hI φ u hu)
    obtain ⟨n, hn⟩ := (tendsto_order.mp htend).1
      (daniellIntegral I ⟨φ.1, hφm⟩ - ε / 2) (by linarith) |>.exists
    refine ⟨u n, ?_⟩
    have hdiff2 : fnAbs (fnSub φ.1 (u n).1) = fnSub φ.1 (u n).1 :=
      fnAbs_of_nonneg (fnSub_nonneg_of_le (hu.le_limit n))
    have hU2 : upperIntegral I (fnAbs (fnSub φ.1 (u n).1)) < ((ε / 2 : ℝ) : EReal) := by
      have hun_m := subset_integrableClass hT₀ hI (u n).2
      rw [hdiff2, (coe_daniellIntegral_eq_upperIntegral I
        ⟨fnSub φ.1 (u n).1, integrableClass_sub_mem hT₀ hI hφm hun_m⟩).symm,
        daniellIntegral_sub hT₀ hI ⟨φ.1, hφm⟩ ⟨(u n).1, hun_m⟩,
        daniellIntegral_of_mem hT₀ hI (u n), EReal.coe_lt_coe_iff]
      linarith
    have h0U : ∀ w : X → EReal, 0 ≤ w → (0 : EReal) ≤ upperIntegral I w := fun w hw ↦ by
      rw [show (0 : EReal) = upperIntegral I 0 by
        rw [upperIntegral_of_mem hT₀ hI ⟨0, hT₀.zero_mem⟩, hI.map_zero hT₀, EReal.coe_zero]]
      exact upperIntegral_mono I hw
    have h1nb : upperIntegral I (fnAbs (fnSub x φ.1)) ≠ ⊥ := fun hb ↦
      not_le_of_gt (EReal.bot_lt_coe 0)
        (EReal.coe_zero.trans_le ((h0U _ (fnAbs_nonneg _)).trans_eq hb))
    have h2nb : upperIntegral I (fnAbs (fnSub φ.1 (u n).1)) ≠ ⊥ := fun hb ↦
      not_le_of_gt (EReal.bot_lt_coe 0)
        (EReal.coe_zero.trans_le ((h0U _ (fnAbs_nonneg _)).trans_eq hb))
    calc upperIntegral I (fnAbs (fnSub x (u n).1))
        ≤ upperIntegral I (fnAdd (fnAbs (fnSub x φ.1)) (fnAbs (fnSub φ.1 (u n).1))) :=
            upperIntegral_mono I (fnAbs_fnSub_le_fnAdd x φ.1 (u n).1)
      _ ≤ upperIntegral I (fnAbs (fnSub x φ.1)) + upperIntegral I (fnAbs (fnSub φ.1 (u n).1)) :=
            upperIntegral_fnAdd_le hT₀ hI (by simp [h1nb, h2nb])
      _ < ((ε / 2 : ℝ) : EReal) + ((ε / 2 : ℝ) : EReal) :=
            EReal.add_lt_add hU1 hU2
      _ = (ε : EReal) := by rw [← EReal.coe_add]; congr 1; ring
  · have hstep : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ,
        upperIntegral I x < ((r + ε : ℝ) : EReal) ∧
        upperIntegral I (-x) < ((-r + ε : ℝ) : EReal) := by
      intro ε hε
      obtain ⟨x_ε, hx_ε⟩ := happrox ε hε
      let y : T₀ := ⟨finPart x_ε.1, hT₀.finPart_mem x_ε.2⟩
      obtain ⟨p, hp, hpI⟩ := hI.exists_infPart_zero_integral hT₀
        ⟨fnAbs x_ε.1, hT₀.abs_mem x_ε.2⟩ (fnAbs_nonneg _)
      have hle_y : fnAbs (fnSub x y.1) ≤ fnAdd (fnAbs (fnSub x x_ε.1)) p.1 := fun t ↦ by
        rw [fnAdd_apply, hp t]
        change fnAbs (fnSub x y.1) t ≤
          erealAdd (fnAbs (fnSub x x_ε.1) t) (if fnAbs x_ε.1 t = ⊤ then ⊤ else 0)
        by_cases ht : fnAbs x_ε.1 t = ⊤
        · rw [ite_eq_left_iff.mpr fun hc ↦ absurd ht hc]
          have hnb : fnAbs (fnSub x x_ε.1) t ≠ ⊥ := fun hb ↦
            not_le_of_gt (EReal.bot_lt_coe 0) (hb ▸ fnAbs_nonneg _ t)
          rw [erealAdd_eq_top_of_ne_bot hnb (by decide) (.inr rfl)]
          exact le_top
        · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc ht, erealAdd_zero]
          have hc : y.1 t = x_ε.1 t := by
            dsimp only [y]; rw [finPart_apply_eq_coe, coe_toReal_of_fnAbs_ne_top ht]
          simp [fnAbs_apply, fnSub_apply, hc]
      have hUy : upperIntegral I (fnAbs (fnSub x y.1)) < (ε : EReal) := by
        have hpU : upperIntegral I p.1 = 0 := by
          rw [upperIntegral_of_mem hT₀ hI p, hpI, EReal.coe_zero]
        calc upperIntegral I (fnAbs (fnSub x y.1))
            ≤ upperIntegral I (fnAbs (fnSub x x_ε.1)) + upperIntegral I p.1 :=
                (upperIntegral_mono I hle_y).trans
                  (upperIntegral_fnAdd_le hT₀ hI (by simp [hpU]))
          _ < (ε : EReal) := by rwa [hpU, add_zero]
      have hx_le : x ≤ fnAdd y.1 (fnAbs (fnSub x y.1)) := by
        calc x = fnAdd (finPart x_ε.1) (fnSub x (finPart x_ε.1)) :=
              (fnAdd_finPart_fnSub x_ε.1 x).symm
          _ ≤ fnAdd y.1 (fnAbs (fnSub x y.1)) := fnAdd_mono le_rfl (le_fnAbs_self _)
      have hnx_le : -x ≤ fnAdd (-y.1) (fnAbs (fnSub x y.1)) := by
        calc -x = -(fnAdd (finPart x_ε.1) (fnSub x (finPart x_ε.1))) :=
              congrArg Neg.neg (fnAdd_finPart_fnSub x_ε.1 x).symm
          _ = fnAdd (-y.1) (-(fnSub x y.1)) := neg_fnAdd _ _
          _ ≤ fnAdd (-y.1) (fnAbs (fnSub x y.1)) := fnAdd_mono le_rfl (neg_le_fnAbs_self _)
      have hyU : upperIntegral I y.1 = (I y : EReal) := upperIntegral_of_mem hT₀ hI y
      have hnyU : upperIntegral I (-y.1) = ((-I y : ℝ) : EReal) := by
        rw [upperIntegral_of_mem hT₀ hI ⟨-y.1, hT₀.neg_mem y.2⟩, hI.map_neg hT₀ y]
      refine ⟨I y, ?_, ?_⟩
      · calc upperIntegral I x
            ≤ upperIntegral I y.1 + upperIntegral I (fnAbs (fnSub x y.1)) :=
                (upperIntegral_mono I hx_le).trans
                  (upperIntegral_fnAdd_le hT₀ hI
                    (by rw [hyU]; simp [EReal.coe_ne_top, EReal.coe_ne_bot]))
          _ < ((I y + ε : ℝ) : EReal) := by
                rw [hyU, EReal.coe_add]
                exact EReal.add_lt_add_left_coe hUy (I y)
      · calc upperIntegral I (-x)
            ≤ upperIntegral I (-y.1) + upperIntegral I (fnAbs (fnSub x y.1)) :=
                (upperIntegral_mono I hnx_le).trans
                  (upperIntegral_fnAdd_le hT₀ hI (x₁ := -y.1)
                    (by rw [hnyU]; simp [EReal.coe_ne_top, EReal.coe_ne_bot]))
          _ < ((-I y + ε : ℝ) : EReal) := by
                rw [hnyU, EReal.coe_add]
                exact EReal.add_lt_add_left_coe hUy (-I y)
    obtain ⟨r₁, hr₁x, hr₁nx⟩ := hstep 1 zero_lt_one
    have hLU := lowerIntegral_le_upperIntegral hT₀ hI x
    have hL_gt : ((r₁ - 1 : ℝ) : EReal) < lowerIntegral I x := by
      rw [lowerIntegral_def, ← EReal.neg_lt_neg_iff, neg_neg, ← EReal.coe_neg]
      convert hr₁nx using 2; ring
    have hU_ntop : upperIntegral I x ≠ ⊤ := (hr₁x.trans (EReal.coe_lt_top _)).ne
    have hU_nbot : upperIntegral I x ≠ ⊥ :=
      ((EReal.bot_lt_coe _).trans (hL_gt.trans_le hLU)).ne'
    have hL_ntop : lowerIntegral I x ≠ ⊤ :=
      (hLU.trans_lt (hr₁x.trans (EReal.coe_lt_top _))).ne
    have hL_nbot : lowerIntegral I x ≠ ⊥ := ((EReal.bot_lt_coe _).trans hL_gt).ne'
    have hUc := EReal.coe_toReal hU_ntop hU_nbot
    have hLc := EReal.coe_toReal hL_ntop hL_nbot
    have heq_real : (lowerIntegral I x).toReal = (upperIntegral I x).toReal := by
      refine le_antisymm (EReal.coe_le_coe_iff.mp (hLc.symm ▸ hUc.symm ▸ hLU))
        (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
      obtain ⟨r, hrx, hrnx⟩ := hstep (δ / 2) (half_pos hδ)
      have h1 := EReal.coe_lt_coe_iff.mp (hUc ▸ hrx)
      have h2 : r - δ / 2 < (lowerIntegral I x).toReal := by
        have hlt : ((r - δ / 2 : ℝ) : EReal) < lowerIntegral I x := by
          rw [lowerIntegral_def, ← EReal.neg_lt_neg_iff, neg_neg, ← EReal.coe_neg]
          convert hrnx using 2; ring
        exact EReal.coe_lt_coe_iff.mp (hLc ▸ hlt)
      linarith
    exact mem_integrableClass_iff.mpr ⟨by rw [← hLc, ← hUc, heq_real], hU_nbot, hU_ntop⟩

end ConvergenceAndApproximation

/-! ### Null functions, `T₂`, and the Characterisation Theorem (3.23–3.26) -/

/-- A function `x` is a *null function* with respect to `I` if `x ∈ ℒ`, `|x| ∈ ℒ`, and
`∫ |x| = 0`. -/
def IsNullFn {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ) (x : X → EReal) : Prop :=
  x ∈ integrableClass I ∧ ∃ habs : fnAbs x ∈ integrableClass I,
    daniellIntegral I ⟨fnAbs x, habs⟩ = 0

theorem isNullFn_def {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ) (x : X → EReal) :
    IsNullFn I x = (x ∈ integrableClass I ∧ ∃ habs : fnAbs x ∈ integrableClass I,
      daniellIntegral I ⟨fnAbs x, habs⟩ = 0) := by rfl

@[simp, grind =] theorem isNullFn_iff {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    {x : X → EReal} :
    IsNullFn I x ↔ x ∈ integrableClass I ∧ ∃ habs : fnAbs x ∈ integrableClass I,
      daniellIntegral I ⟨fnAbs x, habs⟩ = 0 := by rfl

theorem isNullFn_iff_upperIntegral_fnAbs_eq_zero {X : Type*} {T₀ : Set (X → EReal)}
    {I : T₀ → ℝ} (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    {x : X → EReal} :
    IsNullFn I x ↔ upperIntegral I (fnAbs x) = 0 := by
  rw [isNullFn_iff]
  refine ⟨fun ⟨_, habs, h0⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · rw [← coe_daniellIntegral_eq_upperIntegral I ⟨fnAbs x, habs⟩, h0, EReal.coe_zero]
  · obtain ⟨hx, _⟩ := mem_integrableClass_of_upperIntegral_fnAbs_eq_zero hT₀ hI h0
    have habs := integrableClass_abs_mem hT₀ hI hx
    exact ⟨hx, habs, by rw [daniellIntegral_def, h0, EReal.toReal_zero]⟩

/-- Every null function `x` satisfies `∫ x = 0`. -/
theorem IsNullFn.daniellIntegral_eq_zero {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    {x : X → EReal} (hx : IsNullFn I x) :
    daniellIntegral I ⟨x, (isNullFn_iff.mp hx).1⟩ = 0 := by
  have h0 := (isNullFn_iff_upperIntegral_fnAbs_eq_zero hT₀ hI).mp hx
  obtain ⟨_, hIm⟩ := mem_integrableClass_of_upperIntegral_fnAbs_eq_zero hT₀ hI h0
  exact hIm

/-- Domination closure of null functions: if `x` is null and `|y| ≤ |x|`, then `y` is null. -/
theorem IsNullFn.mono {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    {x y : X → EReal} (hx : IsNullFn I x) (hyx : fnAbs y ≤ fnAbs x) :
    IsNullFn I y := by
  rw [isNullFn_iff_upperIntegral_fnAbs_eq_zero hT₀ hI] at hx ⊢
  refine le_antisymm ((upperIntegral_mono I hyx).trans_eq hx) ?_
  rw [show (0 : EReal) = upperIntegral I 0 by
    rw [upperIntegral_of_mem hT₀ hI ⟨0, hT₀.zero_mem⟩, hI.map_zero hT₀, EReal.coe_zero]]
  exact upperIntegral_mono I (fnAbs_nonneg y)

/-- The class `T₂ ⊆ ℒ` of Daniell-integrable functions that are pointwise limits of decreasing
sequences in `T₁`. -/
def seqDecClass {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ) : Set (X → EReal) :=
  {x | x ∈ integrableClass I ∧ ∃ u : ℕ → seqIncClass T₀, TendstoDec (fun n ↦ (u n).1) x}

theorem seqDecClass_def {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ) :
    seqDecClass I =
      {x | x ∈ integrableClass I ∧
        ∃ u : ℕ → seqIncClass T₀, TendstoDec (fun n ↦ (u n).1) x} := by rfl

@[simp, grind =] theorem mem_seqDecClass_iff {X : Type*} {T₀ : Set (X → EReal)}
    {I : T₀ → ℝ} {x : X → EReal} :
    x ∈ seqDecClass I ↔
      x ∈ integrableClass I ∧ ∃ u : ℕ → seqIncClass T₀, TendstoDec (fun n ↦ (u n).1) x := by rfl

theorem subset_seqIncClass_inter_integrableClass {X : Type*} {T₀ : Set (X → EReal)}
    {I : T₀ → ℝ} (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) :
    T₀ ⊆ seqIncClass T₀ ∩ integrableClass I :=
  fun _ hx ↦ ⟨subset_seqIncClass T₀ hx, subset_integrableClass hT₀ hI hx⟩

theorem seqIncClass_inter_integrableClass_subset_seqDecClass {X : Type*}
    {T₀ : Set (X → EReal)} (I : T₀ → ℝ) :
    seqIncClass T₀ ∩ integrableClass I ⊆ seqDecClass I :=
  fun x ⟨h1, h2⟩ ↦ mem_seqDecClass_iff.mpr ⟨h2, fun _ ↦ ⟨x, h1⟩, tendstoDec_const x⟩

theorem seqDecClass_subset_integrableClass {X : Type*} {T₀ : Set (X → EReal)} (I : T₀ → ℝ) :
    seqDecClass I ⊆ integrableClass I :=
  fun _ hx ↦ (mem_seqDecClass_iff.mp hx).1

/-- Every `x ∈ T₂` is the decreasing pointwise limit of a sequence `(φ_n)` in `T₁` with
`I₁(φ_n) < ∞` for all `n`. -/
theorem exists_seqIncClass_ne_top_dec_of_mem_seqDecClass {X : Type*} {T₀ : Set (X → EReal)}
    {I : T₀ → ℝ} (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    {x : X → EReal} (hx : x ∈ seqDecClass I) :
    ∃ φ : ℕ → seqIncClass T₀,
      (∀ n, seqIntegral I (φ n) ≠ ⊤) ∧ TendstoDec (fun n ↦ (φ n).1) x := by
  obtain ⟨hxm, ψ, hψ⟩ := mem_seqDecClass_iff.mp hx
  have hlt : upperIntegral I x < ((daniellIntegral I ⟨x, hxm⟩ + 1 : ℝ) : EReal) := by
    rw [(coe_daniellIntegral_eq_upperIntegral I ⟨x, hxm⟩).symm, EReal.coe_lt_coe_iff]; linarith
  rw [upperIntegral_def, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨φ₀, hφ₀, rfl⟩, hIφ₀⟩ := hlt
  let φ : ℕ → seqIncClass T₀ := fun n ↦
    ⟨φ₀.1 ⊓ (ψ n).1, seqIncClass_inf_mem hT₀ φ₀.2 (ψ n).2⟩
  refine ⟨φ, fun n ↦ ?_, ?_⟩
  · exact ((seqIntegral_mono hT₀ hI inf_le_left).trans_lt (hIφ₀.trans (EReal.coe_lt_top _))).ne
  · simpa [φ, inf_eq_right.mpr hφ₀] using (tendstoDec_const φ₀.1).inf hψ

/-- Helper constructing the `T₂`-envelope `y` and nonnegative null remainder `z = y - x` with
`∫ x = ∫ y` for any `x ∈ ℒ`. -/
theorem exists_seqDecClass_sub_null_of_mem {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) {x : X → EReal}
    (hx : x ∈ integrableClass I) :
    ∃ (y : X → EReal) (hy : y ∈ seqDecClass I) (z : X → EReal),
      0 ≤ z ∧ IsNullFn I z ∧ x ≤ y ∧
        (∀ t, y t ≠ ⊤ → x t = fnSub y z t) ∧
        daniellIntegral I ⟨x, hx⟩ =
          daniellIntegral I ⟨y, seqDecClass_subset_integrableClass I hy⟩ := by
  have hex : ∀ k : ℕ, ∃ φ : seqIncClass T₀, x ≤ φ.1 ∧
      seqIntegral I φ ≤ ((daniellIntegral I ⟨x, hx⟩ + 1 / (k + 1 : ℝ) : ℝ) : EReal) := by
    intro k
    have hlt : upperIntegral I x <
        ((daniellIntegral I ⟨x, hx⟩ + 1 / (k + 1 : ℝ) : ℝ) : EReal) := by
      rw [(coe_daniellIntegral_eq_upperIntegral I ⟨x, hx⟩).symm, EReal.coe_lt_coe_iff]
      linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity]
    rw [upperIntegral_def, sInf_lt_iff] at hlt
    obtain ⟨_, ⟨φ, hφ, rfl⟩, hIφ⟩ := hlt
    exact ⟨φ, hφ, hIφ.le⟩
  choose φ hφ hIφ using hex
  let yn : ℕ → seqIncClass T₀ := Nat.rec (φ 0) fun k prev ↦
    ⟨prev.1 ⊓ (φ (k + 1)).1, seqIncClass_inf_mem hT₀ prev.2 (φ (k + 1)).2⟩
  have hyn_anti : Antitone fun n ↦ (yn n).1 := antitone_nat_of_succ_le fun _ ↦ inf_le_left
  have hx_le_yn : ∀ n, x ≤ (yn n).1 := fun n ↦ by
    induction n with
    | zero => exact hφ 0
    | succ n ih => exact le_inf ih (hφ (n + 1))
  have hyn_le_φ : ∀ n, (yn n).1 ≤ (φ n).1 := fun n ↦ by
    cases n with
    | zero => exact le_rfl
    | succ _ => exact inf_le_right
  have hyn_ntop : ∀ n, seqIntegral I (yn n) ≠ ⊤ := fun n ↦
    ((seqIntegral_mono hT₀ hI (hyn_le_φ n)).trans_lt
      ((hIφ n).trans_lt (EReal.coe_lt_top _))).ne
  have hyn_int : ∀ n, ∃ hm : (yn n).1 ∈ integrableClass I,
      (daniellIntegral I ⟨(yn n).1, hm⟩ : EReal) = seqIntegral I (yn n) := fun n ↦
    mem_integrableClass_of_mem_seqIncClass_of_ne_top hT₀ hI (yn n) (hyn_ntop n)
  let u : ℕ → integrableClass I := fun n ↦ ⟨(yn n).1, (hyn_int n).1⟩
  have hu_ge : ∀ n, daniellIntegral I ⟨x, hx⟩ ≤ daniellIntegral I (u n) :=
    fun n ↦ daniellIntegral_mono (hx_le_yn n)
  have hu_le : ∀ n, daniellIntegral I (u n) ≤
      daniellIntegral I ⟨x, hx⟩ + 1 / (n + 1 : ℝ) := fun n ↦
    EReal.coe_le_coe_iff.mp (((hyn_int n).2).trans_le
      ((seqIntegral_mono hT₀ hI (hyn_le_φ n)).trans (hIφ n)))
  let y : X → EReal := ⨅ n, (yn n).1
  have hy_dec : TendstoDec (fun n ↦ (yn n).1) y := tendstoDec_iff_iInf_eq.mpr ⟨hyn_anti, rfl⟩
  have hbdd : BddBelow (range fun n ↦ daniellIntegral I (u n)) :=
    ⟨daniellIntegral I ⟨x, hx⟩, by rintro _ ⟨n, rfl⟩; exact hu_ge n⟩
  obtain ⟨hym, hIylim⟩ := daniellIntegral_tendsto_of_dec hT₀ hI u hy_dec hbdd
  have hIy_eq : daniellIntegral I ⟨x, hx⟩ = daniellIntegral I ⟨y, hym⟩ := by
    refine le_antisymm (ge_of_tendsto hIylim (Eventually.of_forall hu_ge)) ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have h1N : 1 / (N + 1 : ℝ) ≤ ε := by
      have hεN : 1 < ε * (N + 1 : ℝ) := by
        have := (div_lt_iff₀ hε).mp hN
        linarith
      exact (div_le_iff₀ (by positivity)).mpr hεN.le
    have hy_le_N : daniellIntegral I ⟨y, hym⟩ ≤ daniellIntegral I (u N) :=
      daniellIntegral_mono (hy_dec.limit_le N)
    linarith [hu_le N]
  have hy_T2 : y ∈ seqDecClass I := mem_seqDecClass_iff.mpr ⟨hym, yn, hy_dec⟩
  have hxy : x ≤ y := le_iInf hx_le_yn
  let z := fnSub y x
  have hz0 : 0 ≤ z := fnSub_nonneg_of_le hxy
  have hzm : z ∈ integrableClass I := integrableClass_sub_mem hT₀ hI hym hx
  have hz_abs : fnAbs z ∈ integrableClass I := by rw [fnAbs_of_nonneg hz0]; exact hzm
  have hz_null : IsNullFn I z := by
    refine isNullFn_iff.mpr ⟨hzm, hz_abs, ?_⟩
    have hsub : (⟨fnAbs z, hz_abs⟩ : integrableClass I) = ⟨z, hzm⟩ :=
      Subtype.ext (fnAbs_of_nonneg hz0)
    rw [hsub, daniellIntegral_sub hT₀ hI ⟨y, hym⟩ ⟨x, hx⟩, hIy_eq, sub_self]
  refine ⟨y, hy_T2, z, hz0, hz_null, hxy, fun t hyt ↦ ?_, hIy_eq⟩
  have hxyt : x t ≤ y t := hxy t
  dsimp only [z]
  rw [fnSub_apply, fnSub_apply]
  induction hyt_eq : y t with
  | top => exact absurd hyt_eq hyt
  | bot =>
    rw [hyt_eq] at hxyt
    rw [le_bot_iff.mp hxyt]; simp
  | coe ry =>
    rw [hyt_eq] at hxyt
    induction hxt_eq : x t with
    | top => rw [hxt_eq] at hxyt; exact absurd hxyt (not_le_of_gt (EReal.coe_lt_top ry))
    | bot => simp [erealSub_def, EReal.coe_ne_bot]
    | coe rx => rw [erealSub_coe_coe, erealSub_coe_coe]; congr 1; ring

/-- Characterisation Theorem: `x ∈ ℒ` if and only if there exist `y ∈ T₂` and a nonnegative null
function `z` with `x ≤ y` and `x = y - z` outside `{y = ⊤}`. -/
theorem mem_integrableClass_iff_seqDecClass_sub_null {X : Type*} {T₀ : Set (X → EReal)}
    {I : T₀ → ℝ} (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I)
    {x : X → EReal} :
    x ∈ integrableClass I ↔
      ∃ y ∈ seqDecClass I, ∃ z : X → EReal,
        0 ≤ z ∧ IsNullFn I z ∧ x ≤ y ∧ ∀ t, y t ≠ ⊤ → x t = fnSub y z t := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨y, hy, z, hz0, hzn, hxy, heq, _⟩ := exists_seqDecClass_sub_null_of_mem hT₀ hI hx
    exact ⟨y, hy, z, hz0, hzn, hxy, heq⟩
  · rintro ⟨y, hy, z, _, hzn, _, heq⟩
    have hym := seqDecClass_subset_integrableClass I hy
    obtain ⟨hzm, _, _⟩ := isNullFn_iff.mp hzn
    have hyz := integrableClass_sub_mem hT₀ hI hym hzm
    obtain ⟨hfp, _⟩ := daniellIntegral_finPart hT₀ hI ⟨fnSub y z, hyz⟩
    let f : X → ℝ := fun t ↦ (fnSub y z t).toReal
    have hf_eq : realToERealFn f = finPart (fnSub y z) := by ext t; simp [f]
    refine (mem_integrableClass_of_eq_off_inf hT₀ hI (z := x) hym hzm (hf_eq ▸ hfp)
      fun t hyt hzt ↦ ?_).1
    have hyt_ntop : y t ≠ ⊤ := fun h ↦ hyt (by simp [h])
    have hy_c := coe_toReal_of_fnAbs_ne_top hyt
    have hz_c := coe_toReal_of_fnAbs_ne_top hzt
    rw [heq t hyt_ntop]; dsimp only [f]
    rw [fnSub_apply, ← hy_c, ← hz_c, erealSub_coe_coe, EReal.toReal_coe]

/-- Everywhere equality `x = y - z` in the Characterisation Theorem whenever `x ∈ ℒ` is bounded
above by a finite-top function `φ ∈ T₁`. -/
theorem exists_seqDecClass_fnSub_of_le_ne_top {X : Type*} {T₀ : Set (X → EReal)} {I : T₀ → ℝ}
    (hT₀ : IsExtendedVectorLattice T₀) (hI : IsIIntegral T₀ I) {x : X → EReal}
    (hx : x ∈ integrableClass I) (φ : seqIncClass T₀) (hle : x ≤ φ.1)
    (htop : ∀ t, φ.1 t ≠ ⊤) :
    ∃ (y : X → EReal) (hy : y ∈ seqDecClass I) (z : X → EReal),
      0 ≤ z ∧ IsNullFn I z ∧ x = fnSub y z ∧
        daniellIntegral I ⟨x, hx⟩ =
          daniellIntegral I ⟨y, seqDecClass_subset_integrableClass I hy⟩ := by
  obtain ⟨y₀, hy₀, _, _, _, hxy₀, _, hIy₀⟩ := exists_seqDecClass_sub_null_of_mem hT₀ hI hx
  obtain ⟨_, u, hu⟩ := mem_seqDecClass_iff.mp hy₀
  let u' : ℕ → seqIncClass T₀ := fun n ↦
    ⟨(u n).1 ⊓ φ.1, seqIncClass_inf_mem hT₀ (u n).2 φ.2⟩
  let y := y₀ ⊓ φ.1
  have hy_dec : TendstoDec (fun n ↦ (u' n).1) y := hu.inf (tendstoDec_const φ.1)
  have hxy : x ≤ y := le_inf hxy₀ hle
  have hy_le : y ≤ y₀ := inf_le_left
  have hy_ntop : ∀ t, y t ≠ ⊤ := fun t h ↦
    htop t (top_le_iff.mp (h ▸ (inf_le_right : y ≤ φ.1) t))
  have hl : (daniellIntegral I ⟨x, hx⟩ : EReal) ≤ lowerIntegral I y := by
    rw [coe_daniellIntegral_eq_lowerIntegral]; exact lowerIntegral_mono I hxy
  have hu_b : upperIntegral I y ≤ (daniellIntegral I ⟨x, hx⟩ : EReal) := by
    rw [hIy₀, coe_daniellIntegral_eq_upperIntegral]; exact upperIntegral_mono I hy_le
  have hIy_le := lowerIntegral_le_upperIntegral hT₀ hI y
  have hU_eq : upperIntegral I y = (daniellIntegral I ⟨x, hx⟩ : EReal) :=
    le_antisymm hu_b (hl.trans hIy_le)
  have hL_eq : lowerIntegral I y = (daniellIntegral I ⟨x, hx⟩ : EReal) :=
    le_antisymm (hIy_le.trans hu_b) hl
  have hym : y ∈ integrableClass I := mem_integrableClass_iff.mpr
    ⟨hL_eq.trans hU_eq.symm, hU_eq ▸ EReal.coe_ne_bot _, hU_eq ▸ EReal.coe_ne_top _⟩
  have hIy : daniellIntegral I ⟨y, hym⟩ = daniellIntegral I ⟨x, hx⟩ := by
    rw [daniellIntegral_def, hU_eq, EReal.toReal_coe]
  have hy_T2 : y ∈ seqDecClass I := mem_seqDecClass_iff.mpr ⟨hym, u', hy_dec⟩
  let z := fnSub y x
  have hz0 : 0 ≤ z := fnSub_nonneg_of_le hxy
  have hzm : z ∈ integrableClass I := integrableClass_sub_mem hT₀ hI hym hx
  have hz_abs : fnAbs z ∈ integrableClass I := by rw [fnAbs_of_nonneg hz0]; exact hzm
  have hz_null : IsNullFn I z := by
    refine isNullFn_iff.mpr ⟨hzm, hz_abs, ?_⟩
    have hsub : (⟨fnAbs z, hz_abs⟩ : integrableClass I) = ⟨z, hzm⟩ :=
      Subtype.ext (fnAbs_of_nonneg hz0)
    rw [hsub, daniellIntegral_sub hT₀ hI ⟨y, hym⟩ ⟨x, hx⟩, hIy, sub_self]
  refine ⟨y, hy_T2, z, hz0, hz_null, funext fun t ↦ ?_, hIy.symm⟩
  have hxyt : x t ≤ y t := hxy t
  have hnt := hy_ntop t
  dsimp only [z]; rw [fnSub_apply, fnSub_apply]
  induction hyt_eq : y t with
  | top => exact absurd hyt_eq hnt
  | bot => rw [hyt_eq] at hxyt; rw [le_bot_iff.mp hxyt]; simp
  | coe ry =>
    rw [hyt_eq] at hxyt
    induction hxt_eq : x t with
    | top => rw [hxt_eq] at hxyt; exact absurd hxyt (not_le_of_gt (EReal.coe_lt_top ry))
    | bot => simp [erealSub_def, EReal.coe_ne_bot]
    | coe rx => rw [erealSub_coe_coe, erealSub_coe_coe]; congr 1; ring

/-- Counterexample on `Fin 2` with constant real functions and `I = 0` showing that `x 0 = ⊤`,
`x 1 = ⊥` belongs to `ℒ` yet admits no global representation `x = fnSub y z` with `y ∈ T₂` and
`0 ≤ z` under `∞ - ∞ = 0`. -/
theorem exists_counterexample_thm_char :
    ∃ (T₀ : Set (Fin 2 → EReal)) (I : T₀ → ℝ),
      IsExtendedVectorLattice T₀ ∧ IsIIntegral T₀ I ∧
      ∃ x : Fin 2 → EReal, x ∈ integrableClass I ∧
        ¬∃ y ∈ seqDecClass I, ∃ z : Fin 2 → EReal,
          0 ≤ z ∧ IsNullFn I z ∧ x = fnSub y z := by
  let S : Set (Fin 2 → ℝ) := {f | ∀ i, f i = f 0}
  let T₀ : Set (Fin 2 → EReal) := realToERealFn '' S
  have hT₀ : IsExtendedVectorLattice T₀ :=
    isExtendedVectorLattice_image_realToERealFn (fun _ ↦ rfl)
      (fun _ _ hf hg i ↦ by simp [hf i, hg i]) (fun _ _ hf i ↦ by simp [hf i])
      (fun _ _ hf hg i ↦ by simp [hf i, hg i]) (fun _ _ hf hg i ↦ by simp [hf i, hg i])
  let I : T₀ → ℝ := fun _ ↦ 0
  have hI : IsIIntegral T₀ I :=
    ⟨fun _ _ _ _ _ ↦ by simp [I], fun _ _ ↦ tendsto_const_nhds, fun _ _ ↦ le_rfl⟩
  have hI₁_zero : ∀ φ : seqIncClass T₀, seqIntegral I φ = 0 := fun φ ↦ by
    rw [seqIntegral_def]; simp [I]
  have htop_T1 : (fun _ : Fin 2 ↦ (⊤ : EReal)) ∈ seqIncClass T₀ := by
    let u : ℕ → T₀ := fun n ↦
      ⟨realToERealFn (fun _ ↦ (n : ℝ)), ⟨fun _ ↦ (n : ℝ), fun _ ↦ rfl, rfl⟩⟩
    refine mem_seqIncClass_iff.mpr ⟨u, fun m n hmn _ ↦ by simpa [u] using hmn, fun _ ↦ ?_⟩
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦
        ⟨⌈b⌉₊, fun n hn ↦ (Nat.le_ceil b).trans (Nat.cast_le.mpr hn)⟩
    exact (EReal.tendsto_coe_atTop.comp hnat).congr fun _ ↦ (realToERealFn_apply _ _).symm
  have hU_zero : ∀ w : Fin 2 → EReal, upperIntegral I w = 0 := fun w ↦
    le_antisymm ((upperIntegral_le_seqIntegral I ⟨_, htop_T1⟩ fun _ ↦ le_top).trans_eq
      (hI₁_zero _)) (le_upperIntegral_iff.mpr fun φ _ ↦ (hI₁_zero φ).ge)
  let x : Fin 2 → EReal := ![⊤, ⊥]
  have hx : x ∈ integrableClass I := by
    rw [mem_integrableClass_iff, lowerIntegral_def, hU_zero, hU_zero, neg_zero]
    exact ⟨rfl, EReal.coe_ne_bot 0, EReal.coe_ne_top 0⟩
  have hT1_const : ∀ φ : seqIncClass T₀, φ.1 0 = φ.1 1 := fun φ ↦ by
    let u := (mem_seqIncClass_iff.mp φ.2).choose
    have hu := (mem_seqIncClass_iff.mp φ.2).choose_spec
    have heq : (fun n ↦ (u n).1 0) = fun n ↦ (u n).1 1 := by
      ext n; obtain ⟨f, hf, huf⟩ := (u n).2; rw [← huf]; simp [hf 1]
    exact tendsto_nhds_unique (hu.2 0) (heq ▸ hu.2 1)
  refine ⟨T₀, I, hT₀, hI, x, hx, ?_⟩
  rintro ⟨y, hy, z, hz0, _, hxeq⟩
  obtain ⟨_, u, hu⟩ := mem_seqDecClass_iff.mp hy
  have hy_const : y 0 = y 1 := by
    have heq : (fun n ↦ (u n).1 0) = fun n ↦ (u n).1 1 := funext fun n ↦ hT1_const (u n)
    exact tendsto_nhds_unique (hu.2 0) (heq ▸ hu.2 1)
  have hx0 := congrFun hxeq 0
  have hx1 := congrFun hxeq 1
  simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, fnSub_apply] at hx0 hx1
  have hz0_0 : 0 ≤ z 0 := hz0 0
  have hy0_top : y 0 = ⊤ := by
    induction hy0 : y 0 with
    | top => rfl
    | bot =>
      rw [hy0] at hx0
      induction hz0' : z 0 <;> simp [hz0', erealSub_def, erealAdd_def] at hx0
    | coe r =>
      rw [hy0] at hx0
      induction hz0' : z 0 with
      | bot => rw [hz0'] at hz0_0; exact absurd hz0_0 (by decide)
      | coe s => rw [hz0', erealSub_coe_coe] at hx0; exact absurd hx0 (EReal.coe_ne_top _).symm
      | top => rw [hz0'] at hx0; simp [erealSub_def] at hx0
  rw [← hy_const, hy0_top] at hx1
  induction hz1 : z 1 <;> simp [hz1, erealSub_def, erealAdd_def] at hx1

end Papers.arxiv_2211_14964
