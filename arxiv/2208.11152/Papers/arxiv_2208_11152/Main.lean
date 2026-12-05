module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, "Strong XOR Lemma for
   Communication with Bounded Rounds", arXiv:2208.11152, https://arxiv.org/abs/2208.11152.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11152.Induction
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems (`intro.tex`, `setup.tex`)

This module proves the headline theorems of Huacheng Yu, *Strong XOR Lemma for Communication with
Bounded Rounds* (`arXiv:2208.11152`):

* `thm_main` (Theorem 2, `intro.tex:67-81`, `setup.tex:146-180`): distributional strong XOR lemma
  for $r$-round communication protocols (`r ≥ 1`, `n ≥ 2`).
* `thm_main_ge_two`: exact `r ≥ 2` specialization matching the printed statement
  `α < r ^ (-c r)`.
* `thm_main_nondist` (Theorem 1, `intro.tex:43-50`, `setup.tex:18-27`): non-distributional
  randomized $r$-round strong XOR lemma proved via `thm_main`, Yao's minimax
  (`Cslib.RandomizedCost.ecomplexity_le_of_forall_distributionalComplexity_le`), and majority
  parallel amplification (`Cslib.RandomizedCost.ecomplexityFun_le_two_mul_mul`).
-/

public section

namespace Papers.arxiv_2208_11152

open Finset Cslib Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Message-Type Equivalence Transport for `GenProtocol` -/

section MsgTransport

universe u v w₁ w₂

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
  {r : ℕ} {Msg : Fin (r + 1) → Type w₁} {Msg' : Fin (r + 1) → Type w₂}
  [∀ i, Fintype (Msg i)] [∀ i, Fintype (Msg' i)]

/-- Map a `GenProtocol` along coordinatewise equivalences on message types. -/
noncomputable def mapMsgProtocol (π : GenProtocol X Y r Msg) (e : ∀ i, Msg i ≃ Msg' i) :
    GenProtocol X Y r Msg' :=
  π.map fun q => (q.1, q.2.1, fun i => e i (q.2.2 i))

/-- Coordinatewise transcript equivalence induced by `e : ∀ i, Msg i ≃ Msg' i`. -/
private def transcriptEquiv (e : ∀ i, Msg i ≃ Msg' i) :
    Transcript r Msg ≃ Transcript r Msg' :=
  Equiv.piCongrRight e

omit [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)] [∀ i, Fintype (Msg' i)] in
/-- Pointwise mass of `mapMsgProtocol`. -/
private theorem mapMsgProtocol_apply (π : GenProtocol X Y r Msg) (e : ∀ i, Msg i ≃ Msg' i)
    (x : X) (y : Y) (m : Transcript r Msg) :
    mapMsgProtocol π e (x, y, transcriptEquiv e m) = π (x, y, m) := by
  classical
  unfold mapMsgProtocol
  rw [PMF.map_apply, tsum_eq_single (x, y, m)]
  · exact ite_eq_left (Prod.ext rfl (Prod.ext rfl (funext fun _ => rfl)))
  · intro q hq
    rw [ite_eq_right]
    intro heq
    apply hq
    rcases Prod.mk.inj heq with ⟨hx, hym⟩
    rcases Prod.mk.inj hym with ⟨hy, hm⟩
    exact Prod.ext hx.symm (Prod.ext hy.symm ((transcriptEquiv e).injective hm.symm))

omit [Fintype X] [Fintype Y] [∀ i, Fintype (Msg i)] [∀ i, Fintype (Msg' i)] in
/-- `mapMsgProtocol` preserves `HasRectProp`. -/
private theorem hasRectProp_mapMsgProtocol (π : GenProtocol X Y r Msg) (μ : PMF (X × Y))
    (e : ∀ i, Msg i ≃ Msg' i) (hrect : HasRectProp π μ) :
    HasRectProp (mapMsgProtocol π e) μ := by
  rcases hrect with ⟨g₁, g₂, hg₁, hg₂, hfac⟩
  refine ⟨fun x m' => g₁ x ((transcriptEquiv e).symm m'),
    fun y m' => g₂ y ((transcriptEquiv e).symm m'),
    fun _ _ => hg₁ _ _, fun _ _ => hg₂ _ _, fun x y m' => ?_⟩
  have h1 : mapMsgProtocol π e (x, y, m') = π (x, y, (transcriptEquiv e).symm m') := by
    have := mapMsgProtocol_apply π e x y ((transcriptEquiv e).symm m')
    simpa only [Equiv.apply_symm_apply] using this
  rw [h1, hfac]

/-- `mapMsgProtocol` preserves `probEq` on message-0, round-`i` messages, and prefixes. -/
private theorem mapMsgProtocol_standardizeWeight (π : GenProtocol X Y r Msg) (μ : PMF (X × Y))
    (e : ∀ i, Msg i ≃ Msg' i) (x : X) (y : Y) (m : Transcript r Msg) :
    standardizeWeight (mapMsgProtocol π e) μ x y (transcriptEquiv e m) =
      standardizeWeight π μ x y m := by
  have h0 : probEq (mapMsgProtocol π e) (fun q => q.2.2 0) (transcriptEquiv e m 0) =
      probEq π (fun q => q.2.2 0) (m 0) := by
    unfold mapMsgProtocol
    rw [probEq_map]
    exact probEq_congr π fun q => (e 0).injective.eq_iff
  have hpref : ∀ (i : Fin (r + 1)) (q : X × Y × Transcript r Msg),
      msgLt (fun j => e j (q.2.2 j)) i = msgLt (transcriptEquiv e m) i ↔
        msgLt q.2.2 i = msgLt m i := fun i q => by
    constructor
    · intro h; funext j; exact (e _).injective (congrFun h j)
    · intro h; funext j; exact congrArg (e _) (congrFun h j)
  have hA : ∀ i : Fin (r + 1),
      condProbEq (mapMsgProtocol π e) (fun q => q.2.2 i)
          (fun q => (q.1, msgLt q.2.2 i)) (transcriptEquiv e m i)
          (x, msgLt (transcriptEquiv e m) i) =
        condProbEq π (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i)) (m i) (x, msgLt m i) := by
    intro i
    unfold mapMsgProtocol
    rw [condProbEq_map, condProbEq_eq_div, condProbEq_eq_div]
    congr 1
    · exact probEq_congr π fun q => by
        have hi : transcriptEquiv e m i = e i (m i) := rfl
        simp only [Function.comp_def, Prod.mk.injEq, hi, (e i).injective.eq_iff, hpref]
    · exact probEq_congr π fun q => by simp only [Function.comp_def, Prod.mk.injEq, hpref]
  have hB : ∀ i : Fin (r + 1),
      condProbEq (mapMsgProtocol π e) (fun q => q.2.2 i)
          (fun q => (q.2.1, msgLt q.2.2 i)) (transcriptEquiv e m i)
          (y, msgLt (transcriptEquiv e m) i) =
        condProbEq π (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
          (m i) (y, msgLt m i) := by
    intro i
    unfold mapMsgProtocol
    rw [condProbEq_map, condProbEq_eq_div, condProbEq_eq_div]
    congr 1
    · exact probEq_congr π fun q => by
        have hi : transcriptEquiv e m i = e i (m i) := rfl
        simp only [Function.comp_def, Prod.mk.injEq, hi, (e i).injective.eq_iff, hpref]
    · exact probEq_congr π fun q => by simp only [Function.comp_def, Prod.mk.injEq, hpref]
  rw [standardizeWeight_eq, standardizeWeight_eq, h0]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · exact hA i
  · exact hB i
  · rfl

/-- `mapMsgProtocol` preserves `thetaCostAt`, `chiSqCostAAt`, and `chiSqCostBAt`. -/
private theorem mapMsgProtocol_costs_at (π : GenProtocol X Y r Msg) (μ : PMF (X × Y))
    (e : ∀ i, Msg i ≃ Msg' i) (x : X) (y : Y) (m : Transcript r Msg) :
    thetaCostAt (mapMsgProtocol π e) μ x y (transcriptEquiv e m) = thetaCostAt π μ x y m ∧
    chiSqCostAAt (mapMsgProtocol π e) μ x y (transcriptEquiv e m) = chiSqCostAAt π μ x y m ∧
    chiSqCostBAt (mapMsgProtocol π e) μ x y (transcriptEquiv e m) = chiSqCostBAt π μ x y m := by
  have heq_tr : ∀ q : X × Y × Transcript r Msg,
      (fun i => e i (q.2.2 i)) = transcriptEquiv e m ↔ q.2.2 = m := fun q =>
    (transcriptEquiv e).injective.eq_iff
  refine ⟨?_, ?_, ?_⟩
  · rw [thetaCostAt_eq, thetaCostAt_eq, mapMsgProtocol_apply, mapMsgProtocol_standardizeWeight]
  · rw [chiSqCostAAt_eq, chiSqCostAAt_eq]
    congr 1
    unfold mapMsgProtocol
    rw [condProbEq_map, condProbEq_eq_div, condProbEq_eq_div]
    congr 1
    · exact probEq_congr π fun q => by simp only [Function.comp_def, Prod.mk.injEq, heq_tr]
    · exact probEq_congr π fun q => by simp only [Function.comp_def, Prod.mk.injEq, heq_tr]
  · rw [chiSqCostBAt_eq, chiSqCostBAt_eq]
    congr 1
    unfold mapMsgProtocol
    rw [condProbEq_map, condProbEq_eq_div, condProbEq_eq_div]
    congr 1
    · exact probEq_congr π fun q => by simp only [Function.comp_def, Prod.mk.injEq, heq_tr]
    · exact probEq_congr π fun q => by simp only [Function.comp_def, Prod.mk.injEq, heq_tr]

/-- `mapMsgProtocol` preserves `phi` and `expectedAdvOn` on `Set.univ`. -/
private theorem mapMsgProtocol_phi_and_adv {n : ℕ} {C_A C_B α c : ℝ}
    (π : GenProtocol (Fin n → X) (Fin n → Y) r Msg) (μ : PMF (X × Y)) (f : X → Y → Bool)
    (e : ∀ i, Msg i ≃ Msg' i) :
    expectedAdvOn (mapMsgProtocol π e) (fun q => xorFun f n q.1 q.2.1) (fun q => q.2.2) Set.univ =
      expectedAdvOn π (fun q => xorFun f n q.1 q.2.1) (fun q => q.2.2) Set.univ ∧
    phi C_A C_B α c (mapMsgProtocol π e).toView μ f Set.univ =
      phi C_A C_B α c π.toView μ f Set.univ := by
  have hadv : expectedAdvOn (mapMsgProtocol π e) (fun q => xorFun f n q.1 q.2.1)
      (fun q => q.2.2) Set.univ =
      expectedAdvOn π (fun q => xorFun f n q.1 q.2.1) (fun q => q.2.2) Set.univ := by
    rw [expectedAdvOn_eq_div _ _ _ (by rw [evProb_univ]; exact zero_lt_one),
      expectedAdvOn_eq_div _ _ _ (by rw [evProb_univ]; exact zero_lt_one),
      evProb_univ, evProb_univ, div_one, div_one, weightedAdvOn_eq_sum_abs,
      weightedAdvOn_eq_sum_abs]
    refine Fintype.sum_equiv (transcriptEquiv e).symm _ _ fun m' => ?_
    have hm : transcriptEquiv e ((transcriptEquiv e).symm m') = m' :=
      (transcriptEquiv e).apply_symm_apply m'
    rw [probEqOn_univ, probEqOn_univ, probEqOn_univ, probEqOn_univ]
    unfold mapMsgProtocol
    rw [probEq_map, probEq_map]
    congr 1; congr 1
    · congr 1
      refine probEq_congr π fun q => by
        simp only [Function.comp_def, Prod.mk.injEq]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (transcriptEquiv e).injective (h2.trans hm.symm)⟩,
          fun ⟨h1, h2⟩ => ⟨h1, by rw [h2]; exact hm⟩⟩
    · refine probEq_congr π fun q => by
        simp only [Function.comp_def]
        exact ⟨fun h2 => (transcriptEquiv e).injective (h2.trans hm.symm),
          fun h2 => by rw [h2]; exact hm⟩
  have hth : thetaCostView (mapMsgProtocol π e).toView (prodDist μ n) Set.univ =
      thetaCostView π.toView (prodDist μ n) Set.univ := by
    rw [thetaCostView_eq, thetaCostView_eq, GenProtocol.toView_toGenProtocol,
      GenProtocol.toView_toGenProtocol, expectCond_univ, expectCond_univ]
    simp only [GenProtocol.toView_law, GenProtocol.toView_xOf, GenProtocol.toView_yOf,
      GenProtocol.toView_mOf]
    change expect (π.map fun q => (q.1, q.2.1, fun i => e i (q.2.2 i))) _ = _
    rw [expect_map, expect_eq_sum, expect_eq_sum]
    exact Finset.sum_congr rfl fun q _ =>
      congrArg ((π q).toReal * ·) (mapMsgProtocol_costs_at π (prodDist μ n) e q.1 q.2.1 q.2.2).1
  have hA : chiSqCostAView (mapMsgProtocol π e).toView (prodDist μ n) Set.univ =
      chiSqCostAView π.toView (prodDist μ n) Set.univ := by
    rw [chiSqCostAView_eq, chiSqCostAView_eq, GenProtocol.toView_toGenProtocol,
      GenProtocol.toView_toGenProtocol, expectCond_univ, expectCond_univ]
    simp only [GenProtocol.toView_law, GenProtocol.toView_xOf, GenProtocol.toView_yOf,
      GenProtocol.toView_mOf]
    change expect (π.map fun q => (q.1, q.2.1, fun i => e i (q.2.2 i))) _ = _
    rw [expect_map, expect_eq_sum, expect_eq_sum]
    exact Finset.sum_congr rfl fun q _ =>
      congrArg ((π q).toReal * ·) (mapMsgProtocol_costs_at π (prodDist μ n) e q.1 q.2.1 q.2.2).2.1
  have hB : chiSqCostBView (mapMsgProtocol π e).toView (prodDist μ n) Set.univ =
      chiSqCostBView π.toView (prodDist μ n) Set.univ := by
    rw [chiSqCostBView_eq, chiSqCostBView_eq, GenProtocol.toView_toGenProtocol,
      GenProtocol.toView_toGenProtocol, expectCond_univ, expectCond_univ]
    simp only [GenProtocol.toView_law, GenProtocol.toView_xOf, GenProtocol.toView_yOf,
      GenProtocol.toView_mOf]
    change expect (π.map fun q => (q.1, q.2.1, fun i => e i (q.2.2 i))) _ = _
    rw [expect_map, expect_eq_sum, expect_eq_sum]
    exact Finset.sum_congr rfl fun q _ =>
      congrArg ((π q).toReal * ·) (mapMsgProtocol_costs_at π (prodDist μ n) e q.1 q.2.1 q.2.2).2.2
  refine ⟨hadv, ?_⟩
  rw [phi_eq, phi_eq, phiCost_eq, phiCost_eq, phiAdv_eq, phiAdv_eq, hth, hA, hB]
  simp only [GenProtocol.toView_law, GenProtocol.toView_xOf, GenProtocol.toView_yOf,
    GenProtocol.toView_mOf, hadv]

end MsgTransport

/-! ### Theorem `thm_main` (Distributional Strong XOR Lemma, `intro.tex:67-81`) -/

section DistributionalXOR

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

/-- Multi-step induction applying `lem_induction` `m` times from `m + 1` copies down to `1` copy
while keeping message types in `Type u`. -/
private theorem induct_potential {r : ℕ} (hr : 2 ≤ r) {C_A C_B α : ℝ} (hα0 : 0 < α)
    (hα_ub : α < (r : ℝ) ^ (-(cMain * (r : ℝ))))
    (hCA : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C_A)
    (hCB : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C_B)
    (μ : PMF (X × Y)) (f : X → Y → Bool)
    (hsuc_f : maxSuccessProb μ f C_A C_B r ≤ 1 / 2 + α / 2) :
    ∀ (m : ℕ) (Msg : Fin (r + 1) → Type u) [∀ i, Fintype (Msg i)]
      (π : GenProtocol (Fin (m + 1) → X) (Fin (m + 1) → Y) r Msg)
      (V : Set ((Fin (m + 1) → X) × (Fin (m + 1) → Y) × Transcript r Msg)),
      (Msg (Fin.last r) ≃ Bool) →
      HasRectProp π (prodDist μ (m + 1)) →
      IsRectEvent π.toView V →
      (2 : ℝ) ^ (-12 : ℤ) ≤ evProb π V →
      0 < expectedAdvOn π (fun p => xorFun f (m + 1) p.1 p.2.1) (fun p => p.2.2) V →
      ∃ (Msg₁ : Fin (r + 1) → Type u) (_ : ∀ i, Fintype (Msg₁ i))
        (π₁ : GenProtocol (Fin 1 → X) (Fin 1 → Y) r Msg₁)
        (V₁ : Set ((Fin 1 → X) × (Fin 1 → Y) × Transcript r Msg₁)),
        HasRectProp π₁ (prodDist μ 1) ∧
        (2 : ℝ) ^ (-12 : ℤ) ≤ evProb π₁ V₁ ∧
        0 < expectedAdvOn π₁ (fun p => xorFun f 1 p.1 p.2.1) (fun p => p.2.2) V₁ ∧
        phi C_A C_B α cMain π₁.toView μ f V₁ ≤
          phi C_A C_B α cMain π.toView μ f V - (m : ℝ) * (1 / 16) * Real.logb 2 (1 / α)
  | 0, Msg, _, π, V, _, hrect, _, hVpos, hVadv =>
    ⟨Msg, inferInstance, π, V, hrect, hVpos, hVadv, by simp⟩
  | m + 1, Msg, _, π, V, eLast, hrect, hVrect, hVpos, hVadv => by
    obtain ⟨π_new, V_new, hrect', hVrect', hVpos', hVadv', hdrop⟩ :=
      lem_induction hr hα0 hα_ub hCA hCB π μ f eLast hsuc_f hrect hVrect hVpos hVadv
    have eLast' : MsgLt X r Msg (Fin.last r) ≃ Bool :=
      (msgLtLastEquiv (by omega : 1 ≤ r)).trans eLast
    obtain ⟨Msg₁, hF₁, π₁, V₁, hrect₁, hVpos₁, hVadv₁, hdrop₁⟩ :=
      induct_potential hr hα0 hα_ub hCA hCB μ f hsuc_f m (MsgLt X r Msg) π_new V_new eLast'
        hrect' hVrect' hVpos' hVadv'
    refine ⟨Msg₁, hF₁, π₁, V₁, hrect₁, hVpos₁, hVadv₁, ?_⟩
    push_cast
    linarith

omit [Fintype X] [Fintype Y] in
/-- Sign-product factorization of `xorFun`. -/
private theorem signVal_xorFun (f : X → Y → Bool) :
    ∀ (n : ℕ) (x : Fin n → X) (y : Fin n → Y),
      Cslib.BitString.signVal (xorFun f n x y) =
        ∏ i : Fin n, Cslib.BitString.signVal (f (x i) (y i))
  | 0, _, _ => by simp [xorFun_zero, Cslib.BitString.signVal]
  | n + 1, x, y => by
    rw [xorFun_succ_last, Fin.prod_univ_castSucc]
    have ih := signVal_xorFun f n (fun i => x i.castSucc) (fun i => y i.castSucc)
    have hxor : ∀ a b : Bool,
        Cslib.BitString.signVal (xor a b) =
          Cslib.BitString.signVal a * Cslib.BitString.signVal b := by
      intro a b; cases a <;> cases b <;> simp [Cslib.BitString.signVal]
    rw [hxor, ih]

/-- 1-round case of Theorem `thm_main`: under `Definition 2.1` (`r = 1`), Bob sends no messages so
the correlation of any 1-round protocol for `f^{⊕n}` factors into the `n`-th power of the
1-round single-copy correlation. -/
private theorem thm_main_one {n : ℕ} (hn : 2 ≤ n) {C_A C_B α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hCA1 : 1 ≤ C_A) (hCB0 : 0 ≤ C_B)
    (μ : PMF (X × Y)) (f : X → Y → Bool)
    (hsuc : maxSuccessProb μ f C_A C_B 1 ≤ 1 / 2 + α / 2) :
    maxSuccessProb (prodDist μ n) (xorFun f n)
      ((2 : ℝ) ^ (-8 : ℤ) * (1 : ℝ)⁻¹ * (n : ℝ) * C_A)
      ((2 : ℝ) ^ (-8 : ℤ) * (1 : ℝ)⁻¹ * (n : ℝ) * C_B) 1 ≤
      1 / 2 + α ^ ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ)) / 2 := by
  classical
  have hTA_nn : 0 ≤ (2 : ℝ) ^ (-8 : ℤ) * (1 : ℝ)⁻¹ * (n : ℝ) * C_A := by positivity
  have hTB_nn : 0 ≤ (2 : ℝ) ^ (-8 : ℤ) * (1 : ℝ)⁻¹ * (n : ℝ) * C_B := by positivity
  -- Optimal 1-round protocol achieves correlation `∑ x, |∑ y, μ(x,y) signVal(f x y)|`.
  let rowSum (x : X) : ℝ := ∑ y : Y, (μ (x, y)).toReal * Cslib.BitString.signVal (f x y)
  let bestBit (x : X) : Bool := decide (rowSum x < 0)
  let p₁ : DetRoundProtocol X Y 1 :=
    { aliceSend := fun _ x _ => [bestBit x]
      bobSend := fun _ _ _ => []
      alphabet := fun _ _ => {[false], [true]}
      alphabet_isPrefixFree := fun _ _ u hu v hv hpre => by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp at hpre ⊢
      aliceSend_mem := fun _ _ x _ => by cases bestBit x <;> simp
      bobSend_mem := fun i _ _ hi => by omega
      output := fun h => h 0 == [true] }
  have hp₁_cost : p₁.HasRoundCost C_A C_B :=
    ⟨fun _ _ _ _ => by simp [p₁, hCA1], fun i hi _ _ => by omega⟩
  have hp₁_run : ∀ x y, p₁.run x y = bestBit x := fun x y => by
    have ht0 : p₁.transcript x y 0 = [bestBit x] := by
      rw [DetRoundProtocol.transcript_apply]; simp [p₁]
    rw [DetRoundProtocol.run_eq]
    change (p₁.transcript x y 0 == [true]) = _
    rw [ht0]; cases bestBit x <;> rfl
  have hsingle_corr : (∑ x : X, |rowSum x|) ≤ α := by
    have hcorr : 2 * p₁.sucProb μ f - 1 = ∑ x : X, |rowSum x| := by
      rw [DetRoundProtocol.sucProb_eq_evProb]
      rw [evProb_eq_sum, ← Cslib.Probability.PMF.sum_toReal μ, Finset.mul_sum,
        ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Set.mem_ofPred_eq]
      have hterm : (∑ y : Y, (2 * (if p₁.run x y = f x y then (μ (x, y)).toReal else 0) -
          (μ (x, y)).toReal)) = Cslib.BitString.signVal (bestBit x) * rowSum x := by
        dsimp only [rowSum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hp₁_run]
        cases bestBit x <;> cases f x y <;> simp [Cslib.BitString.signVal] <;> ring
      rw [hterm]
      by_cases hneg : rowSum x < 0
      · simp [bestBit, hneg, Cslib.BitString.signVal, abs_of_neg hneg]
      · simp [bestBit, hneg, Cslib.BitString.signVal, abs_of_nonneg (not_lt.mp hneg)]
    have hle := (det_sucProb_le_maxSuccessProb p₁ hp₁_cost).trans hsuc
    linarith
  -- Any deterministic 1-round protocol for `f^{⊕n}` outputs a function of `x` alone.
  rw [maxSuccessProb_le_iff hTA_nn hTB_nn]
  intro p _
  have htr_indep : ∀ (x : Fin n → X) (y₁ y₂ : Fin n → Y),
      p.transcript x y₁ = p.transcript x y₂ := by
    intro x y₁ y₂
    funext i
    have hi0 : i.val = 0 := by omega
    rw [DetRoundProtocol.transcript_apply, DetRoundProtocol.transcript_apply,
      ite_eq_left (by omega : i.val % 2 = 0), ite_eq_left (by omega : i.val % 2 = 0)]
    exact congrArg (p.aliceSend i x) (funext fun j => absurd j.isLt (by omega))
  have hcorr_n :
      2 * p.sucProb (prodDist μ n) (xorFun f n) - 1 ≤ (∑ x : X, |rowSum x|) ^ n := by
    have hfactor : ∀ x : Fin n → X,
        (∑ y : Fin n → Y, (prodDist μ n (x, y)).toReal *
          Cslib.BitString.signVal (xorFun f n x y)) = ∏ i : Fin n, rowSum (x i) := by
      intro x
      have hrew : ∀ y : Fin n → Y, (prodDist μ n (x, y)).toReal *
          Cslib.BitString.signVal (xorFun f n x y) =
          ∏ i : Fin n, ((μ (x i, y i)).toReal * Cslib.BitString.signVal (f (x i) (y i))) := by
        intro y
        rw [prodDist_apply_toReal, signVal_xorFun, Finset.prod_mul_distrib]
      simp_rw [hrew]
      exact (Fintype.prod_sum fun i y_i =>
        (μ (x i, y_i)).toReal * Cslib.BitString.signVal (f (x i) y_i)).symm
    by_cases hY : Nonempty Y
    · obtain ⟨y₀⟩ := hY
      let y0Vec : Fin n → Y := fun _ => y₀
      have hrun_eq : ∀ x y, p.run x y = p.run x y0Vec := fun x y => by
        rw [DetRoundProtocol.run_eq, DetRoundProtocol.run_eq, htr_indep x y y0Vec]
      have hcorr_eq : 2 * p.sucProb (prodDist μ n) (xorFun f n) - 1 =
          ∑ x : Fin n → X, Cslib.BitString.signVal (p.run x y0Vec) *
            (∏ i : Fin n, rowSum (x i)) := by
        rw [DetRoundProtocol.sucProb_eq_evProb]
        rw [evProb_eq_sum, ← Cslib.Probability.PMF.sum_toReal (prodDist μ n), Finset.mul_sum,
          ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← hfactor x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Set.mem_ofPred_eq, hrun_eq x y]
        cases p.run x y0Vec <;> cases xorFun f n x y <;> simp [Cslib.BitString.signVal] <;> ring
      rw [hcorr_eq]
      calc
        ∑ x : Fin n → X, Cslib.BitString.signVal (p.run x y0Vec) * ∏ i : Fin n, rowSum (x i)
          ≤ ∑ x : Fin n → X, |Cslib.BitString.signVal (p.run x y0Vec) *
              ∏ i : Fin n, rowSum (x i)| := Finset.sum_le_sum fun _ _ => le_abs_self _
        _ = ∑ x : Fin n → X, ∏ i : Fin n, |rowSum (x i)| := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [abs_mul, Cslib.BitString.abs_signVal, one_mul, Finset.abs_prod]
        _ = (∑ x : X, |rowSum x|) ^ n := by
            rw [← Fintype.prod_sum (fun (_ : Fin n) (x : X) => |rowSum x|),
              Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · have hemp : IsEmpty (X × Y) := ⟨fun q => hY ⟨q.2⟩⟩
      exfalso; exact absurd μ.tsum_coe (by simp [tsum_empty])
  have hpow_le : (∑ x : X, |rowSum x|) ^ n ≤ α ^ ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ)) := by
    calc
      (∑ x : X, |rowSum x|) ^ n ≤ α ^ n :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hsingle_corr n
      _ = α ^ (n : ℝ) := (Real.rpow_natCast α n).symm
      _ ≤ α ^ ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hα0 hα1.le (by
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
          have h1 : (2 : ℝ) ^ (-12 : ℤ) ≤ 1 := by norm_num
          nlinarith only [hn0, h1])
  have h1 : 2 * p.sucProb (prodDist μ n) (xorFun f n) - 1 ≤
      α ^ ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ)) := hcorr_n.trans hpow_le
  generalize α ^ ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ)) = A at h1 ⊢
  linarith only [h1]

/-- Theorem 2 (`thm_main`, `intro.tex:67-81`, `setup.tex:146-180`): Distributional strong XOR lemma
for bounded-round communication (`r ≥ 1`, `n ≥ 2`). -/
theorem thm_main {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n)
    {C_A C_B α : ℝ} (hα0 : 0 < α)
    (hα_ub : α < ((max 2 r : ℕ) : ℝ) ^ (-(cMain * (r : ℝ))))
    (hCA : 2 * cMain * Real.logb 2 (((max 2 r : ℕ) : ℝ) / α) ≤ C_A)
    (hCB : 2 * cMain * Real.logb 2 (((max 2 r : ℕ) : ℝ) / α) ≤ C_B)
    (μ : PMF (X × Y)) (f : X → Y → Bool)
    (hsuc : maxSuccessProb μ f C_A C_B r ≤ 1 / 2 + α / 2) :
    maxSuccessProb (prodDist μ n) (xorFun f n)
      ((2 : ℝ) ^ (-8 : ℤ) * (r : ℝ)⁻¹ * (n : ℝ) * C_A)
      ((2 : ℝ) ^ (-8 : ℤ) * (r : ℝ)⁻¹ * (n : ℝ) * C_B) r ≤
      1 / 2 + α ^ ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ)) / 2 := by
  by_cases hr1 : r = 1
  · subst hr1
    have hmax : ((max 2 1 : ℕ) : ℝ) = 2 := by norm_num
    rw [hmax] at hα_ub hCA hCB
    push_cast at hα_ub ⊢
    have hα1 : α < 1 := by
      have h1 : (2 : ℝ) ^ (-(cMain * (1 : ℝ))) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by rw [cMain_eq]; norm_num)
      exact hα_ub.trans h1
    have hlog_ge : (1 : ℝ) ≤ Real.logb 2 (2 / α) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
        (by rw [le_div_iff₀ hα0]; linarith)
    have hCA1 : 1 ≤ C_A := by rw [cMain_eq] at hCA; linarith
    have hCB0 : 0 ≤ C_B := by rw [cMain_eq] at hCB; linarith
    exact thm_main_one hn hα0 hα1 hCA1 hCB0 μ f hsuc
  · have hr2 : 2 ≤ r := by omega
    have hmax : ((max 2 r : ℕ) : ℝ) = (r : ℝ) := by
      have : max 2 r = r := Nat.max_eq_right hr2
      rw [this]
    rw [hmax] at hα_ub hCA hCB
    have hα1 : α < 1 := cMain_alpha_lt_one hr2 hα_ub
    have hlogα_gt : (16384 : ℝ) < Real.logb 2 (1 / α) :=
      cMain_log_alpha_gt_const hr2 hα0 hα_ub
    have hlogα_pos : 0 < Real.logb 2 (1 / α) := lt_trans (by norm_num) hlogα_gt
    have hCA_sub := cMain_budget_sub_ge hr2 hα0 hα_ub hCA
    have hCB_sub := cMain_budget_sub_ge hr2 hα0 hα_ub hCB
    have hCA_pos : 0 < C_A - cMain * Real.logb 2 ((r : ℝ) / α) :=
      lt_of_lt_of_le hlogα_pos hCA_sub.2
    have hCB_pos : 0 < C_B - cMain * Real.logb 2 ((r : ℝ) / α) :=
      lt_of_lt_of_le hlogα_pos hCB_sub.2
    have hCA_half : C_A / 2 ≤ C_A - cMain * Real.logb 2 ((r : ℝ) / α) := by linarith
    have hCB_half : C_B / 2 ≤ C_B - cMain * Real.logb 2 ((r : ℝ) / α) := by linarith
    have hlog_ra_nn : 0 ≤ Real.logb 2 ((r : ℝ) / α) :=
      le_trans hlogα_pos.le (cMain_log_r_div_alpha_bounds hr2 hα0 hα_ub).1
    have hCA0 : 0 ≤ C_A := by rw [cMain_eq] at hCA; linarith
    have hCB0 : 0 ≤ C_B := by rw [cMain_eq] at hCB; linarith
    set T_A : ℝ := (2 : ℝ) ^ (-8 : ℤ) * (r : ℝ)⁻¹ * (n : ℝ) * C_A
    set T_B : ℝ := (2 : ℝ) ^ (-8 : ℤ) * (r : ℝ)⁻¹ * (n : ℝ) * C_B
    have hTA0 : 0 ≤ T_A := by positivity
    have hTB0 : 0 ≤ T_B := by positivity
    rw [maxSuccessProb_le_iff hTA0 hTB0]
    intro p hcost
    by_contra hgt
    push Not at hgt
    set σ : ℝ := 2 * p.sucProb (prodDist μ n) (xorFun f n) - 1
    have hσ_gt : α ^ ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ)) < σ := by
      dsimp only [σ]
      have hgt' := hgt
      generalize α ^ ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ)) = A at hgt' ⊢
      linarith only [hgt']
    have hσ_pos : 0 < σ := lt_trans (Real.rpow_pos_of_pos hα0 _) hσ_gt
    have hsuc_p : 1 / 2 + σ / 2 ≤ p.sucProb (prodDist μ n) (xorFun f n) := by
      dsimp only [σ]; linarith
    -- Lift `p.toGenProtocolBoolLast (prodDist μ n)` to `Type u` for `induct_potential`.
    let π0 : GenProtocol (Fin n → X) (Fin n → Y) r p.msgTypeBoolLast :=
      p.toGenProtocolBoolLast (prodDist μ n)
    let Msg0 : Fin (r + 1) → Type u := fun i => ULift.{u} (p.msgTypeBoolLast i)
    let eLift : ∀ i, p.msgTypeBoolLast i ≃ Msg0 i := fun _ => Equiv.ulift.symm
    let πLift : GenProtocol (Fin n → X) (Fin n → Y) r Msg0 := mapMsgProtocol π0 eLift
    have hrect0 : HasRectProp π0 (prodDist μ n) :=
      p.toGenProtocolBoolLast_hasRectProp (prodDist μ n)
    have hrectLift : HasRectProp πLift (prodDist μ n) :=
      hasRectProp_mapMsgProtocol π0 (prodDist μ n) eLift hrect0
    obtain ⟨hadv_eq, hphi_eq⟩ := mapMsgProtocol_phi_and_adv (C_A := C_A) (C_B := C_B)
      (α := α) (c := cMain) π0 μ f eLift
    have hstd := lem_potential_standard p hr μ f hTA0 hTB0 hα0 hα1 hCA_pos hCB_pos hcost
      hσ_pos hsuc_p
    -- Simplify the standard-protocol upper bound (`setup.tex:150-156`).
    have hTA_div : T_A / (C_A - cMain * Real.logb 2 ((r : ℝ) / α)) ≤
        (2 : ℝ) ^ (-7 : ℤ) * (r : ℝ)⁻¹ * (n : ℝ) := by
      rw [div_le_iff₀ hCA_pos]
      have h1 : T_A = (2 : ℝ) ^ (-7 : ℤ) * (r : ℝ)⁻¹ * (n : ℝ) * (C_A / 2) := by
        dsimp only [T_A]; norm_num; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hCA_half (by positivity)
    have hTB_div : T_B / (C_B - cMain * Real.logb 2 ((r : ℝ) / α)) ≤
        (2 : ℝ) ^ (-7 : ℤ) * (r : ℝ)⁻¹ * (n : ℝ) := by
      rw [div_le_iff₀ hCB_pos]
      have h1 : T_B = (2 : ℝ) ^ (-7 : ℤ) * (r : ℝ)⁻¹ * (n : ℝ) * (C_B / 2) := by
        dsimp only [T_B]; norm_num; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hCB_half (by positivity)
    have hphi_ub : phi C_A C_B α cMain πLift.toView μ f Set.univ ≤
        (2 : ℝ) ^ (-7 : ℤ) * (n : ℝ) * Real.logb 2 (1 / α) + 32 * Real.logb 2 (1 / σ) := by
      rw [hphi_eq]
      have hr_split : (((r + 1) / 2 : ℕ) : ℝ) + ((r / 2 : ℕ) : ℝ) = (r : ℝ) := by
        exact_mod_cast (by omega : (r + 1) / 2 + r / 2 = r)
      have h1 : (((r + 1) / 2 : ℕ) : ℝ) *
          (T_A * Real.logb 2 (1 / α) / (C_A - cMain * Real.logb 2 ((r : ℝ) / α))) ≤
          (((r + 1) / 2 : ℕ) : ℝ) *
            ((2 : ℝ) ^ (-7 : ℤ) * (r : ℝ)⁻¹ * (n : ℝ) * Real.logb 2 (1 / α)) := by
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hTA_div hlogα_pos.le) (by positivity)
      have h2 : ((r / 2 : ℕ) : ℝ) *
          (T_B * Real.logb 2 (1 / α) / (C_B - cMain * Real.logb 2 ((r : ℝ) / α))) ≤
          ((r / 2 : ℕ) : ℝ) *
            ((2 : ℝ) ^ (-7 : ℤ) * (r : ℝ)⁻¹ * (n : ℝ) * Real.logb 2 (1 / α)) := by
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hTB_div hlogα_pos.le) (by positivity)
      have hsum : (((r + 1) / 2 : ℕ) : ℝ) *
            ((2 : ℝ) ^ (-7 : ℤ) * (r : ℝ)⁻¹ * (n : ℝ) * Real.logb 2 (1 / α)) +
          ((r / 2 : ℕ) : ℝ) *
            ((2 : ℝ) ^ (-7 : ℤ) * (r : ℝ)⁻¹ * (n : ℝ) * Real.logb 2 (1 / α)) =
          (2 : ℝ) ^ (-7 : ℤ) * (n : ℝ) * Real.logb 2 (1 / α) := by
        rw [← add_mul, hr_split]
        have hr0 : (r : ℝ) ≠ 0 := by positivity
        field_simp [hr0]
      linarith
    have hadv_pos : 0 < expectedAdvOn πLift (fun q => xorFun f n q.1 q.2.1)
        (fun q => q.2.2) Set.univ := by
      rw [hadv_eq]
      exact lt_of_lt_of_le hσ_pos
        (two_mul_sucProb_sub_one_le_expectedAdv p hr (prodDist μ n) (xorFun f n))
    -- Apply `(n - 1)`-fold induction via `induct_potential`.
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have eLast0 : Msg0 (Fin.last r) ≃ Bool :=
      Equiv.ulift.trans (Equiv.cast (p.msgTypeBoolLast_last hr))
    have hVrect0 : IsRectEvent πLift.toView Set.univ :=
      ⟨Set.univ, Set.univ, by ext q; simp⟩
    have hVpos0 : (2 : ℝ) ^ (-12 : ℤ) ≤ evProb πLift Set.univ := by
      rw [evProb_univ]; norm_num
    obtain ⟨Msg₁, hF₁, π₁, V₁, hrect₁, hVpos₁, hVadv₁, hdrop₁⟩ :=
      induct_potential hr2 hα0 hα_ub hCA hCB μ f hsuc m Msg0 πLift Set.univ eLast0
        hrectLift hVrect0 hVpos0 hadv_pos
    have hV₁pos0 : 0 < evProb π₁ V₁ := lt_of_lt_of_le (by norm_num) hVpos₁
    have hlb := lem_potential_low_bound hα0 hα1 hCA_sub.2 hCB_sub.2 π₁ μ f hrect₁ hV₁pos0
    have hlogV₁_le : Real.logb 2 (1 / evProb π₁ V₁) ≤ 12 := by
      have h1 : 1 / evProb π₁ V₁ ≤ (2 : ℝ) ^ (12 : ℕ) := by
        rw [div_le_iff₀ hV₁pos0]
        have : (2 : ℝ) ^ (-12 : ℤ) * (2 : ℝ) ^ (12 : ℕ) = 1 := by norm_num
        nlinarith
      calc
        Real.logb 2 (1 / evProb π₁ V₁) ≤ Real.logb 2 ((2 : ℝ) ^ (12 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (one_div_pos.mpr hV₁pos0) h1
        _ = 12 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    -- Combine upper and lower bounds to derive `σ ≤ α ^ (2⁻¹² * (m + 1))`.
    have hm_ge_half : ((m + 1 : ℕ) : ℝ) / 2 ≤ (m : ℝ) := by
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      push_cast; linarith only [hm1R]
    have h36_le : (36 : ℝ) ≤ (1 / 64 : ℝ) * ((m + 1 : ℕ) : ℝ) * Real.logb 2 (1 / α) := by
      have hmn : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn
      have hprod : (2 : ℝ) * 16384 ≤ ((m + 1 : ℕ) : ℝ) * Real.logb 2 (1 / α) :=
        mul_le_mul hmn hlogα_gt.le (by norm_num) (by positivity)
      linarith only [hprod]
    have hlog_σ_ge : (2 : ℝ) ^ (-12 : ℤ) * ((m + 1 : ℕ) : ℝ) * Real.logb 2 (1 / α) ≤
        Real.logb 2 (1 / σ) := by
      have hmul : ((m + 1 : ℕ) : ℝ) / 32 * Real.logb 2 (1 / α) ≤
          (m : ℝ) * (1 / 16) * Real.logb 2 (1 / α) :=
        mul_le_mul_of_nonneg_right (by linarith only [hm_ge_half]) hlogα_pos.le
      have hcomb : (1 / 64 : ℝ) * ((m + 1 : ℕ) : ℝ) * Real.logb 2 (1 / α) ≤
          (2 : ℝ) ^ (-7 : ℤ) * ((m + 1 : ℕ) : ℝ) * Real.logb 2 (1 / α) +
            32 * Real.logb 2 (1 / σ) := by
        linarith only [hlb, hlogV₁_le, hdrop₁, hphi_ub, hmul, h36_le]
      have h27 : (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 := by norm_num
      have h212 : (2 : ℝ) ^ (-12 : ℤ) = 1 / 4096 := by norm_num
      rw [h27] at hcomb; rw [h212]
      linarith only [hcomb]
    have hlog_σ_lt : Real.logb 2 (1 / σ) <
        (2 : ℝ) ^ (-12 : ℤ) * ((m + 1 : ℕ) : ℝ) * Real.logb 2 (1 / α) := by
      have h1 : 1 / σ < 1 / α ^ ((2 : ℝ) ^ (-12 : ℤ) * ((m + 1 : ℕ) : ℝ)) :=
        one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hα0 _) hσ_gt
      have h2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (one_div_pos.mpr hσ_pos) h1
      have h3 : Real.logb 2 (1 / α ^ ((2 : ℝ) ^ (-12 : ℤ) * ((m + 1 : ℕ) : ℝ))) =
          (2 : ℝ) ^ (-12 : ℤ) * ((m + 1 : ℕ) : ℝ) * Real.logb 2 (1 / α) := by
        rw [Real.logb_div one_ne_zero (Real.rpow_pos_of_pos hα0 _).ne',
          Real.logb_div one_ne_zero hα0.ne', Real.logb_one, zero_sub, zero_sub,
          Real.logb_rpow_eq_mul_logb_of_pos hα0]
        ring
      linarith only [h2, h3]
    linarith only [hlog_σ_ge, hlog_σ_lt]

/-- Exact `r ≥ 2` specialization of Theorem `thm_main` (`intro.tex:67-81`). -/
theorem thm_main_ge_two {r n : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ n)
    {C_A C_B α : ℝ} (hα0 : 0 < α)
    (hα_ub : α < (r : ℝ) ^ (-(cMain * (r : ℝ))))
    (hCA : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C_A)
    (hCB : 2 * cMain * Real.logb 2 ((r : ℝ) / α) ≤ C_B)
    (μ : PMF (X × Y)) (f : X → Y → Bool)
    (hsuc : maxSuccessProb μ f C_A C_B r ≤ 1 / 2 + α / 2) :
    maxSuccessProb (prodDist μ n) (xorFun f n)
      ((2 : ℝ) ^ (-8 : ℤ) * (r : ℝ)⁻¹ * (n : ℝ) * C_A)
      ((2 : ℝ) ^ (-8 : ℤ) * (r : ℝ)⁻¹ * (n : ℝ) * C_B) r ≤
      1 / 2 + α ^ ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ)) / 2 := by
  have hmax : ((max 2 r : ℕ) : ℝ) = (r : ℝ) := by rw [Nat.max_eq_right hr]
  exact thm_main (by omega) hn hα0 (by rwa [hmax]) (by rwa [hmax]) (by rwa [hmax]) μ f hsuc

end DistributionalXOR

/-! ### Theorem `thm_main_nondist` (Non-Distributional Strong XOR Lemma, `intro.tex:43-50`) -/

section NonDistributionalXOR

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Trim a deterministic `r`-round protocol with `totalBits ≤ T` so that every round alphabet
(even on unreachable prefixes) contains only strings of length at most `T`, preserving `run`. -/
private noncomputable def DetRoundProtocol.trimCost {r : ℕ} (p : DetRoundProtocol X Y r)
    (T : ℕ) : DetRoundProtocol X Y r where
  aliceSend i x h :=
    let A := {w ∈ p.alphabet i h | w.length ≤ T}
    let _ := Classical.dec A.Nonempty
    if (p.aliceSend i x h).length ≤ T then p.aliceSend i x h
    else if hA : A.Nonempty then hA.some else []
  bobSend i y h :=
    let A := {w ∈ p.alphabet i h | w.length ≤ T}
    let _ := Classical.dec A.Nonempty
    if (p.bobSend i y h).length ≤ T then p.bobSend i y h
    else if hA : A.Nonempty then hA.some else []
  alphabet i h :=
    let A := {w ∈ p.alphabet i h | w.length ≤ T}
    let _ := Classical.dec A.Nonempty
    if A.Nonempty then A else {[]}
  alphabet_isPrefixFree i h := by
    classical
    dsimp only
    split_ifs
    · exact (p.alphabet_isPrefixFree i h).anti (Set.sep_subset _ _)
    · intro u hu v hv _; simp_all
  aliceSend_mem i h x hi := by
    classical
    dsimp only
    set A := {w ∈ p.alphabet i h | w.length ≤ T}
    by_cases hlen : (p.aliceSend i x h).length ≤ T
    · have hmem : p.aliceSend i x h ∈ A := ⟨p.aliceSend_mem i h x hi, hlen⟩
      have hne : A.Nonempty := ⟨_, hmem⟩
      rw [ite_eq_left hlen, ite_eq_left hne]; exact hmem
    · rw [ite_eq_right hlen]
      by_cases hne : A.Nonempty
      · rw [dite_eq_left hne, ite_eq_left hne]; exact hne.some_mem
      · rw [dite_eq_right hne, ite_eq_right hne]; rfl
  bobSend_mem i h y hi := by
    classical
    dsimp only
    set A := {w ∈ p.alphabet i h | w.length ≤ T}
    by_cases hlen : (p.bobSend i y h).length ≤ T
    · have hmem : p.bobSend i y h ∈ A := ⟨p.bobSend_mem i h y hi, hlen⟩
      have hne : A.Nonempty := ⟨_, hmem⟩
      rw [ite_eq_left hlen, ite_eq_left hne]; exact hmem
    · rw [ite_eq_right hlen]
      by_cases hne : A.Nonempty
      · rw [dite_eq_left hne, ite_eq_left hne]; exact hne.some_mem
      · rw [dite_eq_right hne, ite_eq_right hne]; rfl
  output := p.output

/-- `p.trimCost T` satisfies `HasRoundCost T T` and has the same `run` when `p.totalBits ≤ T`. -/
private theorem DetRoundProtocol.trimCost_spec {r : ℕ} (p : DetRoundProtocol X Y r) {T : ℕ}
    (hT : p.totalBits ≤ T) :
    (p.trimCost T).HasRoundCost (T : ℝ) (T : ℝ) ∧
      ∀ x y, (p.trimCost T).run x y = p.run x y := by
  classical
  have hcost : (p.trimCost T).HasRoundCost (T : ℝ) (T : ℝ) := by
    refine ⟨fun i _ h x => ?_, fun i _ h y => ?_⟩
    · dsimp only [DetRoundProtocol.trimCost]
      split_ifs with h1 h2
      · exact_mod_cast h1
      · exact_mod_cast h2.some_mem.2
      · simp
    · dsimp only [DetRoundProtocol.trimCost]
      split_ifs with h1 h2
      · exact_mod_cast h1
      · exact_mod_cast h2.some_mem.2
      · simp
  have htr : ∀ x y (m : ℕ) (hm : m ≤ r) (j : Fin m),
      (p.trimCost T).transcript x y ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ =
        p.transcript x y ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ := by
    intro x y m
    induction m with
    | zero => intro _ j; exact j.elim0
    | succ m ih =>
      intro hm j
      refine Fin.lastCases ?_ (fun t => ih (Nat.le_of_succ_le hm) t) j
      have hprev : (fun t : Fin m =>
          (p.trimCost T).transcript x y ⟨t.val, Nat.lt_trans t.isLt hm⟩) =
          fun t : Fin m => p.transcript x y ⟨t.val, Nat.lt_trans t.isLt hm⟩ := by
        funext t; exact ih (Nat.le_of_succ_le hm) t
      have hlen_le : (p.transcript x y ⟨m, hm⟩).length ≤ T := by
        have h1 := Finset.single_le_sum
          (f := fun i : Fin r => (p.transcript x y i).length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨m, hm⟩)
        exact h1.trans ((p.sum_length_transcript_le_totalBits x y).trans hT)
      change (p.trimCost T).transcript x y ⟨m, hm⟩ = p.transcript x y ⟨m, hm⟩
      rw [DetRoundProtocol.transcript_apply, DetRoundProtocol.transcript_apply]
      by_cases hodd : (⟨m, hm⟩ : Fin r).val % 2 = 0
      · rw [ite_eq_left hodd, ite_eq_left hodd, hprev]
        have hlen' : (p.aliceSend ⟨m, hm⟩ x
            (fun t : Fin m => p.transcript x y ⟨t.val, Nat.lt_trans t.isLt hm⟩)).length ≤ T := by
          rw [DetRoundProtocol.transcript_apply, ite_eq_left hodd] at hlen_le; exact hlen_le
        dsimp only [DetRoundProtocol.trimCost]
        rw [ite_eq_left hlen']
      · rw [ite_eq_right hodd, ite_eq_right hodd, hprev]
        have hlen' : (p.bobSend ⟨m, hm⟩ y
            (fun t : Fin m => p.transcript x y ⟨t.val, Nat.lt_trans t.isLt hm⟩)).length ≤ T := by
          rw [DetRoundProtocol.transcript_apply, ite_eq_right hodd] at hlen_le; exact hlen_le
        dsimp only [DetRoundProtocol.trimCost]
        rw [ite_eq_left hlen']
  refine ⟨hcost, fun x y => ?_⟩
  rw [DetRoundProtocol.run_eq]
  have htr_eq : (p.trimCost T).transcript x y = p.transcript x y :=
    funext fun i => htr x y r le_rfl i
  rw [htr_eq]; rfl

/-- Total bits of a protocol satisfying `HasRoundCost C C` is at most `r * ⌊C⌋`. -/
private theorem DetRoundProtocol.totalBits_le_of_hasRoundCost {r : ℕ} (p : DetRoundProtocol X Y r)
    {C : ℝ} (hcost : p.HasRoundCost C C) :
    p.totalBits ≤ r * Nat.floor C := by
  rw [DetRoundProtocol.totalBits_le_iff]
  intro x y
  calc
    ∑ i : Fin r, (p.transcript x y i).length
      ≤ ∑ _i : Fin r, Nat.floor C := by
        refine Finset.sum_le_sum fun i _ => Nat.le_floor ?_
        rw [DetRoundProtocol.transcript_apply]
        by_cases hodd : i.val % 2 = 0
        · rw [ite_eq_left hodd]; exact hcost.1 i hodd _ x
        · rw [ite_eq_right hodd]; exact hcost.2 i (by omega) _ y
    _ = r * Nat.floor C := by simp

/-- Theorem 1 (`thm_main_nondist`, `intro.tex:43-50`, `setup.tex:18-27`): non-distributional
randomized $r$-round strong XOR lemma (`r ≥ 1`, `n ≥ 2`), stated in `ℕ∞` as
`n * R^{(r)}_{2/3}(f) ≤ (max 2 r) ^ (5 * 8192 * r) * (R^{(r)}_{1/2 + 2⁻ⁿ}(f^{⊕n}) + n)`,
equivalently
`R^{(r)}_{1/2 + 2⁻ⁿ}(f^{⊕n}) ≥ n * ((max 2 r)^{-O(r)} * R^{(r)}_{2/3}(f) - 1)`. -/
theorem thm_main_nondist {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) (f : X → Y → Bool) :
    (n : ℕ∞) * commComplexity r (2 / 3) f ≤
      (((max 2 r) ^ (5 * 8192 * r) : ℕ) : ℕ∞) *
        (commComplexity r (1 / 2 + (2 : ℝ) ^ (-(n : ℤ))) (xorFun f n) + (n : ℕ∞)) := by
  classical
  set Rb : ℕ := max 2 r
  have hRb2 : 2 ≤ Rb := le_max_left 2 r
  have hRb_pos : 0 < Rb := by omega
  have hRb_ge_r : r ≤ Rb := le_max_right 2 r
  have hRbR : (2 : ℝ) ≤ (Rb : ℝ) := by exact_mod_cast hRb2
  cases hT : commComplexity r (1 / 2 + (2 : ℝ) ^ (-(n : ℤ))) (xorFun f n) using
      ENat.recTopCoe with
  | top =>
    have hpow_ne : (((Rb ^ (5 * 8192 * r) : ℕ) : ℕ∞)) ≠ 0 := by
      exact_mod_cast (pow_pos hRb_pos (5 * 8192 * r)).ne'
    rw [top_add, ENat.mul_top hpow_ne]
    exact le_top
  | coe T =>
    -- Set `α = Rb ^ (-2 * cMain * r)` and `C = 256 * r * T / n + 2 * cMain * log₂(Rb / α)`.
    set α : ℝ := (Rb : ℝ) ^ (-(2 * cMain * (r : ℝ)))
    have hα0 : 0 < α := Real.rpow_pos_of_pos (by positivity) _
    have hα_ub : α < (Rb : ℝ) ^ (-(cMain * (r : ℝ))) := by
      refine Real.rpow_lt_rpow_of_exponent_lt (by linarith) ?_
      have hr0 : (0 : ℝ) < (r : ℝ) := by positivity
      rw [cMain_eq]; nlinarith
    have hα1 : α < 1 := by
      have h1 : (Rb : ℝ) ^ (-(cMain * (r : ℝ))) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by linarith)
          (neg_neg_of_pos (by rw [cMain_eq]; positivity))
      exact hα_ub.trans h1
    set C : ℝ := (2 : ℝ) ^ (8 : ℕ) * (r : ℝ) * (T : ℝ) / (n : ℝ) +
      2 * cMain * Real.logb 2 ((Rb : ℝ) / α)
    have hlog_Rb_α : Real.logb 2 ((Rb : ℝ) / α) =
        (1 + 2 * cMain * (r : ℝ)) * Real.logb 2 (Rb : ℝ) := by
      have h1 : (Rb : ℝ) / α = (Rb : ℝ) ^ (1 + 2 * cMain * (r : ℝ)) := by
        calc
          (Rb : ℝ) / α
            = (Rb : ℝ) ^ (1 : ℝ) * (Rb : ℝ) ^ (2 * cMain * (r : ℝ)) := by
              dsimp only [α]
              rw [Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg (by positivity), neg_neg]
          _ = (Rb : ℝ) ^ (1 + 2 * cMain * (r : ℝ)) :=
              (Real.rpow_add (by positivity) _ _).symm
      rw [h1, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
    have hlog_pos : 0 < Real.logb 2 ((Rb : ℝ) / α) := by
      rw [hlog_Rb_α]
      have hlogRb : 1 ≤ Real.logb 2 (Rb : ℝ) := by
        rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hRbR
      rw [cMain_eq]; positivity
    have hC_ge : 2 * cMain * Real.logb 2 ((Rb : ℝ) / α) ≤ C := by
      dsimp only [C]
      have hnn : 0 ≤ (2 : ℝ) ^ (8 : ℕ) * (r : ℝ) * (T : ℝ) / (n : ℝ) := by positivity
      linarith
    have hC_nn : 0 ≤ C := le_trans (by rw [cMain_eq]; positivity) hC_ge
    have hT_le_budget : (T : ℝ) ≤ (2 : ℝ) ^ (-8 : ℤ) * (r : ℝ)⁻¹ * (n : ℝ) * C := by
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have h1 : (2 : ℝ) ^ (-8 : ℤ) * (r : ℝ)⁻¹ * (n : ℝ) *
          ((2 : ℝ) ^ (8 : ℕ) * (r : ℝ) * (T : ℝ) / (n : ℝ)) = (T : ℝ) := by
        have h28 : (2 : ℝ) ^ (-8 : ℤ) * (2 : ℝ) ^ (8 : ℕ) = 1 := by norm_num
        calc
          _ = ((2 : ℝ) ^ (-8 : ℤ) * (2 : ℝ) ^ (8 : ℕ)) * ((r : ℝ)⁻¹ * (r : ℝ)) *
                ((n : ℝ) / (n : ℝ)) * (T : ℝ) := by ring
          _ = (T : ℝ) := by rw [h28, inv_mul_cancel₀ hr0, div_self hn0]; ring
      have h2 : (2 : ℝ) ^ (8 : ℕ) * (r : ℝ) * (T : ℝ) / (n : ℝ) ≤ C := by
        dsimp only [C]; rw [cMain_eq]; linarith
      calc
        (T : ℝ) = (2 : ℝ) ^ (-8 : ℤ) * (r : ℝ)⁻¹ * (n : ℝ) *
            ((2 : ℝ) ^ (8 : ℕ) * (r : ℝ) * (T : ℝ) / (n : ℝ)) := h1.symm
        _ ≤ (2 : ℝ) ^ (-8 : ℤ) * (r : ℝ)⁻¹ * (n : ℝ) * C :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    -- Step 1: For every `μ`, `distributionalComplexity (1/2 - α/2) ≤ r * ⌊C⌋`.
    have hdist_le : ∀ μ : PMF (X × Y),
        (DetRoundProtocol.randomizedCost X Y r).distributionalComplexity (1 / 2 - α / 2)
          (fun q b => f q.1 q.2 = b) μ ≤ (r * Nat.floor C : ℕ∞) := by
      intro μ
      -- By `hT`, `prodDist μ n` admits a deterministic protocol `p` with `totalBits ≤ T` and
      -- `sucProb ≥ 1/2 + 2⁻ⁿ`.
      have hd_n :
          (DetRoundProtocol.randomizedCost (Fin n → X) (Fin n → Y) r).distributionalComplexity
            (1 - (1 / 2 + (2 : ℝ) ^ (-(n : ℤ))))
            (fun q b => xorFun f n q.1 q.2 = b) (prodDist μ n) ≤ (T : ℕ∞) := by
        have h1 := Cslib.RandomizedCost.distributionalComplexity_le_ecomplexity
          (C := DetRoundProtocol.randomizedCost (Fin n → X) (Fin n → Y) r)
          (ε := 1 - (1 / 2 + (2 : ℝ) ^ (-(n : ℤ))))
          (R := fun q b => xorFun f n q.1 q.2 = b) (A := Set.univ) (ν := prodDist μ n)
          (fun _ _ => Set.mem_univ _)
        rw [commComplexity_eq] at hT
        exact h1.trans hT.le
      obtain ⟨p, hp_err, hp_cost⟩ :=
        Cslib.RandomizedCost.distributionalComplexity_le_iff.mp hd_n
      rw [DetRoundProtocol.distributionalError_eq_one_sub_sucProb] at hp_err
      have hp_suc :
          1 / 2 + (2 : ℝ) ^ (-(n : ℤ)) ≤ p.sucProb (prodDist μ n) (xorFun f n) := by
        linarith
      obtain ⟨htrim_cost, htrim_run⟩ := p.trimCost_spec hp_cost
      have htrim_suc : (p.trimCost T).sucProb (prodDist μ n) (xorFun f n) =
          p.sucProb (prodDist μ n) (xorFun f n) := by
        rw [DetRoundProtocol.sucProb_eq_evProb]; congr 1; ext q; simp [htrim_run]
      have hmax_ge : 1 / 2 + (2 : ℝ) ^ (-(n : ℤ)) ≤
          maxSuccessProb (prodDist μ n) (xorFun f n)
            ((2 : ℝ) ^ (-8 : ℤ) * (r : ℝ)⁻¹ * (n : ℝ) * C)
            ((2 : ℝ) ^ (-8 : ℤ) * (r : ℝ)⁻¹ * (n : ℝ) * C) r := by
        have h1 := det_sucProb_le_maxSuccessProb (μ := prodDist μ n) (f := xorFun f n)
          (p.trimCost T) htrim_cost
        rw [htrim_suc] at h1
        have h2 := maxSuccessProb_mono (μ := prodDist μ n) (f := xorFun f n) (r := r)
          (Nat.cast_nonneg T) (Nat.cast_nonneg T) hT_le_budget hT_le_budget
        linarith [h1.trans h2]
      -- Since `α ^ (2⁻¹² * n) / 2 < 2⁻ⁿ`, `thm_main` forces `maxSuccessProb > 1/2 + α/2`.
      have hα_exp_lt :
          α ^ ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ)) / 2 < (2 : ℝ) ^ (-(n : ℤ)) := by
        have hα_le_2 : α ≤ (2 : ℝ) ^ (-16384 : ℝ) := by
          dsimp only [α]
          calc
            (Rb : ℝ) ^ (-(2 * cMain * (r : ℝ)))
              ≤ (2 : ℝ) ^ (-(2 * cMain * (r : ℝ))) := by
                rw [Real.rpow_neg (by positivity), Real.rpow_neg two_pos.le]
                exact inv_anti₀ (Real.rpow_pos_of_pos two_pos _)
                  (Real.rpow_le_rpow two_pos.le hRbR (by rw [cMain_eq]; positivity))
            _ ≤ (2 : ℝ) ^ (-16384 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                  have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
                  rw [cMain_eq]; nlinarith)
        have hpow : α ^ ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ)) ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
          calc
            α ^ ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ))
              ≤ ((2 : ℝ) ^ (-16384 : ℝ)) ^ ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ)) :=
                Real.rpow_le_rpow hα0.le hα_le_2 (by positivity)
            _ = (2 : ℝ) ^ ((-16384 : ℝ) * ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ))) :=
                (Real.rpow_mul two_pos.le _ _).symm
            _ ≤ (2 : ℝ) ^ (-(n : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
                  norm_num; nlinarith)
            _ = (2 : ℝ) ^ (-(n : ℤ)) := by rw [← Real.rpow_intCast]; push_cast; rfl
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := zpow_pos two_pos _
        generalize α ^ ((2 : ℝ) ^ (-12 : ℤ) * (n : ℝ)) = A at hpow ⊢
        generalize (2 : ℝ) ^ (-(n : ℤ)) = B at hpow hpos ⊢
        linarith only [hpow, hpos]
      have hsuc_gt : 1 / 2 + α / 2 < maxSuccessProb μ f C C r := by
        by_contra hle
        push Not at hle
        have hmain := thm_main hr hn hα0 hα_ub hC_ge hC_ge μ f hle
        linarith
      -- Extract a deterministic `q` with `HasRoundCost C C` and `sucProb μ f > 1/2 + α/2`.
      have hex_q :
          ∃ q : DetRoundProtocol X Y r,
            q.HasRoundCost C C ∧ 1 / 2 + α / 2 < q.sucProb μ f := by
        by_contra hall
        push Not at hall
        have hle := (maxSuccessProb_le_iff hC_nn hC_nn).mpr hall
        linarith
      obtain ⟨q, hq_cost, hq_suc⟩ := hex_q
      refine Cslib.RandomizedCost.distributionalComplexity_le_iff.mpr ⟨q, ?_, ?_⟩
      · rw [DetRoundProtocol.distributionalError_eq_one_sub_sucProb]; linarith
      · exact q.totalBits_le_of_hasRoundCost hq_cost
    -- Step 2: Yao's minimax gives public-coin complexity at error `1/2 - α/2` ≤ `r * ⌊C⌋`.
    have hpub_le : (DetRoundProtocol.randomizedCost X Y r).ecomplexityFun (1 / 2 - α / 2)
        (Function.uncurry f) ≤ (r * Nat.floor C : ℕ∞) := by
      refine Cslib.RandomizedCost.ecomplexity_le_of_forall_distributionalComplexity_le
        ⟨DetRoundProtocol.const false, by
          rw [DetRoundProtocol.randomizedCost_cost, DetRoundProtocol.totalBits_const]
          exact Nat.zero_le _⟩ ?_
      intro μ _
      exact hdist_le μ
    -- Step 3: Majority parallel amplification `2 * m` times boosts error to `1/3`.
    set m : ℕ := Nat.ceil (2 / α ^ 2)
    have hm_ge : 2 / α ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
    have herr_le : (4 * (1 / 2 - α / 2) * (1 - (1 / 2 - α / 2))) ^ m ≤ 1 / 3 := by
      have hsimp : 4 * (1 / 2 - α / 2) * (1 - (1 / 2 - α / 2)) = 1 - α ^ 2 := by ring
      rw [hsimp]
      have h1sub_nn : 0 ≤ 1 - α ^ 2 := by nlinarith
      have hexp1 : 1 - α ^ 2 ≤ Real.exp (-(α ^ 2)) := by
        have := Real.add_one_le_exp (-(α ^ 2)); linarith
      have hexp2 : Real.exp (-2) ≤ 1 / 3 := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have he2 : (4 : ℝ) ≤ Real.exp 2 := by
          have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
        linarith
      calc
        (1 - α ^ 2) ^ m ≤ (Real.exp (-(α ^ 2))) ^ m := pow_le_pow_left₀ h1sub_nn hexp1 m
        _ = Real.exp (-(m : ℝ) * α ^ 2) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by
            have h1 := mul_le_mul_of_nonneg_right hm_ge (sq_pos_of_pos hα0).le
            rw [div_mul_cancel₀ 2 (sq_pos_of_pos hα0).ne'] at h1
            linarith)
        _ ≤ 1 / 3 := hexp2
    have hamp : commComplexity r (2 / 3) f ≤ (2 * m * (r * Nat.floor C) : ℕ∞) := by
      have h1 : commComplexity r (2 / 3) f ≤
          (DetRoundProtocol.randomizedCost X Y r).ecomplexityFun
            ((4 * (1 / 2 - α / 2) * (1 - (1 / 2 - α / 2))) ^ m) (Function.uncurry f) := by
        rw [commComplexity_eq]
        exact Cslib.RandomizedCost.ecomplexity_anti (by linarith)
      have h2 := Cslib.RandomizedCost.ecomplexityFun_le_two_mul_mul
        (C := DetRoundProtocol.randomizedCost X Y r)
        (runAll := fun ps g => DetRoundProtocol.runAllParallel ps g)
        (f := Function.uncurry f) (ε := 1 / 2 - α / 2)
        (fun ps g q => DetRoundProtocol.run_runAllParallel ps g q.1 q.2)
        (fun h => DetRoundProtocol.totalBits_runAllParallel_le h)
        ⟨DetRoundProtocol.const false, by rw [DetRoundProtocol.randomizedCost_cost,
          DetRoundProtocol.totalBits_const]⟩
        (by linarith) m
      calc
        commComplexity r (2 / 3) f
          ≤ 2 * (m : ℕ∞) * (DetRoundProtocol.randomizedCost X Y r).ecomplexityFun
              (1 / 2 - α / 2) (Function.uncurry f) := h1.trans h2
        _ ≤ 2 * (m : ℕ∞) * (r * Nat.floor C : ℕ∞) := by gcongr
        _ = ((2 * m * (r * Nat.floor C) : ℕ) : ℕ∞) := by push_cast; ring
    -- Step 4: Bound `n * (2 * m * r * ⌊C⌋) ≤ Rb ^ (5 * 8192 * r) * (T + n)`.
    have hnat_bound : n * (2 * m * (r * Nat.floor C)) ≤ Rb ^ (5 * 8192 * r) * (T + n) := by
      have hreal : ((n * (2 * m * (r * Nat.floor C)) : ℕ) : ℝ) ≤
          ((Rb ^ (5 * 8192 * r) * (T + n) : ℕ) : ℝ) := by
        push_cast
        have hm_ub : (m : ℝ) ≤ 3 / α ^ 2 := by
          have hlt : (m : ℝ) < 2 / α ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
          have h1 : (1 : ℝ) ≤ 1 / α ^ 2 := by
            rw [one_le_div (sq_pos_of_pos hα0)]; nlinarith only [hα0, hα1]
          have h23 : 2 / α ^ 2 + 1 / α ^ 2 = 3 / α ^ 2 := by ring
          linarith only [hlt, h1, h23]
        have hα_sq_inv : 1 / α ^ 2 = (Rb : ℝ) ^ (4 * cMain * (r : ℝ)) := by
          dsimp only [α]
          rw [one_div, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            ← Real.rpow_neg (by positivity)]
          congr 1; ring
        have hm_rb : (m : ℝ) ≤ 3 * (Rb : ℝ) ^ (4 * cMain * (r : ℝ)) := by
          have h1 : 3 / α ^ 2 = 3 * (1 / α ^ 2) := by ring
          rwa [h1, hα_sq_inv] at hm_ub
        have hfl_le : (Nat.floor C : ℝ) ≤ C := Nat.floor_le hC_nn
        have hnC : (n : ℝ) * C = (2 : ℝ) ^ (8 : ℕ) * (r : ℝ) * (T : ℝ) +
            (n : ℝ) * (2 * cMain * Real.logb 2 ((Rb : ℝ) / α)) := by
          dsimp only [C]
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          field_simp [hn0]
        have hlog_ub :
            Real.logb 2 ((Rb : ℝ) / α) ≤ (1 + 2 * cMain * (r : ℝ)) * (Rb : ℝ) := by
          rw [hlog_Rb_α]
          have hlog_le : Real.logb 2 (Rb : ℝ) ≤ (Rb : ℝ) := by
            have hlt_pow : (Rb : ℝ) ≤ (2 : ℝ) ^ Rb := by
              exact_mod_cast (Nat.lt_two_pow_self (n := Rb)).le
            calc
              Real.logb 2 (Rb : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ Rb) :=
                Real.logb_le_logb_of_le (by norm_num) (by positivity) hlt_pow
              _ = (Rb : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
          exact mul_le_mul_of_nonneg_left hlog_le (by rw [cMain_eq]; positivity)
        have hRb_extra : 6 * (r : ℝ) *
            max ((2 : ℝ) ^ (8 : ℕ) * (r : ℝ))
              (2 * cMain * ((1 + 2 * cMain * (r : ℝ)) * (Rb : ℝ))) ≤
            (Rb : ℝ) ^ (cMain * (r : ℝ)) := by
          have hr_le : (r : ℝ) ≤ (Rb : ℝ) := by exact_mod_cast hRb_ge_r
          have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          have hpow1 : (2 : ℝ) ^ (32 : ℕ) ≤ (Rb : ℝ) ^ (32 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) hRbR 32
          have hRb35 : (Rb : ℝ) ^ (35 : ℕ) ≤ (Rb : ℝ) ^ (cMain * (r : ℝ)) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hRbR])
              (by rw [cMain_eq]; push_cast; linarith only [hr1R])
          have h1 :
              6 * (r : ℝ) * ((2 : ℝ) ^ (8 : ℕ) * (r : ℝ)) ≤ (Rb : ℝ) ^ (35 : ℕ) := by
            have h2 : (6 : ℝ) * (2 : ℝ) ^ (8 : ℕ) ≤ (2 : ℝ) ^ (32 : ℕ) := by norm_num
            have hr2_le : (r : ℝ) * (r : ℝ) ≤ (Rb : ℝ) ^ (3 : ℕ) := by
              calc
                (r : ℝ) * (r : ℝ) ≤ (Rb : ℝ) * (Rb : ℝ) := by nlinarith only [hr_le, hr1R]
                _ ≤ (Rb : ℝ) * (Rb : ℝ) * (Rb : ℝ) :=
                  le_mul_of_one_le_right (by positivity) (by linarith only [hRbR])
                _ = (Rb : ℝ) ^ (3 : ℕ) := by ring
            calc
              6 * (r : ℝ) * ((2 : ℝ) ^ (8 : ℕ) * (r : ℝ))
                = ((6 : ℝ) * (2 : ℝ) ^ (8 : ℕ)) * ((r : ℝ) * (r : ℝ)) := by ring
              _ ≤ (2 : ℝ) ^ (32 : ℕ) * (Rb : ℝ) ^ (3 : ℕ) :=
                  mul_le_mul h2 hr2_le (by positivity) (by positivity)
              _ ≤ (Rb : ℝ) ^ (32 : ℕ) * (Rb : ℝ) ^ (3 : ℕ) :=
                  mul_le_mul_of_nonneg_right hpow1 (by positivity)
              _ = (Rb : ℝ) ^ (35 : ℕ) := by ring
          have h2 : 6 * (r : ℝ) * (2 * cMain * ((1 + 2 * cMain * (r : ℝ)) * (Rb : ℝ))) ≤
              (Rb : ℝ) ^ (35 : ℕ) := by
            have hc : 6 * (2 * cMain * (1 + 2 * cMain)) ≤ (2 : ℝ) ^ (32 : ℕ) := by
              rw [cMain_eq]; norm_num
            have hterm :
                6 * (r : ℝ) * (2 * cMain * ((1 + 2 * cMain * (r : ℝ)) * (Rb : ℝ))) ≤
                (6 * (2 * cMain * (1 + 2 * cMain))) * (Rb : ℝ) ^ (3 : ℕ) := by
              have hrb3 : (r : ℝ) * (r : ℝ) * (Rb : ℝ) ≤ (Rb : ℝ) ^ (3 : ℕ) := by
                have hrr : (r : ℝ) * (r : ℝ) ≤ (Rb : ℝ) * (Rb : ℝ) := by
                  nlinarith only [hr_le, hr1R]
                calc
                  (r : ℝ) * (r : ℝ) * (Rb : ℝ) ≤ (Rb : ℝ) * (Rb : ℝ) * (Rb : ℝ) :=
                    mul_le_mul_of_nonneg_right hrr (by positivity)
                  _ = (Rb : ℝ) ^ (3 : ℕ) := by ring
              have hrb2 : (r : ℝ) * (Rb : ℝ) ≤ (Rb : ℝ) ^ (3 : ℕ) := by
                calc
                  (r : ℝ) * (Rb : ℝ) ≤ (Rb : ℝ) * (Rb : ℝ) := by
                    nlinarith only [hr_le, hr1R, hRbR]
                  _ ≤ (Rb : ℝ) * (Rb : ℝ) * (Rb : ℝ) :=
                    le_mul_of_one_le_right (by positivity) (by linarith only [hRbR])
                  _ = (Rb : ℝ) ^ (3 : ℕ) := by ring
              rw [cMain_eq]
              linarith only [hrb3, hrb2]
            calc
              _ ≤ (2 : ℝ) ^ (32 : ℕ) * (Rb : ℝ) ^ (3 : ℕ) :=
                hterm.trans (mul_le_mul_of_nonneg_right hc (by positivity))
              _ ≤ (Rb : ℝ) ^ (32 : ℕ) * (Rb : ℝ) ^ (3 : ℕ) :=
                mul_le_mul_of_nonneg_right hpow1 (by positivity)
              _ = (Rb : ℝ) ^ (35 : ℕ) := by ring
          rw [mul_max_of_nonneg _ _ (by positivity)]
          exact max_le (h1.trans hRb35) (h2.trans hRb35)
        have hpow_comb : (Rb : ℝ) ^ (4 * cMain * (r : ℝ)) * (Rb : ℝ) ^ (cMain * (r : ℝ)) =
            (Rb : ℝ) ^ (5 * 8192 * r) := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast]
          congr 1; rw [cMain_eq]; push_cast; ring
        have hM : 2 * (m : ℝ) * (r : ℝ) * ((n : ℝ) * C) ≤
            (Rb : ℝ) ^ (5 * 8192 * r) * ((T : ℝ) + (n : ℝ)) := by
          set M := max ((2 : ℝ) ^ (8 : ℕ) * (r : ℝ))
            (2 * cMain * ((1 + 2 * cMain * (r : ℝ)) * (Rb : ℝ)))
          have hnC_le : (n : ℝ) * C ≤ M * ((T : ℝ) + (n : ℝ)) := by
            rw [hnC, mul_add]
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg T)
            · rw [mul_comm (n : ℝ)]
              refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)
              exact (mul_le_mul_of_nonneg_left hlog_ub (by rw [cMain_eq]; positivity)).trans
                (le_max_right ..)
          have h2m_le : 2 * (m : ℝ) * (r : ℝ) * M ≤ (Rb : ℝ) ^ (5 * 8192 * r) := by
            calc
              2 * (m : ℝ) * (r : ℝ) * M
                ≤ 2 * (3 * (Rb : ℝ) ^ (4 * cMain * (r : ℝ))) * (r : ℝ) * M := by
                  have hMnn : 0 ≤ M := le_trans (by positivity) (le_max_left ..)
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hm_rb (by norm_num)) (by positivity)) hMnn
              _ = (Rb : ℝ) ^ (4 * cMain * (r : ℝ)) * (6 * (r : ℝ) * M) := by ring
              _ ≤ (Rb : ℝ) ^ (4 * cMain * (r : ℝ)) * (Rb : ℝ) ^ (cMain * (r : ℝ)) :=
                  mul_le_mul_of_nonneg_left hRb_extra (Real.rpow_nonneg (by positivity) _)
              _ = (Rb : ℝ) ^ (5 * 8192 * r) := hpow_comb
          calc
            2 * (m : ℝ) * (r : ℝ) * ((n : ℝ) * C)
              ≤ 2 * (m : ℝ) * (r : ℝ) * (M * ((T : ℝ) + (n : ℝ))) :=
                mul_le_mul_of_nonneg_left hnC_le (by positivity)
            _ = (2 * (m : ℝ) * (r : ℝ) * M) * ((T : ℝ) + (n : ℝ)) := by ring
            _ ≤ (Rb : ℝ) ^ (5 * 8192 * r) * ((T : ℝ) + (n : ℝ)) :=
                mul_le_mul_of_nonneg_right h2m_le (by positivity)
        calc
          (n : ℝ) * (2 * (m : ℝ) * ((r : ℝ) * (Nat.floor C : ℝ)))
            = 2 * (m : ℝ) * (r : ℝ) * ((n : ℝ) * (Nat.floor C : ℝ)) := by ring
          _ ≤ 2 * (m : ℝ) * (r : ℝ) * ((n : ℝ) * C) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hfl_le (by positivity)) (by positivity)
          _ ≤ (Rb : ℝ) ^ (5 * 8192 * r) * ((T : ℝ) + (n : ℝ)) := hM
      exact_mod_cast hreal
    calc
      (n : ℕ∞) * commComplexity r (2 / 3) f
        ≤ (n : ℕ∞) * ((2 * m * (r * Nat.floor C) : ℕ) : ℕ∞) := by
          gcongr; push_cast; exact hamp
      _ = ((n * (2 * m * (r * Nat.floor C)) : ℕ) : ℕ∞) := by push_cast; ring
      _ ≤ ((Rb ^ (5 * 8192 * r) * (T + n) : ℕ) : ℕ∞) := by exact_mod_cast hnat_bound
      _ = ((Rb ^ (5 * 8192 * r) : ℕ) : ℕ∞) * ((T : ℕ∞) + (n : ℕ∞)) := by
          push_cast; ring

end NonDistributionalXOR

end Papers.arxiv_2208_11152
