module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Bertsekas, "New Auction Algorithms
   for Path Planning, Network Transport, and Reinforcement Learning", arXiv:2207.09588 (v1),
   https://arxiv.org/abs/2207.09588. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09588.Defs
public import Papers.arxiv_2207_09588.Invariants
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Auction Path Construction (APC/AWPC): Worked Examples and Source Discrepancies

Worked traces, regimes, non-projection counterexamples, DAG `ε`-scaling, and source
discrepancies for
AWPC and `ε`-CS (`Auction_Path_Planning.tex` Sec. 3-3.3.1).

## Main declarations
- `Papers.arxiv_2207_09588.fig31Graph`, `Papers.arxiv_2207_09588.fig31_trace_le_25`,
  `Papers.arxiv_2207_09588.fig31_trace_gt_3`,
  `Papers.arxiv_2207_09588.fig31_gt3_price_erratum`,
  `Papers.arxiv_2207_09588.fig31_gt3_price_erratum_witness`,
  `Papers.arxiv_2207_09588.fig31_erratum_mid_eps_witness`,
  `Papers.arxiv_2207_09588.fig31_optimal_path_iff`
- `Papers.arxiv_2207_09588.ex31Graph`, `Papers.arxiv_2207_09588.ex31_table_first_8`,
  `Papers.arxiv_2207_09588.ex31_iter9_gt`,
  `Papers.arxiv_2207_09588.ex31_iter9_erratum_witness`
- `Papers.arxiv_2207_09588.ex32Graph`, `Papers.arxiv_2207_09588.ex32_large_eps`,
  `Papers.arxiv_2207_09588.ex32_small_eps`,
  `Papers.arxiv_2207_09588.ex32_non_projection_counterexample`
- `Papers.arxiv_2207_09588.fig35Graph`, `Papers.arxiv_2207_09588.fig35_init_one_cs`,
  `Papers.arxiv_2207_09588.fig35_init_half_cs_violations`,
  `Papers.arxiv_2207_09588.fig35_steps_eq_final`,
  `Papers.arxiv_2207_09588.fig35_final_half_cs`

## Source correspondence
- `Auction_Path_Planning.tex` (`arXiv:2207.09588v1`):
  - Fig. 3.1 (L282-320): 4-node worked AWPC example (`fig31Graph`).
  - Example 3.1 / Fig. 3.2 (L335-390): 5-node small-cycle example (`ex31Graph`).
  - Example 3.2 / Fig. 3.3 (L396-409) & Sec. 3.3 (L444-445): chain example (`ex32Graph`).
  - Fig. 3.5 (L482-495): 11-node DAG `ε`-scaling example (`fig35Graph`).

## Formalization Notes
- Fig. 3.1 (L314-318): `ε ≤ 3` vs `ε ≤ 2.5` for table trajectory, and `p_1 = ε` vs `1 + ε` when
  `ε > 3`.
- Ex. 3.1 (L387): `3 + 4ε > L` vs `2ε > L` at iteration 9.
- Fig. 3.5 (L489): omits violating arc `(6, t)` and lists end node `1` instead of `4`.
-/

public section
namespace Papers.arxiv_2207_09588
open TauCeti

section StepHelpers
private abbrev liftP {V : Type*} (p : V → ℝ) (v : V) : WithTop ℝ := (p v : WithTop ℝ)
private lemma isAWPCRun_step_of_ne {V : Type*} {D : Digraph V} {a : V → V → ℝ} {ε : ℝ} {s t : V}
    {p₀ : V → ℝ} {seq : ℕ → AuctionIterate D s} (hrun : IsAWPCRun a ε s t p₀ seq)
    {m : ℕ} (hne : (seq m).term ≠ t) : AWPCStep D a ε s t (seq m) (seq (m + 1)) :=
  ((isAWPCRun_iff a ε s t p₀ seq).mp hrun |>.2 m).resolve_left fun ⟨ht, _⟩ ↦ hne ht
private lemma awpcStep_term_ne {V : Type*} {D : Digraph V} {a : V → V → ℝ} {ε : ℝ} {s t : V}
    {it it' : AuctionIterate D s} (hstep : AWPCStep D a ε s t it it') : it.term ≠ t := by
  cases hstep <;> assumption
private lemma awpcStep_price_eq_of_ne {V : Type*} {D : Digraph V} {a : V → V → ℝ} {ε : ℝ}
    {s t : V} {it it' : AuctionIterate D s} (h : AWPCStep D a ε s t it it')
    {v : V} (hv : v ≠ it.term) : it'.price v = it.price v := by
  cases h <;> exact Function.update_of_ne hv _ _
private lemma isAWPCRun_stutter {V : Type*} {D : Digraph V} {a : V → V → ℝ} {ε : ℝ} {s t : V}
    {p₀ : V → ℝ} {seq : ℕ → AuctionIterate D s} (hrun : IsAWPCRun a ε s t p₀ seq)
    {m₀ : ℕ} (ht : (seq m₀).term = t) : ∀ m, m₀ ≤ m → seq m = seq m₀ := fun m hm ↦ by
  induction hm with
  | refl => rfl
  | @step m _ ih =>
    rcases (isAWPCRun_iff a ε s t p₀ seq).mp hrun |>.2 m with ⟨_, hst⟩ | hstep
    · rw [hst, ih]
    · exact absurd (ih ▸ ht) (awpcStep_term_ne hstep)
private lemma isMinSucc_lift {V : Type*} {D : Digraph V} {a : V → V → ℝ} {p : V → ℝ} {i j : V}
    (hij : D.Adj i j) (huniq : ∀ k, D.Adj i k → k = j ∨ a i j + p j < a i k + p k) :
    ∀ k, IsMinSucc D a (liftP p) i k ↔ k = j := fun k ↦
  ⟨fun hk ↦ (huniq k ((isMinSucc_iff _ _ _ _ _).mp hk).1).resolve_right fun hlt ↦
      not_le_of_gt (by exact_mod_cast hlt) (((isMinSucc_iff _ _ _ _ _).mp hk).2 j hij),
   fun h ↦ h ▸ (isMinSucc_iff _ _ _ _ _).mpr ⟨hij, fun m hm ↦ by
      rcases huniq m hm with rfl | hlt <;> [exact le_rfl; exact_mod_cast hlt.le]⟩⟩
private lemma isMinSucc_of_only {V : Type*} {D : Digraph V} {a : V → V → ℝ} {p : V → WithTop ℝ}
    {i j : V} (honly : ∀ k, D.Adj i k ↔ k = j) : ∀ k, IsMinSucc D a p i k ↔ k = j := fun k ↦
  ⟨fun hk ↦ (honly k).mp ((isMinSucc_iff _ _ _ _ _).mp hk).1, by
    rintro rfl; exact (isMinSucc_iff _ _ _ _ _).mpr
      ⟨(honly _).mpr rfl, fun m hm ↦ ((honly m).mp hm) ▸ le_rfl⟩⟩
private lemma not_isSink_of_min {V : Type*} {D : Digraph V} {a : V → V → ℝ} {p : V → WithTop ℝ}
    {i j : V} (hmin : ∀ k, IsMinSucc D a p i k ↔ k = j) : ¬ D.IsSink i :=
  fun h ↦ h j ((isMinSucc_iff _ _ _ _ _).mp ((hmin j).mpr rfl)).1
private lemma liftP_update {V : Type*} [DecidableEq V] (p p' : V → ℝ) (k : V) {x : ℝ}
    {y : WithTop ℝ} (hy : y = (x : WithTop ℝ)) (hk : x = p' k)
    (hrest : ∀ v, v ≠ k → p v = p' v) : Function.update (liftP p) k y = liftP p' :=
  funext fun v ↦ by
    dsimp only [liftP]; by_cases hv : v = k
    · subst hv; rw [Function.update_self, hy, hk]
    · rw [Function.update_of_ne hv]; exact congrArg WithTop.some (hrest v hv)
private lemma step_nil_lift {V : Type*} {D : Digraph V} {a : V → V → ℝ} {ε : ℝ} {s t j : V}
    {p₀ : V → ℝ} {seq : ℕ → AuctionIterate D s} (hrun : IsAWPCRun a ε s t p₀ seq)
    {m : ℕ} {p : V → ℝ} (p' : V → ℝ) (hmin : ∀ k, IsMinSucc D a (liftP p) s k ↔ k = j)
    (e : D.AdjHom s j) (hit : seq m = AuctionIterate.mkWalk (.nil s) (liftP p))
    (hk : max (p s) (a s j + p j + ε) = p' s) (hst : s ≠ t := by decide)
    (hrest : ∀ v, v ≠ s → p v = p' v := by
      intro v hv; fin_cases v <;> first | exact absurd rfl hv | rfl) :
    seq (m + 1) = AuctionIterate.mkWalk ((ArrowWalk.nil s).cons e) (liftP p') := by
  have hstep := isAWPCRun_step_of_ne hrun (by rw [hit]; exact hst)
  rw [hit] at hstep; generalize hres : seq (m + 1) = it' at hstep
  cases hstep with
  | @extendOrigin _ _ j₁ hj e₁ =>
    have hjj : j₁ = j := (hmin j₁).mp hj; subst hjj
    obtain rfl : e₁ = e := by cases e; cases e₁; rfl
    exact AuctionIterate.ext rfl (liftP_update p p' s (by exact_mod_cast rfl) hk hrest)
  | deadendOrigin _ _ hsink => exact absurd hsink (not_isSink_of_min hmin)
private lemma step_extend_raw {V : Type*} {D : Digraph V} {a : V → V → ℝ} {ε : ℝ}
    {s t u n j : V} (q : ArrowWalk D.AdjHom s u) (e : D.AdjHom u n) {p : V → ℝ} (p' : V → ℝ)
    (hmin : ∀ k, IsMinSucc D a (liftP p) n k ↔ k = j) (e' : D.AdjHom n j)
    (hcond : a u n + a n j + p j < p u) {it it' : AuctionIterate D s}
    (hit : it = AuctionIterate.mkWalk (q.cons e) (liftP p)) (hstep : AWPCStep D a ε s t it it')
    (hk : p u - a u n = p' n) (hrest : ∀ v, v ≠ n → p v = p' v := by
      intro v hv; fin_cases v <;> first | exact absurd rfl hv | rfl) :
    it' = AuctionIterate.mkWalk ((q.cons e).cons e') (liftP p') := by
  rw [hit] at hstep; cases hstep with
  | deadendContract _ _ _ _ hsink => exact absurd hsink (not_isSink_of_min hmin)
  | @extend _ _ _ j₁ _ _ _ hj₁ e'₁ _ =>
    have hjj : j₁ = j := (hmin j₁).mp hj₁; subst hjj
    obtain rfl : e'₁ = e' := by cases e'; cases e'₁; rfl
    exact AuctionIterate.ext rfl (liftP_update p p' n
      (by dsimp only [liftP]; rw [← WithTop.coe_add, ← sub_eq_add_neg]) hk hrest)
  | @contract _ _ _ j₁ _ _ _ hj₁ hle =>
    have hjj : j₁ = j := (hmin j₁).mp hj₁; rw [hjj] at hle
    exact absurd (by exact_mod_cast hcond : (a u n : WithTop ℝ) + a n j + liftP p j < liftP p u)
      (not_lt_of_ge hle)
private lemma step_extend_lift {V : Type*} {D : Digraph V} {a : V → V → ℝ} {ε : ℝ}
    {s t u n j : V} {p₀ : V → ℝ} {seq : ℕ → AuctionIterate D s}
    (hrun : IsAWPCRun a ε s t p₀ seq) {m : ℕ} (q : ArrowWalk D.AdjHom s u) (e : D.AdjHom u n)
    {p : V → ℝ} (p' : V → ℝ) (hmin : ∀ k, IsMinSucc D a (liftP p) n k ↔ k = j)
    (e' : D.AdjHom n j) (hcond : a u n + a n j + p j < p u)
    (hit : seq m = AuctionIterate.mkWalk (q.cons e) (liftP p)) (hk : p u - a u n = p' n)
    (hnt : n ≠ t := by decide) (hrest : ∀ v, v ≠ n → p v = p' v := by
      intro v hv; fin_cases v <;> first | exact absurd rfl hv | rfl) :
    seq (m + 1) = AuctionIterate.mkWalk ((q.cons e).cons e') (liftP p') :=
  step_extend_raw q e p' hmin e' hcond hit (isAWPCRun_step_of_ne hrun (by rw [hit]; exact hnt))
    hk hrest
private lemma step_contract_lift {V : Type*} {D : Digraph V} {a : V → V → ℝ} {ε : ℝ}
    {s t u n j : V} {p₀ : V → ℝ} {seq : ℕ → AuctionIterate D s}
    (hrun : IsAWPCRun a ε s t p₀ seq) {m : ℕ} (q : ArrowWalk D.AdjHom s u) (e : D.AdjHom u n)
    {p : V → ℝ} (p' : V → ℝ) (hmin : ∀ k, IsMinSucc D a (liftP p) n k ↔ k = j)
    (hle : p u ≤ a u n + a n j + p j) (hit : seq m = AuctionIterate.mkWalk (q.cons e) (liftP p))
    (hk : a n j + p j + ε = p' n) (hnt : n ≠ t := by decide)
    (hrest : ∀ v, v ≠ n → p v = p' v := by
      intro v hv; fin_cases v <;> first | exact absurd rfl hv | rfl) :
    seq (m + 1) = AuctionIterate.mkWalk q (liftP p') := by
  have hstep := isAWPCRun_step_of_ne hrun (by rw [hit]; exact hnt)
  rw [hit] at hstep; generalize hres : seq (m + 1) = it' at hstep
  cases hstep with
  | deadendContract _ _ _ _ hsink => exact absurd hsink (not_isSink_of_min hmin)
  | @extend _ _ _ j₁ _ _ _ hj₁ _ hlt =>
    have hjj : j₁ = j := (hmin j₁).mp hj₁; rw [hjj] at hlt
    exact absurd hlt (not_lt_of_ge (by exact_mod_cast hle))
  | @contract _ _ _ j₁ _ _ _ hj₁ _ =>
    have hjj : j₁ = j := (hmin j₁).mp hj₁; subst hjj
    exact AuctionIterate.ext rfl (liftP_update p p' n
      (by dsimp only [liftP]; simp only [← WithTop.coe_add]) hk hrest)
private lemma fin_ne {m : ℕ} {u v : Fin m} (h : u.1 ≠ v.1) : u ≠ v :=
  fun e ↦ h (congrArg Fin.val e)
private lemma untopD_mono {a b : WithTop ℝ} (hb : b ≠ ⊤) (hab : a ≤ b) :
    WithTop.untopD 0 a ≤ WithTop.untopD 0 b := by
  cases a with
  | top => exact absurd (top_le_iff.mp hab) hb
  | coe x => cases b with | top => exact absurd rfl hb | coe y => exact_mod_cast hab
private lemma sum_untopD_add_le {n : ℕ} {f g : Fin (n + 1) → WithTop ℝ} {r : Fin (n + 1)}
    {ε : ℝ} (hf : ∀ i, f i ≠ ⊤) (hg : ∀ i, g i ≠ ⊤) (hmono : ∀ i, f i ≤ g i)
    (hr : f r + ε ≤ g r) : (∑ i, WithTop.untopD 0 (f i)) + ε ≤ ∑ i, WithTop.untopD 0 (g i) := by
  have hr' : WithTop.untopD 0 (f r) + ε ≤ WithTop.untopD 0 (g r) := by
    rcases WithTop.ne_top_iff_exists.mp (hf r) with ⟨a, ha⟩
    rcases WithTop.ne_top_iff_exists.mp (hg r) with ⟨b, hb⟩
    rw [← ha, ← hb] at hr ⊢; exact_mod_cast hr
  have hrest : ∑ i ∈ Finset.univ.erase r, WithTop.untopD 0 (f i) ≤
      ∑ i ∈ Finset.univ.erase r, WithTop.untopD 0 (g i) :=
    Finset.sum_le_sum fun i _ ↦ untopD_mono (hg i) (hmono i)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]; linarith
end StepHelpers

section Fig31Example
/-- Four-node digraph of the worked AWPC example (`0 = s`, `1 = 1`, `2 = 2`, `3 = t`). -/
def fig31Graph : Digraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 3)
/-- Arc lengths on `fig31Graph`: `a(s,1)=1`, `a(1,t)=3`, `a(s,2)=2`, `a(2,t)=2.5`. -/
noncomputable def fig31Weight (i j : Fin 4) : ℝ :=
  if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 3 then 3
  else if i = 0 ∧ j = 2 then 2 else if i = 2 ∧ j = 3 then 5 / 2 else 0
private lemma fig31_adj0 (k : Fin 4) : fig31Graph.Adj 0 k ↔ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp [fig31Graph]
private lemma fig31_adj1 (k : Fin 4) : fig31Graph.Adj 1 k ↔ k = 3 := by
  fin_cases k <;> simp [fig31Graph]
private lemma fig31_adj2 (k : Fin 4) : fig31Graph.Adj 2 k ↔ k = 3 := by
  fin_cases k <;> simp [fig31Graph]
private lemma liftP_vec4 (a b c d : ℝ) : liftP ![a, b, c, d] = ![(a : WithTop ℝ), b, c, d] :=
  funext fun v ↦ by fin_cases v <;> rfl
/-- Single-arc walk `(s, 1)` in `fig31Graph`. -/
def fig31Walk01 : ArrowWalk fig31Graph.AdjHom 0 1 := (ArrowWalk.nil 0).cons ⟨Or.inl ⟨rfl, rfl⟩⟩
/-- Single-arc walk `(s, 2)` in `fig31Graph`. -/
def fig31Walk02 : ArrowWalk fig31Graph.AdjHom 0 2 :=
  (ArrowWalk.nil 0).cons ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
/-- Upper `s`-to-`t` path `(s, 1, t)` in `fig31Graph`. -/
def fig31TopWalk : ArrowWalk fig31Graph.AdjHom 0 3 := fig31Walk01.cons ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
/-- Lower `s`-to-`t` path `(s, 2, t)` in `fig31Graph`. -/
def fig31BotWalk : ArrowWalk fig31Graph.AdjHom 0 3 :=
  fig31Walk02.cons ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
/-- `fig31Graph` is acyclic. -/
theorem fig31Graph_isAcyclic : fig31Graph.IsAcyclic :=
  (Digraph.isAcyclic_iff_exists_linearOrder (D := fig31Graph)).mpr
    ⟨inferInstance, fun u v huv ↦ by fin_cases u <;> fin_cases v <;> simp_all [fig31Graph]⟩
/-- Total length of `(s, 1, t)` is `4`. -/
@[simp] theorem fig31TopWalk_weight : walkWeight fig31Weight fig31TopWalk = 4 := by
  simp [fig31TopWalk, fig31Walk01, fig31Weight]; norm_num
/-- Total length of `(s, 2, t)` is `4.5`. -/
@[simp] theorem fig31BotWalk_weight : walkWeight fig31Weight fig31BotWalk = 9 / 2 := by
  simp [fig31BotWalk, fig31Walk02, fig31Weight]; norm_num
private lemma fig31_step0 {ε : ℝ} (hε : 0 < ε) {seq : ℕ → AuctionIterate fig31Graph 0}
    (hrun : IsAWPCRun fig31Weight ε 0 3 (fun _ ↦ 0) seq) :
    seq 1 = AuctionIterate.mkWalk fig31Walk01 (liftP ![1 + ε, 0, 0, 0]) :=
  step_nil_lift hrun ![1 + ε, 0, 0, 0]
    (isMinSucc_lift (D := fig31Graph) (p := ![0, 0, 0, 0]) (Or.inl ⟨rfl, rfl⟩) fun k hk ↦ by
      rcases (fig31_adj0 k).mp hk with rfl | rfl
      · exact Or.inl rfl
      · right; simp [fig31Weight])
    ⟨Or.inl ⟨rfl, rfl⟩⟩
    (((isAWPCRun_iff _ _ _ _ _ _).mp hrun).1.trans
      (AuctionIterate.ext rfl (funext fun v ↦ by fin_cases v <;> rfl)))
    (by simp [fig31Weight]; linarith)
private lemma fig31_steps13 {ε : ℝ} (hε0 : 0 < ε) (hε3 : ε ≤ 3)
    {seq : ℕ → AuctionIterate fig31Graph 0} (hrun : IsAWPCRun fig31Weight ε 0 3 (fun _ ↦ 0) seq) :
    seq 2 = AuctionIterate.mkWalk (.nil 0) (liftP ![1 + ε, 3 + ε, 0, 0]) ∧
      seq 3 = AuctionIterate.mkWalk fig31Walk02 (liftP ![2 + ε, 3 + ε, 0, 0]) :=
  have h2 := step_contract_lift hrun (.nil 0) ⟨Or.inl ⟨rfl, rfl⟩⟩ ![1 + ε, 3 + ε, 0, 0]
    (isMinSucc_of_only fig31_adj1) (by simp [fig31Weight]; linarith) (fig31_step0 hε0 hrun)
    (by simp [fig31Weight])
  ⟨h2, step_nil_lift hrun ![2 + ε, 3 + ε, 0, 0]
    (isMinSucc_lift (D := fig31Graph) (p := ![1 + ε, 3 + ε, 0, 0])
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) fun k hk ↦ by
        rcases (fig31_adj0 k).mp hk with rfl | rfl
        · right; simp [fig31Weight]; linarith
        · exact Or.inl rfl)
    ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩ h2 (by simp [fig31Weight])⟩
/-- For `0 < ε ≤ 2.5` and `p₀ = 0`, every AWPC run follows the 6-step table trajectory. -/
theorem fig31_trace_le_25 {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 5 / 2)
    {seq : ℕ → AuctionIterate fig31Graph 0} (hrun : IsAWPCRun fig31Weight ε 0 3 (fun _ ↦ 0) seq) :
    seq 1 = AuctionIterate.mkWalk fig31Walk01 ![((1 + ε : ℝ) : WithTop ℝ), 0, 0, 0] ∧
      seq 2 = AuctionIterate.mkWalk (.nil 0)
        ![((1 + ε : ℝ) : WithTop ℝ), ((3 + ε : ℝ) : WithTop ℝ), 0, 0] ∧
      seq 3 = AuctionIterate.mkWalk fig31Walk02
        ![((2 + ε : ℝ) : WithTop ℝ), ((3 + ε : ℝ) : WithTop ℝ), 0, 0] ∧
      seq 4 = AuctionIterate.mkWalk (.nil 0) ![((2 + ε : ℝ) : WithTop ℝ),
        ((3 + ε : ℝ) : WithTop ℝ), ((5 / 2 + ε : ℝ) : WithTop ℝ), 0] ∧
      seq 5 = AuctionIterate.mkWalk fig31Walk01 ![((4 + 2 * ε : ℝ) : WithTop ℝ),
        ((3 + ε : ℝ) : WithTop ℝ), ((5 / 2 + ε : ℝ) : WithTop ℝ), 0] ∧
      seq 6 = AuctionIterate.mkWalk fig31TopWalk ![((4 + 2 * ε : ℝ) : WithTop ℝ),
        ((3 + 2 * ε : ℝ) : WithTop ℝ), ((5 / 2 + ε : ℝ) : WithTop ℝ), 0] ∧
      ∀ m, 6 ≤ m → seq m = seq 6 := by
  have h1 := fig31_step0 hε0 hrun; obtain ⟨h2, h3⟩ := fig31_steps13 hε0 (by linarith) hrun
  have h4 := step_contract_lift hrun (.nil 0) ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    ![2 + ε, 3 + ε, 5 / 2 + ε, 0] (isMinSucc_of_only fig31_adj2) (by simp [fig31Weight]; linarith)
    h3 (by simp [fig31Weight])
  have h5 := step_nil_lift hrun ![4 + 2 * ε, 3 + ε, 5 / 2 + ε, 0]
    (isMinSucc_lift (D := fig31Graph) (p := ![2 + ε, 3 + ε, 5 / 2 + ε, 0])
      (Or.inl ⟨rfl, rfl⟩) fun k hk ↦ by
        rcases (fig31_adj0 k).mp hk with rfl | rfl
        · exact Or.inl rfl
        · right; simp [fig31Weight]; linarith)
    ⟨Or.inl ⟨rfl, rfl⟩⟩ h4
    (by simp [fig31Weight, max_eq_right (by linarith : 2 + ε ≤ 1 + (3 + ε) + ε)]; ring)
  have h6 := step_extend_lift hrun (.nil 0) ⟨Or.inl ⟨rfl, rfl⟩⟩
    ![4 + 2 * ε, 3 + 2 * ε, 5 / 2 + ε, 0] (isMinSucc_of_only fig31_adj1)
    ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ (by simp [fig31Weight]; linarith) h5 (by simp [fig31Weight]; ring)
  have hst := isAWPCRun_stutter hrun (by rw [h6]); simp only [liftP_vec4] at h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6, hst⟩
/-- For `ε > 3` and `p₀ = 0`, every AWPC run terminates at step 2 with `(s, 1, t)`. -/
theorem fig31_trace_gt_3 {ε : ℝ} (hε : 3 < ε) {seq : ℕ → AuctionIterate fig31Graph 0}
    (hrun : IsAWPCRun fig31Weight ε 0 3 (fun _ ↦ 0) seq) :
    seq 1 = AuctionIterate.mkWalk fig31Walk01 ![((1 + ε : ℝ) : WithTop ℝ), 0, 0, 0] ∧
      seq 2 = AuctionIterate.mkWalk fig31TopWalk
        ![((1 + ε : ℝ) : WithTop ℝ), ((ε : ℝ) : WithTop ℝ), 0, 0] ∧
      ∀ m, 2 ≤ m → seq m = seq 2 := by
  have h1 := fig31_step0 (by linarith) hrun
  have h2 := step_extend_lift hrun (.nil 0) ⟨Or.inl ⟨rfl, rfl⟩⟩ ![1 + ε, ε, 0, 0]
    (isMinSucc_of_only fig31_adj1) ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ (by simp [fig31Weight]; linarith)
    h1 (by simp [fig31Weight])
  have hst := isAWPCRun_stutter hrun (by rw [h2])
  simp only [liftP_vec4] at h1 h2; exact ⟨h1, h2, hst⟩
/-- For `ε > 3`, node `1` gets final price `ε` rather than `1 + ε` (`IsLevel` fails on `(s,1)` for
the caption's printed `(1 + ε, 1 + ε, 0, 0)` vector). -/
theorem fig31_gt3_price_erratum {ε : ℝ} (hε : 3 < ε) {seq : ℕ → AuctionIterate fig31Graph 0}
    (hrun : IsAWPCRun fig31Weight ε 0 3 (fun _ ↦ 0) seq) :
    (seq 2).price 1 = (ε : WithTop ℝ) ∧ (seq 2).price 1 ≠ ((1 + ε : ℝ) : WithTop ℝ) ∧
      ¬ IsLevel fig31Weight ![((1 + ε : ℝ) : WithTop ℝ), ((1 + ε : ℝ) : WithTop ℝ), 0, 0] 0 1 := by
  have h2 := (fig31_trace_gt_3 hε hrun).2.1
  refine ⟨by rw [h2]; rfl, fun heq ↦ ?_, fun hlev ↦ ?_⟩
  · rw [h2] at heq; exact absurd (WithTop.coe_inj.mp heq) (by linarith)
  · have hre : (1 + ε : ℝ) = fig31Weight 0 1 + (1 + ε) := by
      exact_mod_cast (by simpa [isLevel_iff] using hlev :
        ((1 + ε : ℝ) : WithTop ℝ) = (fig31Weight 0 1 : WithTop ℝ) + ((1 + ε : ℝ) : WithTop ℝ))
    simp [fig31Weight] at hre
/-- Concrete witness at `ε = 4` refuting L317–318 (`p₁ = 4 ≠ 5` and `(s, 1)` not level at
`(5, 5, 0, 0)`). -/
theorem fig31_gt3_price_erratum_witness :
    ∃ seq : ℕ → AuctionIterate fig31Graph 0, IsAWPCRun fig31Weight 4 0 3 (fun _ ↦ 0) seq ∧
      (seq 2).price 1 = (4 : WithTop ℝ) ∧ (seq 2).price 1 ≠ (5 : WithTop ℝ) ∧
      ¬ IsLevel fig31Weight ![((5 : ℝ) : WithTop ℝ), ((5 : ℝ) : WithTop ℝ), 0, 0] 0 1 := by
  obtain ⟨seq, hrun⟩ := exists_isAWPCRun (D := fig31Graph) fig31Weight 4 0 3 (fun _ ↦ 0)
  have herr := fig31_gt3_price_erratum (by norm_num : (3 : ℝ) < 4) hrun
  have h5 : (5 : WithTop ℝ) = ((1 + 4 : ℝ) : WithTop ℝ) := by norm_cast
  refine ⟨seq, hrun, herr.1, ?_, ?_⟩
  · simpa [← h5] using herr.2.1
  · simpa [← h5] using herr.2.2
/-- For `2.5 < ε ≤ 3`, every AWPC run terminates at step 4 with suboptimal `(s, 2, t)`. -/
theorem fig31_erratum_mid_eps {ε : ℝ} (hε1 : 5 / 2 < ε) (hε2 : ε ≤ 3)
    {seq : ℕ → AuctionIterate fig31Graph 0} (hrun : IsAWPCRun fig31Weight ε 0 3 (fun _ ↦ 0) seq) :
    seq 4 = AuctionIterate.mkWalk fig31BotWalk
        ![((2 + ε : ℝ) : WithTop ℝ), ((3 + ε : ℝ) : WithTop ℝ), ((ε : ℝ) : WithTop ℝ), 0] ∧
      walkWeight fig31Weight fig31TopWalk < walkWeight fig31Weight fig31BotWalk ∧
      ∀ m, 4 ≤ m → seq m = seq 4 := by
  obtain ⟨_, h3⟩ := fig31_steps13 (by linarith) hε2 hrun
  have h4 := step_extend_lift hrun (.nil 0) ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    ![2 + ε, 3 + ε, ε, 0] (isMinSucc_of_only fig31_adj2) ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    (by simp [fig31Weight]; linarith) h3 (by simp [fig31Weight])
  have hst := isAWPCRun_stutter hrun (by rw [h4]); simp only [liftP_vec4] at h4
  exact ⟨h4, by simp; norm_num, hst⟩
/-- Concrete witness at `ε = 2.75` refuting the `ε ≤ 3` table-trajectory and optimality claim. -/
theorem fig31_erratum_mid_eps_witness :
    ∃ seq, IsAWPCRun fig31Weight (11 / 4) 0 3 (fun _ ↦ 0) seq ∧
      (seq 4).path = ⟨3, fig31BotWalk⟩ ∧ (seq 4).path ≠ ⟨3, fig31TopWalk⟩ := by
  obtain ⟨seq, hrun⟩ := exists_isAWPCRun (D := fig31Graph) fig31Weight (11 / 4) 0 3 (fun _ ↦ 0)
  have h4 := (fig31_erratum_mid_eps (by norm_num) (by norm_num) hrun).1
  refine ⟨seq, hrun, by rw [h4], fun h ↦ ?_⟩; rw [h4] at h
  have hv := congrArg (fun x : Σ u, ArrowWalk fig31Graph.AdjHom 0 u ↦ x.2.vertices) h
  simp [fig31BotWalk, fig31TopWalk, fig31Walk01, fig31Walk02] at hv
/-- For `ε > 0`, the 6-step table trajectory holds if and only if `ε ≤ 2.5`. -/
theorem fig31_table_trajectory_iff {ε : ℝ} (hε : 0 < ε) {seq : ℕ → AuctionIterate fig31Graph 0}
    (hrun : IsAWPCRun fig31Weight ε 0 3 (fun _ ↦ 0) seq) :
    ((seq 4).term = 0 ∧ (seq 6).path = ⟨3, fig31TopWalk⟩) ↔ ε ≤ 5 / 2 := by
  constructor
  · rintro ⟨ht4, _⟩; by_contra hgt; push Not at hgt
    rcases le_or_gt ε 3 with hle3 | hgt3
    · rw [(fig31_erratum_mid_eps hgt hle3 hrun).1] at ht4
      simp only [AuctionIterate.mkWalk_term] at ht4; exact absurd ht4 (by decide)
    · obtain ⟨_, h2, hst⟩ := fig31_trace_gt_3 hgt3 hrun; rw [hst 4 (by norm_num), h2] at ht4
      simp only [AuctionIterate.mkWalk_term] at ht4; exact absurd ht4 (by decide)
  · intro hle; have ht := fig31_trace_le_25 hε hle hrun
    exact ⟨by rw [ht.2.2.2.1], by rw [ht.2.2.2.2.2.1]⟩
/-- For `ε > 0`, the shortest path `(s, 1, t)` is returned if and only if `ε ≤ 2.5` or `ε > 3`. -/
theorem fig31_optimal_path_iff {ε : ℝ} (hε : 0 < ε) {seq : ℕ → AuctionIterate fig31Graph 0}
    (hrun : IsAWPCRun fig31Weight ε 0 3 (fun _ ↦ 0) seq) :
    (∃ m, (seq m).path = ⟨3, fig31TopWalk⟩) ↔ (ε ≤ 5 / 2 ∨ 3 < ε) := by
  constructor
  · rintro ⟨m, hm⟩; by_contra hmid; push Not at hmid
    obtain ⟨h4, _, hst⟩ := fig31_erratum_mid_eps hmid.1 hmid.2 hrun
    have hm_lt : m < 4 := by
      by_contra hge; rw [hst m (not_lt.mp hge), h4] at hm
      have hv := congrArg (fun x : Σ u, ArrowWalk fig31Graph.AdjHom 0 u ↦ x.2.vertices) hm
      simp [fig31BotWalk, fig31TopWalk, fig31Walk01, fig31Walk02] at hv
    have hterm : (seq m).term = 3 := congrArg Sigma.fst hm
    obtain ⟨h2, h3⟩ := fig31_steps13 hε hmid.2 hrun; interval_cases m
    · rw [((isAWPCRun_iff _ _ _ _ _ _).mp hrun).1] at hterm; exact absurd hterm (by decide)
    · rw [fig31_step0 hε hrun] at hterm; simp at hterm
    · rw [h2] at hterm; simp at hterm
    · rw [h3] at hterm; simp at hterm
  · rintro (hle | hgt) <;> [exact ⟨6, by rw [(fig31_trace_le_25 hε hle hrun).2.2.2.2.2.1]⟩;
      exact ⟨2, by rw [(fig31_trace_gt_3 hgt hrun).2.1]⟩]
end Fig31Example

section Ex31Example
/-- Five-node digraph of Example 3.1 (`0 = s`, `1 = 1`, `2 = 2`, `3 = 3`, `4 = t`). -/
def ex31Graph : Digraph (Fin 5) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
    (i = 3 ∧ j = 1) ∨ (i = 2 ∧ j = 4)
/-- Arc lengths on `ex31Graph`: `L` on `(2, t)` and `0` on all other arcs. -/
def ex31Weight (L : ℝ) (i j : Fin 5) : ℝ := if i = 2 ∧ j = 4 then L else 0
private lemma ex31_adj0 (k : Fin 5) : ex31Graph.Adj 0 k ↔ k = 1 := by
  fin_cases k <;> simp [ex31Graph]
private lemma ex31_adj1 (k : Fin 5) : ex31Graph.Adj 1 k ↔ k = 2 := by
  fin_cases k <;> simp [ex31Graph]
private lemma ex31_adj2 (k : Fin 5) : ex31Graph.Adj 2 k ↔ k = 3 ∨ k = 4 := by
  fin_cases k <;> simp [ex31Graph]
private lemma ex31_adj3 (k : Fin 5) : ex31Graph.Adj 3 k ↔ k = 1 := by
  fin_cases k <;> simp [ex31Graph]
private lemma liftP_vec5 (a b c d e : ℝ) :
    liftP ![a, b, c, d, e] = ![(a : WithTop ℝ), b, c, d, e] :=
  funext fun v ↦ by fin_cases v <;> rfl
/-- Walk `(s, 1)` in `ex31Graph`. -/
def ex31Walk1 : ArrowWalk ex31Graph.AdjHom 0 1 := (ArrowWalk.nil 0).cons ⟨Or.inl ⟨rfl, rfl⟩⟩
/-- Walk `(s, 1, 2)` in `ex31Graph`. -/
def ex31Walk12 : ArrowWalk ex31Graph.AdjHom 0 2 := ex31Walk1.cons ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
/-- Walk `(s, 1, 2, 3)` in `ex31Graph`. -/
def ex31Walk123 : ArrowWalk ex31Graph.AdjHom 0 3 :=
  ex31Walk12.cons ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
/-- Unique `s`-to-`t` path `(s, 1, 2, t)` in `ex31Graph`. -/
def ex31Walk12t : ArrowWalk ex31Graph.AdjHom 0 4 :=
  ex31Walk12.cons ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
/-- `ex31Graph` is loopless. -/
theorem ex31Graph_isLoopless : ex31Graph.IsLoopless :=
  fun i hi ↦ by fin_cases i <;> simp [ex31Graph] at hi
/-- For `0 ≤ L`, `ex31Weight L` has nonnegative cycle weights. -/
theorem ex31_nonnegCycleWeights {L : ℝ} (hL : 0 ≤ L) :
    NonnegCycleWeights ex31Graph (ex31Weight L) := by
  have hw : ∀ {u v : Fin 5} (w : ArrowWalk ex31Graph.AdjHom u v),
      0 ≤ walkWeight (ex31Weight L) w := fun w ↦ by
    induction w with
    | nil => simp
    | @cons b c _ _ ih =>
      rw [walkWeight_cons]
      have ha : 0 ≤ ex31Weight L b c := by unfold ex31Weight; split_ifs <;> linarith
      linarith
  exact (nonnegCycleWeights_iff _ _).mpr fun _ c ↦ hw c
/-- Total length of `(s, 1, 2, t)` is `L`. -/
@[simp] theorem ex31Walk12t_weight (L : ℝ) : walkWeight (ex31Weight L) ex31Walk12t = L := by
  simp [ex31Walk12t, ex31Walk12, ex31Walk1, ex31Weight]
/-- State prior to iteration 9 in Example 3.1: `(s, 1, 2)` and `(5ε, 5ε, 3ε, 2ε, 0)`. -/
def ex31Iter8State (ε : ℝ) : AuctionIterate ex31Graph 0 :=
  AuctionIterate.mkWalk ex31Walk12 ![((5 * ε : ℝ) : WithTop ℝ), ((5 * ε : ℝ) : WithTop ℝ),
    ((3 * ε : ℝ) : WithTop ℝ), ((2 * ε : ℝ) : WithTop ℝ), 0]
/-- For `0 < ε` and `2ε < L`, iterations 1-8 of any AWPC run follow the Example 3.1 table. -/
theorem ex31_table_first_8 {L ε : ℝ} (hε : 0 < ε) (hL : 2 * ε < L)
    {seq : ℕ → AuctionIterate ex31Graph 0}
    (hrun : IsAWPCRun (ex31Weight L) ε 0 4 (fun _ ↦ 0) seq) :
    seq 1 = AuctionIterate.mkWalk ex31Walk1 ![((ε : ℝ) : WithTop ℝ), 0, 0, 0, 0] ∧
      seq 2 = AuctionIterate.mkWalk ex31Walk12 ![((ε : ℝ) : WithTop ℝ), ε, 0, 0, 0] ∧
      seq 3 = AuctionIterate.mkWalk ex31Walk123 ![((ε : ℝ) : WithTop ℝ), ε, ε, 0, 0] ∧
      seq 4 = AuctionIterate.mkWalk ex31Walk12
        ![((ε : ℝ) : WithTop ℝ), ε, ε, ((2 * ε : ℝ) : WithTop ℝ), 0] ∧
      seq 5 = AuctionIterate.mkWalk ex31Walk1 ![((ε : ℝ) : WithTop ℝ), ε,
        ((3 * ε : ℝ) : WithTop ℝ), ((2 * ε : ℝ) : WithTop ℝ), 0] ∧
      seq 6 = AuctionIterate.mkWalk (.nil 0) ![((ε : ℝ) : WithTop ℝ), ((4 * ε : ℝ) : WithTop ℝ),
        ((3 * ε : ℝ) : WithTop ℝ), ((2 * ε : ℝ) : WithTop ℝ), 0] ∧
      seq 7 = AuctionIterate.mkWalk ex31Walk1 ![((5 * ε : ℝ) : WithTop ℝ),
        ((4 * ε : ℝ) : WithTop ℝ), ((3 * ε : ℝ) : WithTop ℝ), ((2 * ε : ℝ) : WithTop ℝ), 0] ∧
      seq 8 = ex31Iter8State ε := by
  have h0 : seq 0 = AuctionIterate.mkWalk (.nil 0) (liftP ![0, 0, 0, 0, 0]) :=
    ((isAWPCRun_iff _ _ _ _ _ _).mp hrun).1.trans
      (AuctionIterate.ext rfl (funext fun v ↦ by fin_cases v <;> rfl))
  have hmin23 : ∀ (a b : ℝ), a < L → ∀ k,
      IsMinSucc ex31Graph (ex31Weight L) (liftP ![ε, ε, b, a, 0]) 2 k ↔ k = 3 := fun a b ha ↦
    isMinSucc_lift (D := ex31Graph) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) fun k hk ↦ by
      rcases (ex31_adj2 k).mp hk with rfl | rfl
      · exact Or.inl rfl
      · right; simp [ex31Weight]; linarith
  have h1 := step_nil_lift hrun ![ε, 0, 0, 0, 0] (isMinSucc_of_only ex31_adj0)
    ⟨Or.inl ⟨rfl, rfl⟩⟩ h0 (by simp [ex31Weight, max_eq_right hε.le])
  have h2 := step_extend_lift hrun (.nil 0) ⟨Or.inl ⟨rfl, rfl⟩⟩ ![ε, ε, 0, 0, 0]
    (isMinSucc_of_only ex31_adj1) ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ (by simp [ex31Weight]; linarith) h1
    (by simp [ex31Weight])
  have h3 := step_extend_lift hrun ex31Walk1 ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ ![ε, ε, ε, 0, 0]
    (hmin23 0 0 (by linarith)) ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    (by simp [ex31Weight]; linarith) h2 (by simp [ex31Weight])
  have h4 := step_contract_lift hrun ex31Walk12 ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    ![ε, ε, ε, 2 * ε, 0] (isMinSucc_of_only ex31_adj3) (by simp [ex31Weight]) h3
    (by simp [ex31Weight]; ring)
  have h5 := step_contract_lift hrun ex31Walk1 ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    ![ε, ε, 3 * ε, 2 * ε, 0] (hmin23 (2 * ε) ε hL) (by simp [ex31Weight]; linarith) h4
    (by simp [ex31Weight]; ring)
  have h6 := step_contract_lift hrun (.nil 0) ⟨Or.inl ⟨rfl, rfl⟩⟩
    ![ε, 4 * ε, 3 * ε, 2 * ε, 0] (isMinSucc_of_only ex31_adj1) (by simp [ex31Weight]; linarith) h5
    (by simp [ex31Weight]; ring)
  have h7 := step_nil_lift hrun ![5 * ε, 4 * ε, 3 * ε, 2 * ε, 0] (isMinSucc_of_only ex31_adj0)
    ⟨Or.inl ⟨rfl, rfl⟩⟩ h6 (by simp [ex31Weight, show 4 * ε + ε = 5 * ε by ring]; linarith)
  have h8 := step_extend_lift hrun (.nil 0) ⟨Or.inl ⟨rfl, rfl⟩⟩
    ![5 * ε, 5 * ε, 3 * ε, 2 * ε, 0] (isMinSucc_of_only ex31_adj1) ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    (by simp [ex31Weight]; linarith) h7 (by simp [ex31Weight])
  have h8' : seq 8 = ex31Iter8State ε := h8.trans (by rw [liftP_vec5]; rfl)
  simp only [liftP_vec5] at h1 h2 h3 h4 h5 h6 h7; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩
/-- At iteration 9 (`ex31Iter8State ε`), if `2ε > L` and `ε > 0`, step 9 extends to `t`. -/
theorem ex31_iter9_gt {L ε : ℝ} (hε : 0 < ε) (hgt : L < 2 * ε)
    {it' : AuctionIterate ex31Graph 0}
    (hstep : AWPCStep ex31Graph (ex31Weight L) ε 0 4 (ex31Iter8State ε) it') :
    it' = AuctionIterate.mkWalk ex31Walk12t ![((5 * ε : ℝ) : WithTop ℝ),
      ((5 * ε : ℝ) : WithTop ℝ), ((5 * ε : ℝ) : WithTop ℝ), ((2 * ε : ℝ) : WithTop ℝ), 0] := by
  have hmin := isMinSucc_lift (D := ex31Graph) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    (a := ex31Weight L) (p := ![5 * ε, 5 * ε, 3 * ε, 2 * ε, 0]) fun k hk ↦ by
      rcases (ex31_adj2 k).mp hk with rfl | rfl
      · right; simp [ex31Weight]; linarith
      · exact Or.inl rfl
  have hinit : ex31Iter8State ε =
      AuctionIterate.mkWalk (ex31Walk1.cons ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
        (liftP ![5 * ε, 5 * ε, 3 * ε, 2 * ε, 0]) :=
    AuctionIterate.ext rfl (liftP_vec5 _ _ _ _ _).symm
  exact (step_extend_raw (t := 4) (ε := ε) ex31Walk1 ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    ![5 * ε, 5 * ε, 5 * ε, 2 * ε, 0] hmin ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
    (by simp [ex31Weight]; linarith) hinit hstep (by simp [ex31Weight])).trans
    (AuctionIterate.ext rfl (liftP_vec5 _ _ _ _ _))
/-- For `0 < ε` and `2ε < L`, step 9 of any AWPC run uniquely extends to `3` rather than `t`. -/
theorem ex31_iter9_lt_erratum {L ε : ℝ} (hε : 0 < ε) (hL : 2 * ε < L)
    {seq : ℕ → AuctionIterate ex31Graph 0}
    (hrun : IsAWPCRun (ex31Weight L) ε 0 4 (fun _ ↦ 0) seq) :
    seq 9 = AuctionIterate.mkWalk ex31Walk123 ![((5 * ε : ℝ) : WithTop ℝ),
        ((5 * ε : ℝ) : WithTop ℝ), ((5 * ε : ℝ) : WithTop ℝ), ((2 * ε : ℝ) : WithTop ℝ), 0] ∧
      (seq 9).term ≠ 4 := by
  have h8 := (ex31_table_first_8 hε hL hrun).2.2.2.2.2.2.2
  have hmin := isMinSucc_lift (D := ex31Graph) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    (a := ex31Weight L) (p := ![5 * ε, 5 * ε, 3 * ε, 2 * ε, 0]) fun k hk ↦ by
      rcases (ex31_adj2 k).mp hk with rfl | rfl
      · exact Or.inl rfl
      · right; simp [ex31Weight]; linarith
  have h9 := step_extend_lift hrun ex31Walk1 ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    ![5 * ε, 5 * ε, 5 * ε, 2 * ε, 0] hmin ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    (by simp [ex31Weight]; linarith) (h8.trans (AuctionIterate.ext rfl (liftP_vec5 _ _ _ _ _).symm))
    (by simp [ex31Weight])
  rw [liftP_vec5] at h9
  exact ⟨h9, by rw [h9]; simp only [AuctionIterate.mkWalk_term]; decide⟩
/-- Concrete witness at `L = 3, ε = 1` refuting L387 (`3 + 4ε > L` suffices for `t` at iter 9). -/
theorem ex31_iter9_erratum_witness :
    ∃ seq, IsAWPCRun (D := ex31Graph) (ex31Weight 3) 1 0 4 (fun _ ↦ 0) seq ∧
      (3 : ℝ) + 4 * 1 > 3 ∧ (seq 9).term = 3 ∧ (seq 9).term ≠ 4 := by
  obtain ⟨seq, hrun⟩ := exists_isAWPCRun (D := ex31Graph) (ex31Weight 3) 1 0 4 (fun _ ↦ 0)
  obtain ⟨h9, hne⟩ := ex31_iter9_lt_erratum (by norm_num) (by norm_num : (2 : ℝ) * 1 < 3) hrun
  exact ⟨seq, hrun, by norm_num, by rw [h9], hne⟩
end Ex31Example

section Ex32Example
/-- Parameterized `(n + 3)`-node digraph of Example 3.2 (`0 = s`, `1..n`, `n+1 = 2'`, `n+2 = t`). -/
def ex32Graph (n : ℕ) : Digraph (Fin (n + 3)) where
  Adj i j := (i.1 < n ∧ j.1 = i.1 + 1) ∨ (i.1 = n ∧ j.1 = n + 2) ∨
    (i.1 = 1 ∧ j.1 = n + 1) ∨ (i.1 = n + 1 ∧ j.1 = n + 2)
/-- Arc lengths on `ex32Graph`: `1` on top chain, `n` on `(1, 2')`, `-1` on `(2', t)`. -/
def ex32Weight (n : ℕ) (i j : Fin (n + 3)) : ℝ :=
  if i.1 = 1 ∧ j.1 = n + 1 then n else if i.1 = n + 1 ∧ j.1 = n + 2 then -1
  else if (i.1 < n ∧ j.1 = i.1 + 1) ∨ (i.1 = n ∧ j.1 = n + 2) then 1 else 0
private lemma ex32_val_lt {n : ℕ} (hn : 2 ≤ n) {u v : Fin (n + 3)}
    (h : (ex32Graph n).Adj u v) : u.1 < v.1 := by
  rcases h with ⟨_, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
/-- `ex32Graph n` is acyclic for `n ≥ 2`. -/
theorem ex32Graph_isAcyclic {n : ℕ} (hn : 2 ≤ n) : (ex32Graph n).IsAcyclic :=
  (Digraph.isAcyclic_iff_exists_linearOrder (D := ex32Graph n)).mpr
    ⟨inferInstance, fun _ _ h ↦ ex32_val_lt hn h⟩
/-- `ex32Graph n` is loopless for `n ≥ 2`. -/
theorem ex32Graph_isLoopless {n : ℕ} (hn : 2 ≤ n) : (ex32Graph n).IsLoopless :=
  fun _ h ↦ lt_irrefl _ (ex32_val_lt hn h)
/-- Every closed walk in `ex32Graph n` has nonnegative weight for `n ≥ 2`. -/
theorem ex32_nonnegCycleWeights {n : ℕ} (hn : 2 ≤ n) :
    NonnegCycleWeights (ex32Graph n) (ex32Weight n) := by
  have hle : ∀ {u v : Fin (n + 3)}, ArrowWalk (ex32Graph n).AdjHom u v → u.1 ≤ v.1 := fun w ↦ by
    induction w with
    | nil => exact le_rfl
    | cons _ e ih => exact ih.trans (ex32_val_lt hn e.down).le
  refine (nonnegCycleWeights_iff _ _).mpr fun u c ↦ ?_; cases c with
  | nil => simp
  | cons q e => exact absurd (lt_of_le_of_lt (hle q) (ex32_val_lt hn e.down)) (lt_irrefl _)
private lemma ex32_adj01 {n : ℕ} (hn : 2 ≤ n) : (ex32Graph n).Adj 0 ⟨1, by omega⟩ :=
  Or.inl ⟨by simp; omega, by simp⟩
private lemma ex32_adj_step {n i : ℕ} (hi : i < n) :
    (ex32Graph n).Adj ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := Or.inl ⟨hi, rfl⟩
private lemma ex32_adj_nt (n : ℕ) : (ex32Graph n).Adj ⟨n, by omega⟩ ⟨n + 2, by omega⟩ :=
  Or.inr (Or.inl ⟨rfl, rfl⟩)
private lemma ex32_adj_12p (n : ℕ) : (ex32Graph n).Adj ⟨1, by omega⟩ ⟨n + 1, by omega⟩ :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
private lemma ex32_adj_2pt (n : ℕ) : (ex32Graph n).Adj ⟨n + 1, by omega⟩ ⟨n + 2, by omega⟩ :=
  Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
/-- Chain walk `(s, 1, ..., k)` of `k ≤ n` steps along the top path of `ex32Graph n`. -/
def ex32ChainWalk (n : ℕ) (hn : 2 ≤ n) :
    ∀ k : ℕ, (hk : k ≤ n) → ArrowWalk (ex32Graph n).AdjHom 0 ⟨k, by omega⟩
  | 0, _ => .nil 0
  | k + 1, hk => (ex32ChainWalk n hn k (by omega)).cons ⟨ex32_adj_step (Nat.lt_of_succ_le hk)⟩
/-- Suboptimal top path `(s, 1, ..., n, t)` in `ex32Graph n`. -/
def ex32TopWalk (n : ℕ) (hn : 2 ≤ n) : ArrowWalk (ex32Graph n).AdjHom 0 ⟨n + 2, by omega⟩ :=
  (ex32ChainWalk n hn n le_rfl).cons ⟨ex32_adj_nt n⟩
/-- Optimal shortcut path `(s, 1, 2', t)` in `ex32Graph n`. -/
def ex32BotWalk (n : ℕ) (hn : 2 ≤ n) : ArrowWalk (ex32Graph n).AdjHom 0 ⟨n + 2, by omega⟩ :=
  ((ex32ChainWalk n hn 1 (by omega)).cons
    (⟨ex32_adj_12p n⟩ : (ex32Graph n).AdjHom ⟨1, by omega⟩ ⟨n + 1, by omega⟩)).cons
    ⟨ex32_adj_2pt n⟩
private lemma ex32W_step' {n : ℕ} (_hn : 2 ≤ n) {i j : Fin (n + 3)}
    (hi : i.1 < n) (hj : j.1 = i.1 + 1) : ex32Weight n i j = 1 := by
  unfold ex32Weight; rw [ite_eq_right fun ⟨_, _⟩ ↦ by omega, ite_eq_right fun ⟨_, _⟩ ↦ by omega,
    ite_eq_left (Or.inl ⟨hi, hj⟩)]
private lemma ex32W_nt' {n : ℕ} (_hn : 2 ≤ n) {i j : Fin (n + 3)}
    (hi : i.1 = n) (hj : j.1 = n + 2) : ex32Weight n i j = 1 := by
  unfold ex32Weight; rw [ite_eq_right fun ⟨_, _⟩ ↦ by omega, ite_eq_right fun ⟨_, _⟩ ↦ by omega,
    ite_eq_left (Or.inr ⟨hi, hj⟩)]
private lemma ex32W_12p' {n : ℕ} {i j : Fin (n + 3)}
    (hi : i.1 = 1) (hj : j.1 = n + 1) : ex32Weight n i j = n := by
  unfold ex32Weight; rw [ite_eq_left ⟨hi, hj⟩]
private lemma ex32W_2pt' {n : ℕ} (_hn : 2 ≤ n) {i j : Fin (n + 3)}
    (hi : i.1 = n + 1) (hj : j.1 = n + 2) : ex32Weight n i j = -1 := by
  unfold ex32Weight; rw [ite_eq_right fun ⟨_, _⟩ ↦ by omega, ite_eq_left ⟨hi, hj⟩]
private lemma ex32ChainWalk_weight {n : ℕ} (hn : 2 ≤ n) :
    ∀ (k : ℕ) (hk : k ≤ n), walkWeight (ex32Weight n) (ex32ChainWalk n hn k hk) = k
  | 0, _ => by simp [ex32ChainWalk]
  | k + 1, hk => by
    rw [ex32ChainWalk, walkWeight_cons, ex32ChainWalk_weight hn k (by omega),
      ex32W_step' hn (by dsimp; omega) rfl, Nat.cast_add, Nat.cast_one]
/-- Total length of `(s, 1, ..., n, t)` is `n + 1`. -/
@[simp] theorem ex32TopWalk_weight {n : ℕ} (hn : 2 ≤ n) :
    walkWeight (ex32Weight n) (ex32TopWalk n hn) = n + 1 := by
  rw [ex32TopWalk, walkWeight_cons, ex32ChainWalk_weight, ex32W_nt' hn rfl rfl]
/-- Total length of `(s, 1, 2', t)` is `n`. -/
@[simp] theorem ex32BotWalk_weight {n : ℕ} (hn : 2 ≤ n) :
    walkWeight (ex32Weight n) (ex32BotWalk n hn) = n := by
  rw [ex32BotWalk, walkWeight_cons, walkWeight_cons, ex32ChainWalk_weight,
    ex32W_12p' rfl rfl, ex32W_2pt' hn rfl rfl]; push_cast; ring
private lemma ex32ChainWalk_length {n : ℕ} (hn : 2 ≤ n) :
    ∀ (k : ℕ) (hk : k ≤ n), (ex32ChainWalk n hn k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by simp [ex32ChainWalk, ex32ChainWalk_length hn k (by omega)]
private lemma ex32ChainWalk_eq_cons {n : ℕ} (hn : 2 ≤ n) {r : ℕ} (hr0 : 1 ≤ r) (hr : r ≤ n) :
    ∃ e : (ex32Graph n).AdjHom ⟨r - 1, by omega⟩ ⟨r, by omega⟩,
      ex32ChainWalk n hn r hr = (ex32ChainWalk n hn (r - 1) (by omega)).cons e := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', rfl⟩; exact ⟨_, rfl⟩
private lemma ex32_mkWalk_cast {n : ℕ} (hn : 2 ≤ n) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (hab : a = b) (p : ℕ → Fin (n + 3) → ℝ) :
    AuctionIterate.mkWalk (ex32ChainWalk n hn a ha) (liftP (p a)) =
      AuctionIterate.mkWalk (ex32ChainWalk n hn b hb) (liftP (p b)) := by subst hab; rfl
private lemma ex32ChainWalk_mem_le {n : ℕ} (hn : 2 ≤ n) :
    ∀ {k : ℕ} (hk : k ≤ n) {v : Fin (n + 3)}, v ∈ (ex32ChainWalk n hn k hk).vertices → v.1 ≤ k
  | 0, _, v, hv => by simp [ex32ChainWalk] at hv; simp [hv]
  | k + 1, hk, v, hv => by
    simp only [ex32ChainWalk, ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hv
    rcases hv with h | rfl
    · exact (ex32ChainWalk_mem_le hn (by omega) h).trans (Nat.le_succ _)
    · simp
private lemma ex32_adj_zero {n : ℕ} (hn : 2 ≤ n) (k : Fin (n + 3)) :
    (ex32Graph n).Adj 0 k ↔ k = ⟨1, by omega⟩ :=
  ⟨fun h ↦ Fin.ext (by simp only [ex32Graph, Fin.val_zero] at h
                       rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega),
   fun h ↦ h ▸ ex32_adj01 hn⟩
private lemma ex32_adj_one {n : ℕ} (hn : 2 ≤ n) (k : Fin (n + 3)) :
    (ex32Graph n).Adj ⟨1, by omega⟩ k ↔ k = ⟨2, by omega⟩ ∨ k = ⟨n + 1, by omega⟩ :=
  ⟨fun h ↦ by dsimp only [ex32Graph] at h
              rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;>
                first | exact Or.inl (Fin.ext h) | exact Or.inr (Fin.ext h) | omega,
   fun h ↦ by rcases h with rfl | rfl <;> [exact ex32_adj_step (by omega); exact ex32_adj_12p n]⟩
private lemma ex32_adj_mid {n i : ℕ} (hi2 : 2 ≤ i) (hin : i < n) (k : Fin (n + 3)) :
    (ex32Graph n).Adj ⟨i, by omega⟩ k ↔ k = ⟨i + 1, by omega⟩ :=
  ⟨fun h ↦ Fin.ext (by dsimp only [ex32Graph] at h
                       rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega),
   fun h ↦ h ▸ ex32_adj_step hin⟩
private lemma ex32_adj_n {n : ℕ} (hn : 2 ≤ n) (k : Fin (n + 3)) :
    (ex32Graph n).Adj ⟨n, by omega⟩ k ↔ k = ⟨n + 2, by omega⟩ :=
  ⟨fun h ↦ Fin.ext (by dsimp only [ex32Graph] at h
                       rcases h with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega),
   fun h ↦ h ▸ ex32_adj_nt n⟩
private lemma ex32_adj_2p {n : ℕ} (hn : 2 ≤ n) (k : Fin (n + 3)) :
    (ex32Graph n).Adj ⟨n + 1, by omega⟩ k ↔ k = ⟨n + 2, by omega⟩ :=
  ⟨fun h ↦ Fin.ext (by dsimp only [ex32Graph] at h
                       rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> omega),
   fun h ↦ h ▸ ex32_adj_2pt n⟩
private lemma ex32_min_chain {n : ℕ} (hn : 2 ≤ n) {p : Fin (n + 3) → ℝ} {r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r < n) (h1 : r = 1 → 1 + p ⟨2, by omega⟩ < n + p ⟨n + 1, by omega⟩) :
    ∀ j, IsMinSucc (ex32Graph n) (ex32Weight n) (liftP p) ⟨r, by omega⟩ j ↔
      j = ⟨r + 1, by omega⟩ := by
  rcases eq_or_lt_of_le hr1 with rfl | hr2
  · refine isMinSucc_lift (ex32_adj_step (by omega)) fun j hj ↦ ?_
    rcases (ex32_adj_one hn j).mp hj with rfl | rfl
    · exact Or.inl rfl
    · right
      have h12 : ex32Weight n ⟨1, by omega⟩ ⟨2, by omega⟩ = 1 :=
        ex32W_step' hn (show (⟨1, by omega⟩ : Fin (n + 3)).1 < n by simp; omega) rfl
      rw [h12, ex32W_12p' rfl rfl]
      exact h1 rfl
  · exact isMinSucc_of_only (ex32_adj_mid hr2 hrn)

private def ex32LargeP (n : ℕ) (ε : ℝ) (k : ℕ) (v : Fin (n + 3)) : ℝ :=
  if v.1 < k then 1 + ε - v.1 else 0
/-- For `n ≥ 2`, `ε > n`, and `p₀ = 0`, every AWPC run terminates at `n + 1` with top path. -/
theorem ex32_large_eps {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : (n : ℝ) < ε)
    {seq : ℕ → AuctionIterate (ex32Graph n) 0}
    (hrun : IsAWPCRun (ex32Weight n) ε 0 ⟨n + 2, by omega⟩ (fun _ ↦ 0) seq) :
    (seq (n + 1)).path = ⟨⟨n + 2, by omega⟩, ex32TopWalk n hn⟩ ∧
      (∀ m, n + 1 ≤ m → seq m = seq (n + 1)) ∧
      walkWeight (ex32Weight n) (ex32BotWalk n hn) <
        walkWeight (ex32Weight n) (ex32TopWalk n hn) := by
  have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hchain : ∀ k (hk : k ≤ n), seq k = AuctionIterate.mkWalk (ex32ChainWalk n hn k hk)
      (liftP (ex32LargeP n ε k)) := fun k hk ↦ by
    induction k with
    | zero =>
      exact ((isAWPCRun_iff _ _ _ _ _ _).mp hrun).1.trans
        (AuctionIterate.ext rfl (funext fun v ↦ by simp [ex32LargeP]))
    | succ k ih =>
      have ihk := ih (by omega)
      rcases eq_or_lt_of_le (Nat.zero_le k) with h0 | hk0
      · subst h0
        refine step_nil_lift hrun (ex32LargeP n ε 1) (isMinSucc_of_only (ex32_adj_zero hn))
          ⟨ex32_adj01 hn⟩ ihk (by
            rw [ex32W_step' hn (by simp; omega) (by simp)]
            simp [ex32LargeP, max_eq_right (by linarith : (0 : ℝ) ≤ 1 + ε)])
          (fin_ne (by dsimp; omega)) fun v hv ↦ by
            have hne : v.1 ≠ 0 := fun h ↦ hv (Fin.ext (by simpa using h))
            dsimp only [ex32LargeP]; split_ifs <;> first | omega | rfl
      · obtain ⟨e, heq⟩ := ex32ChainWalk_eq_cons hn hk0 (by omega)
        have hmin := ex32_min_chain hn hk0 (by omega) (p := ex32LargeP n ε k) fun h1 ↦ by
          subst h1; dsimp only [ex32LargeP]; split_ifs <;> try omega
          linarith
        have h1 := step_extend_lift hrun (ex32ChainWalk n hn (k - 1) (by omega)) e
          (ex32LargeP n ε (k + 1)) hmin ⟨ex32_adj_step (by omega)⟩
          (by rw [ex32W_step' hn (by dsimp; omega) (by dsimp; omega),
                ex32W_step' hn (by dsimp; omega) rfl]
              dsimp only [ex32LargeP]; split_ifs <;> try omega
              have : (k : ℝ) < ε := (by exact_mod_cast (by omega : k < n) : (k : ℝ) < n).trans hε
              rw [Nat.cast_sub hk0]; push_cast; linarith)
          (by rw [← heq]; exact ihk)
          (by rw [ex32W_step' hn (by dsimp; omega) (by dsimp; omega)]
              dsimp only [ex32LargeP]; split_ifs <;> try omega
              rw [Nat.cast_sub hk0]; push_cast; ring)
          (fin_ne (by dsimp; omega)) fun v hv ↦ by
            have hne : v.1 ≠ k := fun h ↦ hv (Fin.ext h)
            dsimp only [ex32LargeP]; split_ifs <;> first | omega | rfl
        simpa only [ex32ChainWalk, ← heq] using h1
  obtain ⟨e, heq⟩ := ex32ChainWalk_eq_cons hn (by omega : 1 ≤ n) le_rfl
  have htop := step_extend_lift hrun (ex32ChainWalk n hn (n - 1) (by omega)) e
    (p := ex32LargeP n ε n) (ex32LargeP n ε (n + 1)) (isMinSucc_of_only (ex32_adj_n hn))
    ⟨ex32_adj_nt n⟩
    (by rw [ex32W_step' hn (by dsimp; omega) (by dsimp; omega), ex32W_nt' hn rfl rfl]
        dsimp only [ex32LargeP]; split_ifs <;> try omega
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; linarith)
    (by rw [← heq]; exact hchain n le_rfl)
    (by rw [ex32W_step' hn (by dsimp; omega) (by dsimp; omega)]
        dsimp only [ex32LargeP]; split_ifs <;> try omega
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring)
    (fin_ne (by dsimp; omega)) fun v hv ↦ by
      have hne : v.1 ≠ n := fun h ↦ hv (Fin.ext h)
      dsimp only [ex32LargeP]; split_ifs <;> first | omega | rfl
  have htop' : seq (n + 1) = AuctionIterate.mkWalk (ex32TopWalk n hn)
      (liftP (ex32LargeP n ε (n + 1))) := by simpa only [ex32TopWalk, ← heq] using htop
  exact ⟨by rw [htop'], isAWPCRun_stutter hrun (by rw [htop']), by simp⟩

private def ex32WaveP (n : ℕ) (ε : ℝ) (k : ℕ) (v : Fin (n + 3)) : ℝ :=
  if v.1 = 0 then k * (1 + ε) else if v.1 ≤ k then ((k + 1 : ℝ) - v.1) * (1 + ε) else 0
private def ex32FwdP (n : ℕ) (ε : ℝ) (k r : ℕ) (v : Fin (n + 3)) : ℝ :=
  if v.1 < r then ((k + 1 : ℝ) - v.1) + (k + 1) * ε
  else if v.1 ≤ k then ((k + 1 : ℝ) - v.1) * (1 + ε) else 0
private def ex32BwdP (n : ℕ) (ε : ℝ) (k r : ℕ) (v : Fin (n + 3)) : ℝ :=
  if v.1 ≤ r then ((k + 1 : ℝ) - v.1) + (k + 1) * ε
  else if v.1 ≤ k + 1 then ((k + 2 : ℝ) - v.1) * (1 + ε) else 0
private lemma ex32_small_fwd {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / (n : ℝ))
    {seq : ℕ → AuctionIterate (ex32Graph n) 0}
    (hrun : IsAWPCRun (ex32Weight n) ε 0 ⟨n + 2, by omega⟩ (fun _ ↦ 0) seq)
    (m₀ k : ℕ) (hkn : k < n)
    (hm₀ : seq m₀ = AuctionIterate.mkWalk (.nil 0) (liftP (ex32WaveP n ε k))) :
    ∀ r (_ : 1 ≤ r) (_ : r ≤ k + 1), seq (m₀ + r) =
      AuctionIterate.mkWalk (ex32ChainWalk n hn r (by omega)) (liftP (ex32FwdP n ε k r)) :=
  fun r hr1 hrk ↦ by
  have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
  induction r, hr1 using Nat.le_induction with
  | base =>
    refine step_nil_lift hrun (ex32FwdP n ε k 1) (isMinSucc_of_only (ex32_adj_zero hn))
      ⟨ex32_adj01 hn⟩ hm₀ (by
        rw [ex32W_step' hn (by simp; omega) (by simp)]
        dsimp only [ex32WaveP, ex32FwdP]
        simp only [Fin.val_zero, ↓reduceIte, Nat.zero_lt_one, show (1 : ℕ) ≠ 0 by decide]
        split_ifs with hk
        · rw [max_eq_right (by push_cast; linarith)]; ring
        · have hk0 : k = 0 := by omega
          subst hk0; simp; linarith)
      (fin_ne (by dsimp; omega)) fun v hv ↦ by
        have hne : v.1 ≠ 0 := fun h ↦ hv (Fin.ext (by simpa using h))
        dsimp only [ex32WaveP, ex32FwdP]; split_ifs <;> first | omega | rfl
  | succ r hr1 ih =>
    have ihr := ih (by omega); obtain ⟨e, heq⟩ := ex32ChainWalk_eq_cons hn hr1 (by omega)
    have hmin := ex32_min_chain hn hr1 (by omega) (p := ex32FwdP n ε k r) fun h1 ↦ by
      subst h1; dsimp only [ex32FwdP]; split_ifs <;> try omega
      · have hk2 : ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k)]; exact_mod_cast (by omega : (k : ℤ) - 1 ≤ n - 2)
        have hne := mul_le_mul hk2 hε hε0.le (by exact_mod_cast (by omega : (0 : ℤ) ≤ n - 2))
        have hn0 : (0 : ℝ) < n := by linarith
        have hlt : ((n : ℝ) - 2) * (1 / (n : ℝ)) < 1 := by field_simp; linarith
        have hknr : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
        rw [Nat.cast_sub (by omega : 1 ≤ k)] at hne
        push_cast at hne hlt ⊢
        have hexp : ((k : ℝ) + 1 - 2) * (1 + ε) = (k : ℝ) - 1 + ((k : ℝ) - 1) * ε := by ring
        rw [hexp]; linarith
      · linarith
    have hs := step_extend_lift hrun (ex32ChainWalk n hn (r - 1) (by omega)) e
      (p := ex32FwdP n ε k r) (ex32FwdP n ε k (r + 1)) hmin ⟨ex32_adj_step (by omega)⟩
      (by rw [ex32W_step' hn (by dsimp; omega) (by dsimp; omega),
            ex32W_step' hn (by dsimp; omega) rfl]
          dsimp only [ex32FwdP]; split_ifs <;> try omega
          · rw [Nat.cast_sub hr1]; push_cast; ring_nf
            linarith [mul_nonneg (Nat.cast_nonneg r) hε0.le]
          · have hrk' : r = k := by omega
            rw [← hrk', Nat.cast_sub hr1]; push_cast; ring_nf
            linarith [mul_pos (by positivity : (0 : ℝ) < (r : ℝ) + 1) hε0])
      (by rw [← heq]; exact ihr)
      (by rw [ex32W_step' hn (by dsimp; omega) (by dsimp; omega)]
          dsimp only [ex32FwdP]; split_ifs <;> try omega
          rw [Nat.cast_sub hr1]; push_cast; ring)
      (fin_ne (by dsimp; omega)) fun v hv ↦ by
        have hne : v.1 ≠ r := fun h ↦ hv (Fin.ext h)
        dsimp only [ex32FwdP]; split_ifs <;> first | omega | rfl
    simpa only [ex32ChainWalk, ← heq, Nat.add_assoc] using hs
private lemma ex32_small_bwd {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / (n : ℝ))
    {seq : ℕ → AuctionIterate (ex32Graph n) 0}
    (hrun : IsAWPCRun (ex32Weight n) ε 0 ⟨n + 2, by omega⟩ (fun _ ↦ 0) seq)
    (m₁ k : ℕ) (hkn : k < n)
    (hm₁ : seq m₁ = AuctionIterate.mkWalk (ex32ChainWalk n hn (k + 1) (by omega))
      (liftP (ex32FwdP n ε k (k + 1)))) :
    seq (m₁ + 1) = AuctionIterate.mkWalk (ex32ChainWalk n hn k (by omega))
        (liftP (ex32BwdP n ε k k)) ∧
      (∀ d, d ≤ k - 1 → seq (m₁ + 1 + d) =
        AuctionIterate.mkWalk (ex32ChainWalk n hn (k - d) (by omega))
          (liftP (ex32BwdP n ε k (k - d)))) := by
  have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hkn_eps : ∀ m : ℕ, m ≤ n → (m : ℝ) * ε ≤ 1 := fun m hm ↦ by
    have hn0 : (0 : ℝ) < n := by linarith
    calc (m : ℝ) * ε ≤ (n : ℝ) * (1 / (n : ℝ)) :=
          mul_le_mul (by exact_mod_cast hm) hε hε0.le (by positivity)
      _ = 1 := by field_simp
  have htip : seq (m₁ + 1) = AuctionIterate.mkWalk (ex32ChainWalk n hn k (by omega))
      (liftP (ex32BwdP n ε k k)) := by
    have hmin : ∃ next : Fin (n + 3),
        ex32Weight n ⟨k + 1, by omega⟩ next = 1 ∧ ex32FwdP n ε k (k + 1) next = 0 ∧
        ∀ j, IsMinSucc (ex32Graph n) (ex32Weight n) (liftP (ex32FwdP n ε k (k + 1)))
          ⟨k + 1, by omega⟩ j ↔ j = next := by
      rcases eq_or_lt_of_le (by omega : k + 1 ≤ n) with hkn' | hkn'
      · refine ⟨⟨n + 2, by omega⟩, ex32W_nt' hn hkn' rfl,
          by dsimp only [ex32FwdP]; split_ifs <;> first | rfl | omega, ?_⟩
        have hEq : (⟨k + 1, by omega⟩ : Fin (n + 3)) = ⟨n, by omega⟩ := Fin.ext hkn'
        intro j; rw [hEq]; exact isMinSucc_of_only (ex32_adj_n hn) j
      · refine ⟨⟨k + 2, by omega⟩, ex32W_step' hn hkn' rfl,
          by dsimp only [ex32FwdP]; split_ifs <;> first | rfl | omega, ?_⟩
        exact ex32_min_chain hn (by omega) hkn' fun _ ↦ by
          rw [show k = 0 by omega]; dsimp only [ex32FwdP]; split_ifs <;> try omega
          linarith
    rcases hmin with ⟨next, hw, hp0, hmin⟩
    have hkn1 := hkn_eps (k + 1) (by omega)
    exact step_contract_lift hrun (ex32ChainWalk n hn k (by omega)) ⟨ex32_adj_step (by omega)⟩
      (p := ex32FwdP n ε k (k + 1)) (ex32BwdP n ε k k) hmin
      (by rw [ex32W_step' hn (by dsimp; omega) rfl, hw, hp0]
          dsimp only [ex32FwdP]; split_ifs <;> try omega
          push_cast at hkn1 ⊢; linarith)
      hm₁ (by rw [hw, hp0]; dsimp only [ex32BwdP]; split_ifs <;> try omega
              push_cast; ring)
      (fin_ne (by dsimp; omega)) fun v hv ↦ by
        have hne : v.1 ≠ k + 1 := fun h ↦ hv (Fin.ext h)
        dsimp only [ex32FwdP, ex32BwdP]; split_ifs <;> first | omega | rfl
  refine ⟨htip, fun d hd ↦ ?_⟩; induction d with
  | zero => simpa using htip
  | succ d ih =>
    have ihd := ih (by omega)
    have h2r : 2 ≤ k - d := by omega
    have hrn : k - d < n := by omega
    obtain ⟨e, heq⟩ := ex32ChainWalk_eq_cons hn (by omega : 1 ≤ k - d) (by omega)
    have hmul := hkn_eps (k - d) (by omega)
    have hc := step_contract_lift hrun (ex32ChainWalk n hn (k - d - 1) (by omega)) e
      (p := ex32BwdP n ε k (k - d)) (ex32BwdP n ε k (k - (d + 1)))
      (isMinSucc_of_only (ex32_adj_mid h2r hrn))
      (by rw [ex32W_step' hn (by dsimp; omega) (by dsimp; omega),
            ex32W_step' hn hrn (by simp)]
          dsimp only [ex32BwdP]; split_ifs <;> first
            | (exfalso; omega)
            | (zify [show d ≤ k by omega, show 1 ≤ k - d by omega] at hmul ⊢; linarith))
      (by rw [← heq]; exact ihd)
      (by rw [ex32W_step' hn hrn (by simp)]; dsimp only [ex32BwdP]
          split_ifs <;> first
            | (exfalso; omega)
            | (zify [show d ≤ k + 1 by omega, show d + 1 ≤ k by omega]; ring))
      (fin_ne (by dsimp; omega)) fun v hv ↦ by
        have hne : v.1 ≠ k - d := fun h ↦ hv (Fin.ext h)
        dsimp only [ex32BwdP]; split_ifs <;> first | omega | rfl
    exact hc.trans (ex32_mkWalk_cast hn (a := k - d - 1) (b := k - (d + 1))
      (by omega) (by omega) (by omega) (fun _ ↦ ex32BwdP n ε k (k - (d + 1))))
/-- For `n ≥ 2`, `0 < ε ≤ 1 / n`, and `p₀ = 0`, every AWPC run terminates at `n*(n+1)+3` with
optimal shortcut `(s, 1, 2', t)` of length `n`. -/
theorem ex32_small_eps {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / (n : ℝ))
    {seq : ℕ → AuctionIterate (ex32Graph n) 0}
    (hrun : IsAWPCRun (ex32Weight n) ε 0 ⟨n + 2, by omega⟩ (fun _ ↦ 0) seq) :
    (seq (n * (n + 1) + 3)).path = ⟨⟨n + 2, by omega⟩, ex32BotWalk n hn⟩ ∧
      (∀ m, n * (n + 1) + 3 ≤ m → seq m = seq (n * (n + 1) + 3)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_eps : (n : ℝ) * ε ≤ 1 := by
    calc (n : ℝ) * ε ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hε (by positivity)
      _ = 1 := by field_simp
  have hwave : ∀ k, k ≤ n - 1 → seq (k * (k + 1)) =
      AuctionIterate.mkWalk (.nil 0) (liftP (ex32WaveP n ε k)) := fun k hk ↦ by
    induction k with
    | zero => exact ((isAWPCRun_iff _ _ _ _ _ _).mp hrun).1.trans (AuctionIterate.ext rfl
        (funext fun v ↦ by
          dsimp [liftP, ex32WaveP]; split_ifs <;> first | (exfalso; omega) | simp))
    | succ k ih =>
      have hfw := ex32_small_fwd hn hε0 hε hrun (k * (k + 1)) k (by omega) (ih (by omega))
        (k + 1) (by omega) le_rfl
      obtain ⟨htip, hbwd⟩ := ex32_small_bwd hn hε0 hε hrun (k * (k + 1) + (k + 1)) k (by omega) hfw
      have hmul : (k + 1) * (k + 2) = k * (k + 1) + 2 * k + 2 := by ring
      rcases eq_or_lt_of_le (Nat.zero_le k) with h0 | hk0
      · subst h0
        have h2 : seq 2 = AuctionIterate.mkWalk (.nil 0) (liftP (ex32WaveP n ε 1)) :=
          htip.trans (AuctionIterate.ext rfl (funext fun v ↦ by
            dsimp only [liftP, ex32BwdP, ex32WaveP]; congr 1
            by_cases hv0 : v.1 = 0
            · simp [hv0]
            · by_cases hv1 : v.1 = 1
              · simp [hv1]; ring
              · simp [hv0, show ¬ v.1 ≤ 1 by omega]))
        simpa [hmul] using h2
      · have h1 : seq (k * (k + 1) + 2 * k + 1) =
            AuctionIterate.mkWalk (ex32ChainWalk n hn 1 (by omega)) (liftP (ex32BwdP n ε k 1)) := by
          rw [show k * (k + 1) + 2 * k + 1 = k * (k + 1) + (k + 1) + 1 + (k - 1) by omega]
          exact (hbwd (k - 1) le_rfl).trans
            (ex32_mkWalk_cast hn (a := k - (k - 1)) (b := 1) (by omega) (by omega) (by omega)
              (ex32BwdP n ε k))
        have hke : (k : ℝ) * ε < 1 := by
          have h1' := mul_le_mul (by exact_mod_cast (by omega : k ≤ n - 2) :
            (k : ℝ) ≤ (n - 2 : ℕ)) hε hε0.le (by positivity)
          have h2' : ((n - 2 : ℕ) : ℝ) * (1 / (n : ℝ)) < 1 := by
            rw [Nat.cast_sub hn]; push_cast; field_simp; linarith
          linarith
        have hε1 : ε ≤ 1 := hε.trans (div_le_self zero_le_one (by linarith : (1 : ℝ) ≤ n))
        have hmin := ex32_min_chain hn (r := 1) le_rfl (by omega) (p := ex32BwdP n ε k 1) fun _ ↦ by
          dsimp only [ex32BwdP]
          rw [ite_eq_right (by simp), ite_eq_left (by simp; omega),
            ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
          have hlt : (k : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : k + 2 ≤ n)
          push_cast; linarith
        have h1_lt : 1 < n + 3 := by omega
        have hc := step_contract_lift hrun (.nil 0) ⟨ex32_adj01 hn⟩ (p := ex32BwdP n ε k 1)
          (ex32WaveP n ε (k + 1)) hmin
          (by rw [ex32W_step' hn (by simp; omega) (by simp),
                ex32W_step' hn (by simp; omega) rfl]
              dsimp only [ex32BwdP]
              rw [ite_eq_left (by simp), ite_eq_right (by simp), ite_eq_left (by simp; omega)]
              push_cast; linarith)
          h1 (by rw [ex32W_step' hn (by simp; omega) rfl]
                 dsimp only [ex32BwdP, ex32WaveP]
                 rw [ite_eq_right (by simp), ite_eq_left (by simp; omega),
                   ite_eq_right (by simp), ite_eq_left (by simp)]
                 push_cast; ring)
          (fin_ne (by dsimp; rw [Nat.mod_eq_of_lt h1_lt]; omega)) fun v hv ↦ by
            have hne : v.1 ≠ 1 := fun h ↦
              hv (Fin.ext (by simpa [Nat.mod_eq_of_lt h1_lt] using h))
            dsimp only [ex32BwdP, ex32WaveP]
            by_cases hv0 : v.1 = 0
            · simp [hv0]; ring
            · have hv1 : ¬ v.1 ≤ 1 := by omega
              rw [ite_eq_right hv1, ite_eq_right hv0]; split_ifs <;> [(push_cast; ring); rfl]
        simpa only [hmul] using hc
  let k := n - 1
  have hfw := ex32_small_fwd hn hε0 hε hrun (k * (k + 1)) k (by omega) (hwave k le_rfl)
    (k + 1) (by omega) le_rfl
  obtain ⟨_, hbwd⟩ := ex32_small_bwd hn hε0 hε hrun (k * (k + 1) + (k + 1)) k (by omega) hfw
  have hm_eq : k * (k + 1) + (k + 1) + 1 + (k - 1) = n * (n + 1) - 1 := by
    dsimp [k]; zify [show 1 ≤ n by omega, show 1 ≤ n - 1 by omega,
      show 1 ≤ n * (n + 1) by nlinarith]; ring
  have h1 : seq (n * (n + 1) - 1) = AuctionIterate.mkWalk (ex32ChainWalk n hn 1 (by omega))
      (liftP (ex32BwdP n ε k 1)) := by
    rw [← hm_eq]; exact (hbwd (k - 1) le_rfl).trans
      (ex32_mkWalk_cast hn (a := k - (k - 1)) (b := 1) (by omega) (by omega)
        (by dsimp [k]; omega) (ex32BwdP n ε k))
  let pA : Fin (n + 3) → ℝ := fun v ↦
    if v.1 = 0 then n * (1 + ε) else if v.1 = 1 then n + ε
    else if v.1 ≤ n then ((n + 1 : ℝ) - v.1) * (1 + ε) else 0
  let pB : Fin (n + 3) → ℝ := fun v ↦ if v.1 = 0 then n + 1 + 2 * ε else pA v
  let pC : Fin (n + 3) → ℝ := fun v ↦ if v.1 = 1 then n + 2 * ε else pB v
  let pD : Fin (n + 3) → ℝ := fun v ↦ if v.1 = n + 1 then 2 * ε else pC v
  have hne_eps : ((n - 1 : ℕ) : ℝ) * ε > 0 :=
    mul_pos (by exact_mod_cast (by omega : 0 < n - 1)) hε0
  have h1_lt : 1 < n + 3 := by omega
  have hbwd0 : ex32BwdP n ε k 1 0 = n * (1 + ε) := by
    dsimp only [ex32BwdP, k]; rw [ite_eq_left (by simp)]
    simp [Nat.cast_sub (by omega : 1 ≤ n)]; ring
  have hbwd2 : ex32BwdP n ε k 1 ⟨2, by omega⟩ = ((n - 1 : ℕ) : ℝ) * (1 + ε) := by
    dsimp only [ex32BwdP, k]
    rw [ite_eq_right (by simp), ite_eq_left (by simp; omega), Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast; ring
  have hbwd_np1 : ex32BwdP n ε k 1 ⟨n + 1, by omega⟩ = 0 := by
    dsimp only [ex32BwdP, k]
    rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
  have hcA : seq (n * (n + 1)) = AuctionIterate.mkWalk (.nil 0) (liftP pA) := by
    have hmin := isMinSucc_lift (ex32_adj_12p n) (a := ex32Weight n) (p := ex32BwdP n ε k 1)
      fun j hj ↦ by
        rcases (ex32_adj_one hn j).mp hj with rfl | rfl
        · right
          rw [ex32W_12p' rfl rfl,
            ex32W_step' hn (by dsimp; rw [Nat.mod_eq_of_lt h1_lt]; omega) rfl,
            hbwd2, hbwd_np1, Nat.cast_sub (by omega : 1 ≤ n)]
          have hne_eps' := hne_eps; rw [Nat.cast_sub (by omega : 1 ≤ n)] at hne_eps'
          push_cast at hne_eps' ⊢; linarith
        · exact Or.inl rfl
    have hstep := step_contract_lift hrun (.nil 0) ⟨ex32_adj01 hn⟩ pA hmin
      (by rw [ex32W_step' hn (by simp; omega) (by simp), ex32W_12p' rfl rfl, hbwd0, hbwd_np1]
          linarith)
      h1 (by rw [ex32W_12p' rfl rfl, hbwd_np1]; simp [pA])
      (fin_ne (by dsimp; rw [Nat.mod_eq_of_lt h1_lt]; omega)) fun v hv ↦ by
        have hne : v.1 ≠ 1 := fun h ↦ hv (Fin.ext (by simpa [Nat.mod_eq_of_lt h1_lt] using h))
        dsimp only [ex32BwdP, pA, k]
        by_cases hv0 : v.1 = 0
        · simp [hv0, Nat.cast_sub (by omega : 1 ≤ n)]; ring
        · have hv1 : ¬ v.1 ≤ 1 := by omega
          by_cases hvn : v.1 ≤ n
          · have hvk : v.1 ≤ n - 1 + 1 := by omega
            rw [ite_eq_right hv1, ite_eq_left hvk, ite_eq_right hv0, ite_eq_right hne,
              ite_eq_left hvn, Nat.cast_sub (by omega : 1 ≤ n)]
            push_cast; ring
          · have hvk : ¬ v.1 ≤ n - 1 + 1 := by omega
            simp [hv0, hv1, hvn, hvk, hne]
    simpa [Nat.sub_add_cancel (by nlinarith : 1 ≤ n * (n + 1))] using hstep
  have hpA0 : pA 0 = n * (1 + ε) := by simp [pA]
  have hpA1 : pA ⟨1, by omega⟩ = n + ε := by simp [pA]
  have hB := step_nil_lift hrun pB (isMinSucc_of_only (ex32_adj_zero hn)) ⟨ex32_adj01 hn⟩ hcA
    (by rw [ex32W_step' hn (by simp; omega) (by simp), hpA0, hpA1]
        dsimp only [pB]; simp only [Fin.val_zero, ↓reduceIte]
        rw [max_eq_right (by linarith)]; ring)
    (fin_ne (by dsimp; omega)) fun v hv ↦ by
      dsimp only [pB]; rw [ite_eq_right fun h ↦ hv (Fin.ext (by simpa using h))]
  have hpB0 : pB 0 = n + 1 + 2 * ε := by simp [pB]
  have hpB2 : pB ⟨2, by omega⟩ = ((n - 1 : ℕ) : ℝ) * (1 + ε) := by
    dsimp only [pB, pA]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left hn, Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hpBnp1 : pB ⟨n + 1, by omega⟩ = 0 := by
    dsimp only [pB, pA]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  have hmin1_2p := isMinSucc_lift (ex32_adj_12p n) (a := ex32Weight n) (p := pB) fun j hj ↦ by
    rcases (ex32_adj_one hn j).mp hj with rfl | rfl
    · right
      rw [ex32W_12p' rfl rfl,
        ex32W_step' hn (by dsimp; rw [Nat.mod_eq_of_lt h1_lt]; omega) rfl, hpB2, hpBnp1]
      rw [Nat.cast_sub (by omega : 1 ≤ n)] at hne_eps ⊢; push_cast at hne_eps ⊢; linarith
    · exact Or.inl rfl
  have hC := step_extend_lift hrun (.nil 0) ⟨ex32_adj01 hn⟩ (p := pB) pC hmin1_2p ⟨ex32_adj_12p n⟩
    (by rw [ex32W_step' hn (by simp; omega) (by simp), ex32W_12p' rfl rfl, hpB0, hpBnp1]
        linarith)
    hB (by rw [ex32W_step' hn (by simp; omega) (by simp), hpB0]
           dsimp only [pC]; simp; ring)
    (fin_ne (by dsimp; rw [Nat.mod_eq_of_lt h1_lt]; omega)) fun v hv ↦ by
      dsimp only [pC]
      rw [ite_eq_right fun h ↦ hv (Fin.ext (by simpa [Nat.mod_eq_of_lt h1_lt] using h))]
  have hpC1 : pC ⟨1, by omega⟩ = n + 2 * ε := by simp [pC]
  have hpCnp2 : pC ⟨n + 2, by omega⟩ = 0 := by
    dsimp only [pC, pB, pA]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  have hD := step_extend_lift hrun (ex32ChainWalk n hn 1 (by omega)) ⟨ex32_adj_12p n⟩ pD
    (isMinSucc_of_only (ex32_adj_2p hn)) ⟨ex32_adj_2pt n⟩
    (by rw [ex32W_12p' rfl rfl, ex32W_2pt' hn rfl rfl, hpC1, hpCnp2]; linarith)
    hC (by rw [ex32W_12p' rfl rfl]; dsimp only [pD, pC]; simp)
    (fin_ne (by dsimp; omega)) fun v hv ↦ by
      dsimp only [pD]; rw [ite_eq_right fun h ↦ hv (Fin.ext h)]
  have hD' : seq (n * (n + 1) + 3) = AuctionIterate.mkWalk (ex32BotWalk n hn) (liftP pD) := by
    simpa only [ex32BotWalk, ex32ChainWalk, Nat.add_assoc] using hD
  exact ⟨by rw [hD'], isAWPCRun_stutter hrun (by rw [hD'])⟩

private def ex32CounterInv {n : ℕ} (hn : 2 ≤ n) (ε M : ℝ)
    (it : AuctionIterate (ex32Graph n) 0) : Prop :=
  (it.path = ⟨⟨n + 2, by omega⟩, ex32TopWalk n hn⟩ ∨
      ∃ (r : ℕ) (hr : r ≤ n), it.path = ⟨⟨r, by omega⟩, ex32ChainWalk n hn r hr⟩) ∧
    it.price ⟨n + 1, by omega⟩ = (M : WithTop ℝ) ∧ it.price ⟨n + 2, by omega⟩ = (0 : WithTop ℝ) ∧
    (∀ i (_ : i ≤ n), it.price ⟨i, by omega⟩ ≤ (((n + 1 : ℕ) : ℝ) * (1 + ε) : WithTop ℝ)) ∧
    (∀ r (hr : r ≤ n), it.path = ⟨⟨r, by omega⟩, ex32ChainWalk n hn r hr⟩ →
      ∀ j (_ : r < j) (_ : j ≤ n),
        it.price ⟨j, by omega⟩ ≤ (((n + 1 - j : ℕ) : ℝ) * (1 + ε) : WithTop ℝ))
private noncomputable def ex32Pot {n : ℕ} (ε : ℝ) (it : AuctionIterate (ex32Graph n) 0) : ℝ :=
  (∑ i : Fin (n + 1), WithTop.untopD 0 (it.price ⟨i.1, Nat.lt_of_lt_of_le i.isLt (by omega)⟩)) +
    (it.walk.length : ℝ) * (ε / 2)
private lemma ex32_counter_step {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {seq : ℕ → AuctionIterate (ex32Graph n) 0}
    (hrun : IsAWPCRun (ex32Weight n) ε 0 ⟨n + 2, by omega⟩
      (Function.update (fun _ ↦ 0) ⟨n + 1, by omega⟩ ((n : ℝ) * (1 + ε))) seq)
    (m : ℕ) (hm : ex32CounterInv hn ε ((n : ℝ) * (1 + ε)) (seq m)) :
    ex32CounterInv hn ε ((n : ℝ) * (1 + ε)) (seq (m + 1)) ∧
      ((seq m).path = ⟨⟨n + 2, by omega⟩, ex32TopWalk n hn⟩ ∨
        (seq (m + 1)).path = ⟨⟨n + 2, by omega⟩, ex32TopWalk n hn⟩ ∨
        ex32Pot ε (seq m) + ε / 2 ≤ ex32Pot ε (seq (m + 1))) := by
  let M : ℝ := (n : ℝ) * (1 + ε)
  have hinv_m := hrun.invariant (ex32Graph_isLoopless hn) (ex32_nonnegCycleWeights hn) hε.le m
  rcases hm with ⟨hpath, hp2p, hpt, hbd, htail⟩; rcases hpath with htop | ⟨r, hr, hch⟩
  · rw [isAWPCRun_stutter hrun (congrArg Sigma.fst htop) _ (Nat.le_succ m)]
    exact ⟨⟨Or.inl htop, hp2p, hpt, hbd, htail⟩, Or.inl htop⟩
  · have hm_term : (seq m).term = ⟨r, by omega⟩ := congrArg Sigma.fst hch
    have hstep := isAWPCRun_step_of_ne hrun (by rw [hm_term]; exact fin_ne (by dsimp; omega))
    have hp2p' : (seq (m + 1)).price ⟨n + 1, by omega⟩ = (M : WithTop ℝ) := by
      rw [awpcStep_price_eq_of_ne hstep (by rw [hm_term]; exact fin_ne (by dsimp; omega)), hp2p]
    have hpt' : (seq (m + 1)).price ⟨n + 2, by omega⟩ = 0 := by
      rw [awpcStep_price_eq_of_ne hstep (by rw [hm_term]; exact fin_ne (by dsimp; omega)), hpt]
    have hmono : ∀ v, (seq m).price v ≤ (seq (m + 1)).price v :=
      fun v ↦ hstep.price_mono hε.le ((awpcInvariant_iff _ _).mp hinv_m).1 v
    have hnot_top : ∀ k, (∀ i (_ : i ≤ n),
          (seq k).price ⟨i, by omega⟩ ≤ (((n + 1 : ℕ) : ℝ) * (1 + ε) : WithTop ℝ)) →
        ∀ i (hi : i ≤ n), (seq k).price ⟨i, by omega⟩ ≠ ⊤ := fun _ hki i hi ↦
      ne_top_of_le_ne_top WithTop.coe_ne_top (hki i hi)
    have hbd_upd : ∀ {k : ℕ} (hk : k ≤ n), (seq (m + 1)).price ⟨k, by omega⟩ ≤
          (((n + 1 : ℕ) : ℝ) * (1 + ε) : WithTop ℝ) → (seq m).term = ⟨k, by omega⟩ →
        ∀ i (_ : i ≤ n), (seq (m + 1)).price ⟨i, by omega⟩ ≤
          (((n + 1 : ℕ) : ℝ) * (1 + ε) : WithTop ℝ) := fun {k} _ hnew htk i hi ↦ by
      by_cases hik : i = k
      · subst hik; exact hnew
      · rw [awpcStep_price_eq_of_ne hstep (by rw [htk]; exact fin_ne (by dsimp; exact hik))]
        exact hbd i hi
    have hpot_len : (seq m).walk.length + 1 = (seq (m + 1)).walk.length →
        (∀ i (_ : i ≤ n), (seq (m + 1)).price ⟨i, by omega⟩ ≤
          (((n + 1 : ℕ) : ℝ) * (1 + ε) : WithTop ℝ)) →
        ex32Pot ε (seq m) + ε / 2 ≤ ex32Pot ε (seq (m + 1)) := fun hlen hbd' ↦ by
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (n + 1)))) fun i _ ↦
        untopD_mono (hnot_top _ hbd' i.1 (Nat.lt_succ_iff.mp i.isLt)) (hmono _)
      dsimp only [ex32Pot]; rw [← hlen]; push_cast; linarith
    have hext_bd : ∀ {k : ℕ} (hk : k < n), (seq m).price ⟨k, by omega⟩ +
        ((-ex32Weight n ⟨k, by omega⟩ ⟨k + 1, by omega⟩ : ℝ) : WithTop ℝ) ≤
        (((n + 1 : ℕ) : ℝ) * (1 + ε) : WithTop ℝ) := fun {k} hk ↦ by
      rw [ex32W_step' hn (by dsimp; omega) rfl]
      exact (add_le_add le_rfl (WithTop.coe_le_coe.mpr (by norm_num : (-1 : ℝ) ≤ 0))).trans
        (by simpa using hbd k (by omega))
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · have hit : seq m = AuctionIterate.mkWalk (.nil 0) (seq m).price := AuctionIterate.ext hch rfl
      rw [hit] at hstep; generalize hres : seq (m + 1) = it' at hstep
      cases hstep with
      | @extendOrigin _ _ j₁ hj e₁ =>
        have hj1 : j₁ = ⟨1, by omega⟩ :=
          (ex32_adj_zero hn j₁).mp ((isMinSucc_iff _ _ _ _ _).mp hj).1
        subst hj1
        have hp1 : (seq m).price ⟨1, by omega⟩ ≤ (M : WithTop ℝ) := by
          simpa [M] using htail 0 hr hch 1 (by omega) (by omega)
        have hmax : (seq (m + 1)).price ⟨0, by omega⟩ ≤
            (((n + 1 : ℕ) : ℝ) * (1 + ε) : WithTop ℝ) := by
          rw [hres, AuctionIterate.mkWalk_price,
            show (⟨0, by omega⟩ : Fin (n + 3)) = 0 from rfl, Function.update_self]
          refine max_le (hbd 0 (by omega)) ?_; rw [ex32W_step' hn (by simp; omega) (by simp)]
          calc (1 : WithTop ℝ) + (seq m).price ⟨1, by omega⟩ + ε
              ≤ 1 + (M : WithTop ℝ) + ε := add_le_add (add_le_add le_rfl hp1) le_rfl
            _ = (((n + 1 : ℕ) : ℝ) * (1 + ε) : WithTop ℝ) := by
              dsimp [M]; norm_cast; push_cast; ring
        have hbd' := hbd_upd (by omega) hmax hm_term
        have hpath' : (seq (m + 1)).path = ⟨⟨1, by omega⟩, ex32ChainWalk n hn 1 (by omega)⟩ := by
          rw [hres]; exact Sigma.ext rfl (heq_of_eq (by cases e₁; rfl))
        rw [← hres]
        refine ⟨⟨Or.inr ⟨1, by omega, hpath'⟩, hp2p', hpt', hbd', ?_⟩,
          Or.inr (Or.inr (hpot_len (by rw [hit, hres]; rfl) hbd'))⟩
        intro r' _ hch' j _ hjn
        have hr1 : r' = 1 := by
          have := congrArg Fin.val (congrArg Sigma.fst (hch'.symm.trans hpath'))
          simp at this; omega
        subst hr1
        rw [hres, AuctionIterate.mkWalk_price, Function.update_of_ne (fin_ne (by dsimp; omega))]
        exact htail 0 hr hch j (by omega) hjn
      | deadendOrigin _ _ hsink => exact absurd (ex32_adj01 hn) (hsink ⟨1, by omega⟩)
    · obtain ⟨e, heq⟩ := ex32ChainWalk_eq_cons hn hr0 hr
      have hit : seq m = AuctionIterate.mkWalk ((ex32ChainWalk n hn (r - 1) (by omega)).cons e)
          (seq m).price := AuctionIterate.ext (hch.trans (by rw [heq])) rfl
      have hr_min : ∀ {j₁}, IsMinSucc (ex32Graph n) (ex32Weight n) (seq m).price ⟨r, by omega⟩ j₁ →
          (r < n → j₁ = ⟨r + 1, by omega⟩) ∧ (r = n → j₁ = ⟨n + 2, by omega⟩) := by
        intro j₁ hj₁; rw [isMinSucc_iff] at hj₁; refine ⟨fun hrn ↦ ?_, fun hrn ↦ ?_⟩
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr0) with rfl | hr2
          · rcases (ex32_adj_one hn j₁).mp hj₁.1 with rfl | rfl
            · rfl
            · exfalso
              have hp2 : (seq m).price ⟨2, by omega⟩ ≤
                  (((n - 1 : ℕ) : ℝ) * (1 + ε) : WithTop ℝ) := by
                simpa using htail 1 hr hch 2 (by omega) hrn
              have hle := hj₁.2 ⟨2, by omega⟩ (ex32_adj_step (by omega))
              rw [ex32W_step' hn (j := ⟨2, by omega⟩) (by simp; omega) (by simp),
                ex32W_12p' rfl rfl, hp2p] at hle
              have hlt : (n : ℝ) + M ≤ 1 + ((n - 1 : ℕ) : ℝ) * (1 + ε) := by
                exact_mod_cast hle.trans (add_le_add le_rfl hp2)
              rw [Nat.cast_sub (by omega : 1 ≤ n)] at hlt
              have : (2 : ℝ) ≤ n := by exact_mod_cast hn
              dsimp [M] at hlt; push_cast at hlt; nlinarith
          · exact (ex32_adj_mid hr2 hrn j₁).mp hj₁.1
        · subst hrn; exact (ex32_adj_n hn j₁).mp hj₁.1
      rw [hit] at hstep; generalize hres : seq (m + 1) = it' at hstep
      cases hstep with
      | deadendContract _ _ _ _ hsink =>
        rcases lt_or_eq_of_le hr with hrn | hrn <;>
          [exact absurd (ex32_adj_step hrn) (hsink ⟨r + 1, by omega⟩);
           (subst r; exact absurd (ex32_adj_nt n) (hsink ⟨n + 2, by omega⟩))]
      | @extend _ _ _ j₁ _ _ _ hj₁ e'₁ hcond =>
        rcases lt_or_eq_of_le hr with hrn | hrn
        · have hj1 := (hr_min hj₁).1 hrn; subst hj1
          have hnew : (seq (m + 1)).price ⟨r, by omega⟩ ≤
              (((n + 1 : ℕ) : ℝ) * (1 + ε) : WithTop ℝ) := by
            rw [hres]; simpa only [Function.update_self, Nat.sub_add_cancel hr0]
              using hext_bd (k := r - 1) (by omega)
          have hbd' := hbd_upd hr hnew hm_term
          have hpath' : (seq (m + 1)).path =
              ⟨⟨r + 1, by omega⟩, ex32ChainWalk n hn (r + 1) hrn⟩ := by
            rw [hres]; refine Sigma.ext rfl (heq_of_eq ?_)
            have hcw : (ex32ChainWalk n hn (r - 1) (by omega)).cons e = ex32ChainWalk n hn r hr :=
              heq.symm
            simp only [ex32ChainWalk, hcw]
          rw [← hres]
          refine ⟨⟨Or.inr ⟨r + 1, hrn, hpath'⟩, hp2p', hpt', hbd', ?_⟩,
            Or.inr (Or.inr (hpot_len (by rw [hit, hres]; rfl) hbd'))⟩
          intro r' _ hch' j _ hjn
          have hr1 : r' = r + 1 := by
            have := congrArg Fin.val (congrArg Sigma.fst (hch'.symm.trans hpath'))
            simp at this; omega
          subst hr1
          rw [hres, AuctionIterate.mkWalk_price, Function.update_of_ne (fin_ne (by dsimp; omega))]
          exact htail r hr hch j (by omega) hjn
        · subst r; have hj1 := (hr_min hj₁).2 rfl; subst hj1
          have hnew : (seq (m + 1)).price ⟨n, by omega⟩ ≤
              (((n + 1 : ℕ) : ℝ) * (1 + ε) : WithTop ℝ) := by
            rw [hres]; simpa only [Function.update_self, Nat.sub_add_cancel (by omega : 1 ≤ n)]
              using hext_bd (k := n - 1) (by omega)
          have htop' : (seq (m + 1)).path = ⟨⟨n + 2, by omega⟩, ex32TopWalk n hn⟩ := by
            rw [hres]; refine Sigma.ext rfl (heq_of_eq ?_)
            have hcw : (ex32ChainWalk n hn (n - 1) (by omega)).cons e =
                ex32ChainWalk n hn n le_rfl := heq.symm
            simp only [ex32TopWalk, hcw]
          rw [← hres]
          refine ⟨⟨Or.inl htop', hp2p', hpt', hbd_upd le_rfl hnew hm_term, ?_⟩,
            Or.inr (Or.inl htop')⟩
          intro r' _ hch'; exfalso
          have := congrArg Fin.val (congrArg Sigma.fst (hch'.symm.trans htop'))
          simp at this; omega
      | @contract _ _ _ j₁ _ _ _ hj₁ hcond =>
        have hnew_r : (ex32Weight n ⟨r, by omega⟩ j₁ : WithTop ℝ) + (seq m).price j₁ + ε ≤
            (((n + 1 - r : ℕ) : ℝ) * (1 + ε) : WithTop ℝ) := by
          rcases lt_or_eq_of_le hr with hrn | hrn
          · have hj1 := (hr_min hj₁).1 hrn; subst hj1
            have hpj := htail r hr hch (r + 1) (by omega) hrn; rw [ex32W_step' hn hrn rfl]
            calc (1 : WithTop ℝ) + (seq m).price ⟨r + 1, by omega⟩ + ε
                ≤ 1 + (((n + 1 - (r + 1) : ℕ) : ℝ) * (1 + ε) : WithTop ℝ) + ε :=
                  add_le_add (add_le_add le_rfl hpj) le_rfl
              _ = (((n + 1 - r : ℕ) : ℝ) * (1 + ε) : WithTop ℝ) := by
                norm_cast; zify [show r + 1 ≤ n + 1 by omega, show r ≤ n + 1 by omega]; ring
          · subst r; have hj1 := (hr_min hj₁).2 rfl; subst hj1
            rw [ex32W_nt' hn rfl rfl, hpt, add_zero]
            have : (1 + ε : ℝ) = ((n + 1 - n : ℕ) : ℝ) * (1 + ε) := by
              rw [Nat.cast_sub (by omega : n ≤ n + 1)]; push_cast; ring
            exact_mod_cast this.le
        have hbd_r : (((n + 1 - r : ℕ) : ℝ) * (1 + ε) : WithTop ℝ) ≤
            (((n + 1 : ℕ) : ℝ) * (1 + ε) : WithTop ℝ) := by
          exact_mod_cast mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by omega : n + 1 - r ≤ n + 1)) (by linarith)
        have hbd' := hbd_upd hr
          (by rw [hres]; simpa [Function.update_self] using hnew_r.trans hbd_r) hm_term
        have hctr_le : (seq m).price ⟨r, by omega⟩ + (ε : WithTop ℝ) ≤
            (seq (m + 1)).price ⟨r, by omega⟩ := by
          have hdh := ((awpcInvariant_iff _ _).mp hinv_m).1; rw [hit] at hdh
          rw [hres]; simpa [Function.update_self] using
            AWPCStep.contract_price_add_le (ε := ε) hdh hcond
        have hpot : ex32Pot ε (seq m) + ε / 2 ≤ ex32Pot ε (seq (m + 1)) := by
          have hsum := sum_untopD_add_le
            (f := fun i : Fin (n + 1) ↦ (seq m).price ⟨i.1, Nat.lt_of_lt_of_le i.isLt (by omega)⟩)
            (g := fun i : Fin (n + 1) ↦
              (seq (m + 1)).price ⟨i.1, Nat.lt_of_lt_of_le i.isLt (by omega)⟩)
            (r := ⟨r, by omega⟩) (fun i ↦ hnot_top m hbd i.1 (Nat.lt_succ_iff.mp i.isLt))
            (fun i ↦ hnot_top (m + 1) hbd' i.1 (Nat.lt_succ_iff.mp i.isLt))
            (fun i ↦ hmono _) hctr_le
          have hlen : (seq (m + 1)).walk.length + 1 = (seq m).walk.length := by rw [hit, hres]; rfl
          dsimp only [ex32Pot]; rw [← hlen]; push_cast; linarith
        have hpath' : (seq (m + 1)).path =
            ⟨⟨r - 1, by omega⟩, ex32ChainWalk n hn (r - 1) (by omega)⟩ := by rw [hres]
        rw [← hres]
        refine ⟨⟨Or.inr ⟨r - 1, by omega, hpath'⟩, hp2p', hpt', hbd', ?_⟩, Or.inr (Or.inr hpot)⟩
        intro r' _ hch' j _ hjn
        have hr1 : r' = r - 1 := by
          have := congrArg Fin.val (congrArg Sigma.fst (hch'.symm.trans hpath'))
          simp at this; omega
        subst hr1; rw [hres, AuctionIterate.mkWalk_price]; by_cases hjr' : j = r
        · subst hjr'; simpa [Function.update_self] using hnew_r
        · rw [Function.update_of_ne (fin_ne (by dsimp; exact hjr'))]
          exact htail r hr hch j (by omega) hjn
/-- Section 3.3 non-projection counterexample (L444-445): for `n ≥ 2` and every `ε > 0`, taking
`p₀ = 0` except `p₀(2') = n * (1 + ε) > 0` forces termination on suboptimal `(s, 1, ..., n, t)`. -/
theorem ex32_non_projection_counterexample {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∀ {seq : ℕ → AuctionIterate (ex32Graph n) 0},
      IsAWPCRun (ex32Weight n) ε 0 ⟨n + 2, by omega⟩
        (Function.update (fun _ ↦ 0) ⟨n + 1, by omega⟩ M) seq →
      ∃ m, (seq m).path = ⟨⟨n + 2, by omega⟩, ex32TopWalk n hn⟩ ∧
        (∀ m', m ≤ m' → seq m' = seq m) ∧
        (∀ m', (seq m').path ≠ ⟨⟨n + 2, by omega⟩, ex32BotWalk n hn⟩) ∧
        walkWeight (ex32Weight n) (ex32BotWalk n hn) <
          walkWeight (ex32Weight n) (ex32TopWalk n hn) := by
  let M : ℝ := (n : ℝ) * (1 + ε)
  refine ⟨M, mul_pos (by exact_mod_cast (by omega : 0 < n)) (by linarith), fun {seq} hrun ↦ ?_⟩
  have hinv : ∀ m, ex32CounterInv hn ε M (seq m) := fun m ↦ by
    induction m with
    | zero =>
      rw [((isAWPCRun_iff _ _ _ _ _ _).mp hrun).1]
      refine ⟨Or.inr ⟨0, by omega, rfl⟩, by simp [Function.update_self],
        by rw [AuctionIterate.init_price, Function.update_of_ne (fin_ne (by dsimp; omega))]; rfl,
        ?_, ?_⟩
      · intro i _; rw [AuctionIterate.init_price, Function.update_of_ne (fin_ne (by dsimp; omega))]
        exact_mod_cast mul_nonneg (Nat.cast_nonneg _) (by linarith : (0 : ℝ) ≤ 1 + ε)
      · intro r _ _ j _ _
        rw [AuctionIterate.init_price, Function.update_of_ne (fin_ne (by dsimp; omega))]
        exact_mod_cast mul_nonneg (Nat.cast_nonneg _) (by linarith : (0 : ℝ) ≤ 1 + ε)
    | succ m ih => exact (ex32_counter_step hn hε hrun m ih).1
  obtain ⟨B, hB⟩ := exists_nat_gt
    ((((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) * (1 + ε)) + (n : ℝ) * (ε / 2)) / (ε / 2))
  have hB' : (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) * (1 + ε)) + (n : ℝ) * (ε / 2)) <
      (B : ℝ) * (ε / 2) := (div_lt_iff₀ (by linarith)).mp hB
  have hex : ∃ m, (seq m).path = ⟨⟨n + 2, by omega⟩, ex32TopWalk n hn⟩ := by
    by_contra hnone; push Not at hnone
    have hlow : ∀ k, k * (ε / 2) ≤ ex32Pot ε (seq k) := fun k ↦ by
      induction k with
      | zero =>
        rw [((isAWPCRun_iff _ _ _ _ _ _).mp hrun).1]; dsimp only [ex32Pot]
        have hz : ∀ i : Fin (n + 1), WithTop.untopD 0 ((AuctionIterate.init (ex32Graph n) 0
            (Function.update (fun _ ↦ 0) ⟨n + 1, by omega⟩ M)).price
            ⟨i.1, Nat.lt_of_lt_of_le i.isLt (by omega)⟩) = 0 := fun i ↦ by
          have hne : (⟨i.1, Nat.lt_of_lt_of_le i.isLt (by omega)⟩ : Fin (n + 3)) ≠
              ⟨n + 1, by omega⟩ := fin_ne (by dsimp; have := i.isLt; omega)
          simp [hne]
        simp [hz]
      | succ k ih =>
        rcases (ex32_counter_step hn hε hrun k (hinv k)).2 with h1 | h1 | hstep
        · exact absurd h1 (hnone k)
        · exact absurd h1 (hnone (k + 1))
        · push_cast; linarith
    have hup : ex32Pot ε (seq B) ≤
        ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) * (1 + ε)) + (n : ℝ) * (ε / 2) := by
      obtain ⟨hpath, _, _, hbd, _⟩ := hinv B
      rcases hpath with htop | ⟨r, hr, hch⟩
      · exact absurd htop (hnone B)
      · have hlen : (seq B).walk.length ≤ n := by
          have hw := congrArg (fun x : Σ u, ArrowWalk (ex32Graph n).AdjHom 0 u ↦ x.2.length) hch
          dsimp at hw; rw [hw, ex32ChainWalk_length hn r hr]; exact hr
        have hsum : ∑ i : Fin (n + 1), WithTop.untopD 0 ((seq B).price
              ⟨i.1, Nat.lt_of_lt_of_le i.isLt (by omega)⟩) ≤
            ∑ _ : Fin (n + 1), ((n + 1 : ℕ) : ℝ) * (1 + ε) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi' : i.1 ≤ n := Nat.lt_succ_iff.mp i.isLt
          rcases WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top
            (hbd i.1 hi')) with ⟨a, ha⟩
          have ha_le : a ≤ ((n + 1 : ℕ) : ℝ) * (1 + ε) := by
            have := hbd i.1 hi'; rw [← ha] at this; exact_mod_cast this
          simpa [← ha] using ha_le
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
        have hlen_r : ((seq B).walk.length : ℝ) * (ε / 2) ≤ (n : ℝ) * (ε / 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by linarith)
        dsimp only [ex32Pot]; linarith
    exact not_lt_of_ge ((hlow B).trans hup) hB'
  obtain ⟨m, hm⟩ := hex
  refine ⟨m, hm, isAWPCRun_stutter hrun (congrArg Sigma.fst hm), fun m' hbot ↦ ?_, by simp⟩
  rcases (hinv m').1 with htop | ⟨_, _, hch⟩
  · have hmem : (⟨n + 1, by omega⟩ : Fin (n + 3)) ∈ (ex32BotWalk n hn).vertices := by
      simp [ex32BotWalk, List.concat_eq_append]
    rw [htop] at hbot
    have hv := congrArg (fun x : Σ u, ArrowWalk (ex32Graph n).AdjHom 0 u ↦ x.2.vertices) hbot
    have hmem' : (⟨n + 1, by omega⟩ : Fin (n + 3)) ∈ (ex32TopWalk n hn).vertices := hv ▸ hmem
    simp only [ex32TopWalk, ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hmem'
    rcases hmem' with h1 | h2
    · have := ex32ChainWalk_mem_le hn le_rfl h1; simp at this
    · simp at h2
  · have := congrArg (fun x : Σ u, ArrowWalk (ex32Graph n).AdjHom 0 u ↦ x.1.1) (hch.symm.trans hbot)
    simp at this; omega
end Ex32Example

section Fig35Example
/-- Arc list of the 11-node unit-weight DAG in Fig. 3.5 (`0 = s`, `1..9`, `10 = t`). -/
def fig35Arcs : List (Fin 11 × Fin 11) :=
  [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (3, 6), (3, 7),
   (4, 7), (4, 8), (5, 9), (6, 10), (7, 10), (8, 10), (9, 10)]
/-- Eleven-node DAG of Fig. 3.5. -/
def fig35Graph : Digraph (Fin 11) where Adj i j := (i, j) ∈ fig35Arcs
/-- `fig35Graph` is acyclic. -/
theorem fig35Graph_isAcyclic : fig35Graph.IsAcyclic :=
  (Digraph.isAcyclic_iff_exists_linearOrder (D := fig35Graph)).mpr
    ⟨inferInstance, by dsimp only [fig35Graph]; decide⟩
/-- Initial prices of Fig. 3.5 (`(3, 3, 2, 3.2, 1, 1, 1.2, 1.5, 1, 1, -0.5)`). -/
noncomputable def fig35InitPrice : Fin 11 → ℝ :=
  ![3, 3, 2, 16 / 5, 1, 1, 6 / 5, 3 / 2, 1, 1, -1 / 2]
/-- Final `0.5`-CS prices of Fig. 3.5 (`p'_t = 0.2, p'_6 = 1.7, p'_7 = 1.7, p'_4 = 1.5`). -/
noncomputable def fig35FinalPrice : Fin 11 → ℝ :=
  ![3, 3, 2, 16 / 5, 3 / 2, 1, 17 / 10, 17 / 10, 1, 1, 1 / 5]
/-- `fig35InitPrice` satisfies `1`-CS on `fig35Graph` (with unit arc weights). -/
theorem fig35_init_one_cs :
    EpsCS (D := fig35Graph) (fun _ _ ↦ 1) 1 (fun v ↦ (fig35InitPrice v : WithTop ℝ)) (.nil 0) := by
  refine (epsCS_iff _ _ _ _).mpr ⟨fun i j hij ↦ ?_, by simp⟩
  simp only [fig35Graph, fig35Arcs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hij
  have hr : fig35InitPrice i ≤ 1 + fig35InitPrice j + 1 := by
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [fig35InitPrice]
  exact_mod_cast hr
/-- Under `ε' = 0.5`, `fig35InitPrice` violates `0.5`-CS on the exact 5 arcs
`[(1, 4), (3, 6), (3, 7), (6, 10), (7, 10)]` (caption L489 omits `(6, t)`). -/
theorem fig35_init_half_cs_violations :
    let viols : List (Fin 11 × Fin 11) := [(1, 4), (3, 6), (3, 7), (6, 10), (7, 10)]
    (∀ i j, fig35Graph.Adj i j → ((i, j) ∈ viols ↔
        ¬ ((fig35InitPrice i : WithTop ℝ) ≤ 1 + (fig35InitPrice j : WithTop ℝ) + (1 / 2 : ℝ)))) ∧
      ¬ EpsCS (D := fig35Graph) (fun _ _ ↦ 1) (1 / 2)
        (fun v ↦ (fig35InitPrice v : WithTop ℝ)) (.nil 0) := by
  intro viols; refine ⟨fun i j hij ↦ ?_, fun hcs ↦ ?_⟩
  · have hr : ((fig35InitPrice i : WithTop ℝ) ≤ 1 + (fig35InitPrice j : WithTop ℝ) + (1 / 2 : ℝ)) ↔
        fig35InitPrice i ≤ 1 + fig35InitPrice j + 1 / 2 := by exact_mod_cast Iff.rfl
    rw [hr]; simp only [fig35Graph, fig35Arcs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> · simp [viols, fig35InitPrice]; norm_num
  · have h610 := ((epsCS_iff _ _ _ _).mp hcs).1 6 10 (by dsimp [fig35Graph]; decide)
    have hr : fig35InitPrice 6 ≤ 1 + fig35InitPrice 10 + 1 / 2 := by exact_mod_cast h610
    norm_num [fig35InitPrice] at hr
/-- The 4 caption price-update steps (for nodes `t, 6, 7, 4`; caption L489 writes `1` for `4`)
transform `fig35InitPrice` into `fig35FinalPrice`. -/
theorem fig35_steps_eq_final :
    let p1 := Function.update fig35InitPrice 10 0
    let p2 := Function.update (Function.update p1 6 (17 / 10)) 10 (1 / 5)
    let p3 := Function.update p2 7 (17 / 10)
    Function.update p3 4 (3 / 2) = fig35FinalPrice := by
  ext v; fin_cases v <;> norm_num [fig35InitPrice, fig35FinalPrice]
/-- `fig35FinalPrice` satisfies `0.5`-CS on `fig35Graph`. -/
theorem fig35_final_half_cs :
    EpsCS (D := fig35Graph) (fun _ _ ↦ 1) (1 / 2)
      (fun v ↦ (fig35FinalPrice v : WithTop ℝ)) (.nil 0) := by
  refine (epsCS_iff _ _ _ _).mpr ⟨fun i j hij ↦ ?_, by simp⟩
  simp only [fig35Graph, fig35Arcs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hij
  have hr : fig35FinalPrice i ≤ 1 + fig35FinalPrice j + 1 / 2 := by
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [fig35FinalPrice]
  exact_mod_cast hr
end Fig35Example
end Papers.arxiv_2207_09588
