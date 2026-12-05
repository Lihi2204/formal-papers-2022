module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramis Movassagh, Mario Szegedy, Guanyang
   Wang, "Repeated averages on graphs", arXiv:2205.04535, https://arxiv.org/abs/2205.04535, DOI:
   https://doi.org/10.1214/24-aap2050. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04535.Basic

/-!
# Repeated Averages on Graphs: Lazy Process and Complete-Graph Extremality

Formalization of Section 5 (`sec:MC2`, `Thm:Expected_1-norm` / `thm: complete fastest, new process`,
and the Remark on pointwise non-monotonicity across graphs) of Movassagh–Szegedy–Wang
(`arXiv:2205.04535`):

- `lazyStep`, `lazyWalk`, `lazyWalkFin`, `lazyExpect`, and `lazyWalk_top_eq_avgWalk`: the lazy
  averaging process driven by i.i.d. uniform complete-graph edges `e ∈ E(K_n)`, performing
  `avgStep e v` when `e ∈ E(G)` and staying at `v` otherwise (`sec:MC2`).
- `lazy_l1Norm_sub_vecMean_antitone`: trajectorywise monotonicity of `‖v_G(t) - v̄‖₁` (Section 5.1).
- `lazy_complete_fastest` and `lazy_complete_fastest_sup`: complete-graph extremality in
  expectation, `𝔼_{v₀}[‖v_K(t) - v̄‖₁] ≤ 𝔼_{v₀}[‖v_G(t) - v̄‖₁]` for every `G`, `v₀`, and `t`
  (`Thm:Expected_1-norm` / `thm: complete fastest, new process`).
- `lazy_pointwise_not_le_complete`: explicit 5-vertex witness (`G = K_5 \ {s(0, 1)}`,
  `v₀ = e_0`, `t = 4`) showing that `‖v_K(t) - v̄‖₁ ≤ ‖v_G(t) - v̄‖₁` fails pointwise along a
  coupled complete-graph edge sequence (Section 5.2, Remark).
-/

namespace Papers.arxiv_2205_04535

open scoped BigOperators

public section

variable {V : Type*}

private noncomputable def extendCompleteEdgeSeq [Fintype V] [DecidableEq V]
    (hE : (⊤ : SimpleGraph V).edgeFinset.Nonempty) {t : ℕ}
    (σ : Fin t → (⊤ : SimpleGraph V).edgeFinset) :
    ℕ → (⊤ : SimpleGraph V).edgeFinset :=
  fun m ↦ if hm : m < t then σ ⟨m, hm⟩ else ⟨hE.choose, hE.choose_spec⟩

/-! ### Lazy averaging process (`sec:MC2`) -/

/-- Single step of the lazy averaging process (`sec:MC2`): averages the endpoints of `e` if
`e ∈ G.edgeSet` and leaves the vector unchanged otherwise. -/
noncomputable def lazyStep [DecidableEq V] (G : SimpleGraph V) (e : Sym2 V)
    (v : V → ℝ) : V → ℝ := by
  classical
  exact if e ∈ G.edgeSet then avgStep e v else v

lemma lazyStep_def [DecidableEq V] (G : SimpleGraph V) (e : Sym2 V) (v : V → ℝ) :
    lazyStep G e v = by classical exact if e ∈ G.edgeSet then avgStep e v else v := by rfl

lemma lazyStep_of_mem [DecidableEq V] (G : SimpleGraph V) {e : Sym2 V} (he : e ∈ G.edgeSet)
    (v : V → ℝ) :
    lazyStep G e v = avgStep e v := by
  classical
  simp [lazyStep, he]

lemma lazyStep_of_notMem [DecidableEq V] (G : SimpleGraph V) {e : Sym2 V} (he : e ∉ G.edgeSet)
    (v : V → ℝ) :
    lazyStep G e v = v := by
  classical
  simp [lazyStep, he]

lemma lazyStep_sub [DecidableEq V] (G : SimpleGraph V) (e : Sym2 V) (u v : V → ℝ) :
    lazyStep G e (u - v) = lazyStep G e u - lazyStep G e v := by
  classical
  by_cases he : e ∈ G.edgeSet
  · simp [lazyStep, he, avgStep_sub]
  · simp [lazyStep, he]

lemma lazyStep_const [DecidableEq V] (G : SimpleGraph V) (e : Sym2 V) (c : ℝ) :
    lazyStep G e (fun _ ↦ c) = fun _ ↦ c := by
  classical
  by_cases he : e ∈ G.edgeSet
  · simp [lazyStep, he, avgStep_const]
  · simp [lazyStep, he]

lemma sum_lazyStep [Fintype V] [DecidableEq V] (G : SimpleGraph V) (e : Sym2 V) (v : V → ℝ) :
    ∑ k : V, lazyStep G e v k = ∑ k : V, v k := by
  classical
  by_cases he : e ∈ G.edgeSet
  · simp [lazyStep, he, sum_avgStep]
  · simp [lazyStep, he]

/-- State vector `v_G(t)` of the lazy averaging process on `G` driven by an infinite sequence of
complete-graph edges `ω : ℕ → (⊤ : SimpleGraph V).edgeFinset` (`sec:MC2`). -/
noncomputable def lazyWalk [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v₀ : V → ℝ) : ℕ → (ℕ → (⊤ : SimpleGraph V).edgeFinset) → (V → ℝ)
  | 0, _ => v₀
  | t + 1, ω => lazyStep G (ω t).1 (lazyWalk G v₀ t ω)

@[simp]
lemma lazyWalk_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v₀ : V → ℝ) (ω : ℕ → (⊤ : SimpleGraph V).edgeFinset) :
    lazyWalk G v₀ 0 ω = v₀ := by rfl

@[simp]
lemma lazyWalk_succ [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v₀ : V → ℝ) (t : ℕ) (ω : ℕ → (⊤ : SimpleGraph V).edgeFinset) :
    lazyWalk G v₀ (t + 1) ω = lazyStep G (ω t).1 (lazyWalk G v₀ t ω) := by rfl

/-- Finite-horizon lazy walk on `Fin t → (⊤ : SimpleGraph V).edgeFinset`. -/
noncomputable def lazyWalkFin [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v₀ : V → ℝ) : {t : ℕ} → (Fin t → (⊤ : SimpleGraph V).edgeFinset) → (V → ℝ)
  | 0, _ => v₀
  | _ + 1, σ => lazyStep G (σ (Fin.last _)).1 (lazyWalkFin G v₀ (fun i ↦ σ i.castSucc))

lemma lazyWalkFin_succ [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v₀ : V → ℝ) {t : ℕ} (σ : Fin (t + 1) → (⊤ : SimpleGraph V).edgeFinset) :
    lazyWalkFin G v₀ σ =
      lazyStep G (σ (Fin.last t)).1 (lazyWalkFin G v₀ (fun i : Fin t ↦ σ i.castSucc)) := by rfl

lemma lazyWalk_eq_lazyWalkFin [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v₀ : V → ℝ) (t : ℕ) (ω : ℕ → (⊤ : SimpleGraph V).edgeFinset) :
    lazyWalk G v₀ t ω = lazyWalkFin G v₀ (fun i : Fin t ↦ ω i.val) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [lazyWalk_succ, lazyWalkFin, Fin.val_last, Fin.val_castSucc, ih]

/-- On the complete graph `⊤`, the lazy averaging process coincides identically with `avgWalk`. -/
theorem lazyWalk_top_eq_avgWalk [Fintype V] [DecidableEq V]
    (v₀ : V → ℝ) (t : ℕ) (ω : ℕ → (⊤ : SimpleGraph V).edgeFinset) :
    lazyWalk (⊤ : SimpleGraph V) v₀ t ω = avgWalk (⊤ : SimpleGraph V) v₀ t ω := by
  induction t with
  | zero => simp [lazyWalk_zero, avgWalk_zero]
  | succ t ih =>
    rw [lazyWalk_succ, avgWalk_succ, ih,
      lazyStep_of_mem _ (SimpleGraph.mem_edgeFinset.mp (ω t).2)]

/-- Expectation under the i.i.d. uniform product measure on infinite sequences of complete-graph
edges `ℕ → (⊤ : SimpleGraph V).edgeFinset` (`sec:MC2`). -/
noncomputable def lazyExpect (V : Type*) [Fintype V] [DecidableEq V]
    (hE : (⊤ : SimpleGraph V).edgeFinset.Nonempty)
    (f : (ℕ → (⊤ : SimpleGraph V).edgeFinset) → ℝ) : ℝ :=
  avgExpect (⊤ : SimpleGraph V) hE f

lemma lazyExpect_def (V : Type*) [Fintype V] [DecidableEq V]
    (hE : (⊤ : SimpleGraph V).edgeFinset.Nonempty)
    (f : (ℕ → (⊤ : SimpleGraph V).edgeFinset) → ℝ) :
    lazyExpect V hE f = avgExpect (⊤ : SimpleGraph V) hE f := by rfl

/-! ### Trajectorywise monotonicity (`Section 5.1`) -/

/-- Section 5.1: along every realization of the lazy process, `‖v_G(t) - v̄‖₁` is monotonically
non-increasing. -/
theorem lazy_l1Norm_sub_vecMean_antitone [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v₀ : V → ℝ) (ω : ℕ → (⊤ : SimpleGraph V).edgeFinset) :
    Antitone (fun t ↦ l1Norm (lazyWalk G v₀ t ω - vecMean v₀)) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rw [lazyWalk_succ]
  have hmean : lazyStep G (ω t).1 (vecMean v₀) = vecMean v₀ := by
    rw [vecMean_def]
    exact lazyStep_const G (ω t).1 _
  have hshift : lazyStep G (ω t).1 (lazyWalk G v₀ t ω) - vecMean v₀ =
      lazyStep G (ω t).1 (lazyWalk G v₀ t ω - vecMean v₀) := by
    rw [lazyStep_sub, hmean]
  rw [hshift]
  by_cases he : (ω t).1 ∈ G.edgeSet
  · rw [lazyStep_of_mem G he, l1Norm_def, l1Norm_def]
    simpa [convexPotential_def] using
      convexPotential_avgStep_le (convexOn_abs_rpow (le_refl 1)) (ω t).1
        (lazyWalk G v₀ t ω - vecMean v₀)
  · rw [lazyStep_of_notMem G he]

/-! ### Complete-graph extremality (`Thm:Expected_1-norm` / `thm: complete fastest, new process`) -/

/-- First-step Markov conditioning identity for `lazyWalk G`. -/
private lemma lazyExpect_state_succ_first [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hE : (⊤ : SimpleGraph V).edgeFinset.Nonempty) (v₀ : V → ℝ) (t : ℕ)
    (φ : (V → ℝ) → ℝ) :
    lazyExpect V hE (fun ω ↦ φ (lazyWalk G v₀ (t + 1) ω)) =
      ((⊤ : SimpleGraph V).edgeFinset.card : ℝ)⁻¹ *
        ∑ e : (⊤ : SimpleGraph V).edgeFinset,
          lazyExpect V hE (fun ω ↦ φ (lazyWalk G (lazyStep G e.1 v₀) t ω)) := by
  have hconv : ∀ (w : V → ℝ) (m : ℕ),
      lazyExpect V hE (fun ω ↦ φ (lazyWalk G w m ω)) =
        ((⊤ : SimpleGraph V).edgeFinset.card : ℝ)⁻¹ ^ m *
          ∑ σ : Fin m → (⊤ : SimpleGraph V).edgeFinset, φ (lazyWalkFin G w σ) := by
    intro w m
    have h1 : (fun ω : ℕ → (⊤ : SimpleGraph V).edgeFinset ↦ φ (lazyWalk G w m ω)) =
        fun ω ↦ φ (lazyWalkFin G w (fun j : Fin m ↦ ω j.val)) := by
      funext ω; simp [lazyWalk_eq_lazyWalkFin]
    rw [lazyExpect_def, h1]
    exact avgExpect_prefix_eq_finset_avg (⊤ : SimpleGraph V) hE m (fun σ ↦ φ (lazyWalkFin G w σ))
  rw [hconv v₀ (t + 1)]
  simp_rw [hconv _ t]
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm (((⊤ : SimpleGraph V).edgeFinset.card : ℝ)⁻¹),
    ← pow_succ]
  congr 1
  have hcons :
      ∀ (e : (⊤ : SimpleGraph V).edgeFinset) (σ : Fin t → (⊤ : SimpleGraph V).edgeFinset),
        lazyWalkFin G v₀ (Fin.cons e σ) = lazyWalkFin G (lazyStep G e.1 v₀) σ := by
    intro e
    induction t with
    | zero => intro σ; rfl
    | succ m ih =>
      intro σ
      have hlast :
          (Fin.cons e σ : Fin (m + 2) → (⊤ : SimpleGraph V).edgeFinset) (Fin.last (m + 1)) =
            σ (Fin.last m) := by
        rw [← Fin.succ_last, Fin.cons_succ]
      have hinit :
          (fun i : Fin (m + 1) ↦
            (Fin.cons e σ : Fin (m + 2) → (⊤ : SimpleGraph V).edgeFinset) i.castSucc) =
            Fin.cons e (fun j : Fin m ↦ σ j.castSucc) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp
      conv_lhs => rw [lazyWalkFin_succ]
      conv_rhs => rw [lazyWalkFin_succ]
      rw [hlast, hinit, ih]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    (Fin.consEquiv (fun _ : Fin (t + 1) ↦ (⊤ : SimpleGraph V).edgeFinset)).symm _ _ ?_
  intro σ
  have hrec : Fin.cons (σ 0) (Fin.tail σ) = σ := Fin.cons_self_tail σ
  have := hcons (σ 0) (Fin.tail σ)
  rw [hrec] at this
  simpa [Fin.consEquiv] using congrArg φ this

/-- Theorem `Thm:Expected_1-norm` (`thm: complete fastest, new process`): for every graph `G`
(when `K_n` has at least one edge), every initial vector `v₀`, and every time `t`, the complete
graph achieves the smallest expected `L¹` distance to the mean under the lazy process. -/
theorem lazy_complete_fastest [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hE : (⊤ : SimpleGraph V).edgeFinset.Nonempty)
    (v₀ : V → ℝ) (t : ℕ) :
    lazyExpect V hE (fun ω ↦ l1Norm (lazyWalk (⊤ : SimpleGraph V) v₀ t ω - vecMean v₀)) ≤
      lazyExpect V hE (fun ω ↦ l1Norm (lazyWalk G v₀ t ω - vecMean v₀)) := by
  induction t generalizing v₀ with
  | zero =>
    rw [lazyExpect_def, lazyExpect_def]
    exact le_rfl
  | succ t ih =>
    rw [lazyExpect_state_succ_first (⊤ : SimpleGraph V) hE v₀ t
          (fun w ↦ l1Norm (w - vecMean v₀)),
      lazyExpect_state_succ_first G hE v₀ t (fun w ↦ l1Norm (w - vecMean v₀))]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_) (by positivity)
    have hmean_top : vecMean (lazyStep (⊤ : SimpleGraph V) e.1 v₀) = vecMean v₀ := by
      funext k; simp [vecMean_apply, sum_lazyStep]
    have hmean_G : vecMean (lazyStep G e.1 v₀) = vecMean v₀ := by
      funext k; simp [vecMean_apply, sum_lazyStep]
    conv_lhs => rw [← hmean_top]
    conv_rhs => rw [← hmean_G]
    by_cases he : e.1 ∈ G.edgeSet
    · have hstep_eq : lazyStep (⊤ : SimpleGraph V) e.1 v₀ = lazyStep G e.1 v₀ := by
        rw [lazyStep_of_mem _ (SimpleGraph.mem_edgeFinset.mp e.2), lazyStep_of_mem G he]
      rw [hstep_eq]
      exact ih (lazyStep G e.1 v₀)
    · rw [lazyStep_of_mem _ (SimpleGraph.mem_edgeFinset.mp e.2), lazyStep_of_notMem G he]
      have hconv_top :
          lazyExpect V hE
              (fun ω ↦ l1Norm (lazyWalk (⊤ : SimpleGraph V) (avgStep e.1 v₀) t ω -
                vecMean (avgStep e.1 v₀))) ≤
            lazyExpect V hE
              (fun ω ↦ l1Norm (lazyWalk (⊤ : SimpleGraph V) v₀ t ω - vecMean v₀)) := by
        simp_rw [lazyWalk_top_eq_avgWalk, lazyExpect_def]
        rcases e with ⟨val, prop⟩
        induction val using Sym2.ind with
        | _ a b =>
          let σ : V ≃ V := Equiv.swap a b
          have havg_comb :
              avgStep s(a, b) v₀ =
                ∑ b_idx ∈ (Finset.univ : Finset Bool),
                  ((1 / 2 : ℝ)) • (if b_idx then v₀ else v₀ ∘ σ.symm) := by
            rw [Fintype.sum_bool]
            funext k
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ↓reduceIte, Bool.false_eq_true,
              avgStep_mk, σ, Equiv.symm_swap, Function.comp_apply]
            by_cases hka : k = a
            · subst hka; simp; ring
            · by_cases hkb : k = b
              · subst hkb; simp; ring
              · simp [Equiv.swap_apply_of_ne_of_ne hka hkb, hka, hkb]; ring
          rw [havg_comb]
          have hcomb := avgExpect_l1Norm_convex_comb (⊤ : SimpleGraph V) hE
            (Finset.univ : Finset Bool) (fun _ ↦ (1 / 2 : ℝ))
            (fun b_idx ↦ if b_idx then v₀ else v₀ ∘ σ.symm) (fun _ _ ↦ by norm_num) t
          let iso : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V) :=
            { toEquiv := σ
              map_rel_iff' := fun {x y} ↦ by simp [σ.injective.eq_iff] }
          have hiso :
              avgExpect (⊤ : SimpleGraph V) hE
                (fun ω ↦ l1Norm (avgWalk (⊤ : SimpleGraph V) (v₀ ∘ σ.symm) t ω -
                  vecMean (v₀ ∘ σ.symm))) =
              avgExpect (⊤ : SimpleGraph V) hE
                (fun ω ↦ l1Norm (avgWalk (⊤ : SimpleGraph V) v₀ t ω - vecMean v₀)) := by
            have hmean_iso : vecMean (v₀ ∘ σ.symm) = vecMean v₀ ∘ iso.symm := by
              funext k
              simp only [vecMean_apply, Function.comp_apply, iso]
              congr 1
              exact Equiv.sum_comp σ.symm v₀
            have h1 := avgExpect_state_iso iso hE hE v₀ t
              (fun w ↦ l1Norm (w - vecMean v₀ ∘ iso.symm))
            have h2 :
                (fun ω : ℕ → (⊤ : SimpleGraph V).edgeFinset ↦
                  l1Norm (avgWalk (⊤ : SimpleGraph V) v₀ t ω ∘ iso.symm -
                    vecMean v₀ ∘ iso.symm)) =
                fun ω ↦ l1Norm (avgWalk (⊤ : SimpleGraph V) v₀ t ω - vecMean v₀) := by
              funext ω
              exact l1Norm_equiv iso.toEquiv (avgWalk (⊤ : SimpleGraph V) v₀ t ω - vecMean v₀)
            rw [h2] at h1
            rw [hmean_iso]
            exact h1
          have hsum_half :
              (∑ b_idx ∈ (Finset.univ : Finset Bool),
                (1 / 2 : ℝ) *
                  avgExpect (⊤ : SimpleGraph V) hE
                    (fun ω ↦ l1Norm (avgWalk (⊤ : SimpleGraph V)
                      (if b_idx then v₀ else v₀ ∘ σ.symm) t ω -
                      vecMean (if b_idx then v₀ else v₀ ∘ σ.symm)))) =
                avgExpect (⊤ : SimpleGraph V) hE
                  (fun ω ↦ l1Norm (avgWalk (⊤ : SimpleGraph V) v₀ t ω - vecMean v₀)) := by
            rw [Fintype.sum_bool]
            simp only [↓reduceIte, Bool.false_eq_true, hiso]
            ring
          exact hcomb.trans_eq hsum_half
      exact hconv_top.trans (ih v₀)

/-- Worst-case `L¹`-sphere supremum form of `lazy_complete_fastest` (Section 5.2, equation
`\sup_{\|v\|_1 = 1} \mathbb{E}_v[T_K(t)] \le \sup_{\|v\|_1 = 1} \mathbb{E}_v[T_G(t)]`). -/
theorem lazy_complete_fastest_sup [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) (hE : (⊤ : SimpleGraph V).edgeFinset.Nonempty) (t : ℕ) :
    sSup {r : ℝ | ∃ v₀ : V → ℝ, l1Norm v₀ = 1 ∧
        r = lazyExpect V hE
          (fun ω ↦ l1Norm (lazyWalk (⊤ : SimpleGraph V) v₀ t ω - vecMean v₀))} ≤
      sSup {r : ℝ | ∃ v₀ : V → ℝ, l1Norm v₀ = 1 ∧
        r = lazyExpect V hE (fun ω ↦ l1Norm (lazyWalk G v₀ t ω - vecMean v₀))} := by
  obtain ⟨i₀, _, _⟩ := exists_pair_ne V
  have hne :
      {r : ℝ | ∃ v₀ : V → ℝ, l1Norm v₀ = 1 ∧
        r = lazyExpect V hE
          (fun ω ↦ l1Norm (lazyWalk (⊤ : SimpleGraph V) v₀ t ω - vecMean v₀))}.Nonempty :=
    ⟨_, stdBasis i₀, l1Norm_stdBasis i₀, rfl⟩
  have hbdd :
      BddAbove {r : ℝ | ∃ v₀ : V → ℝ, l1Norm v₀ = 1 ∧
        r = lazyExpect V hE (fun ω ↦ l1Norm (lazyWalk G v₀ t ω - vecMean v₀))} := by
    refine ⟨2, ?_⟩
    rintro r ⟨v₀, hv₀, rfl⟩
    have hconv :
        lazyExpect V hE (fun ω ↦ l1Norm (lazyWalk G v₀ t ω - vecMean v₀)) =
          ((⊤ : SimpleGraph V).edgeFinset.card : ℝ)⁻¹ ^ t *
            ∑ σ : Fin t → (⊤ : SimpleGraph V).edgeFinset,
              l1Norm (lazyWalkFin G v₀ σ - vecMean v₀) := by
      have h1 : (fun ω : ℕ → (⊤ : SimpleGraph V).edgeFinset ↦
          l1Norm (lazyWalk G v₀ t ω - vecMean v₀)) =
          fun ω ↦ l1Norm (lazyWalkFin G v₀ (fun j : Fin t ↦ ω j.val) - vecMean v₀) := by
        funext ω; simp [lazyWalk_eq_lazyWalkFin]
      rw [lazyExpect_def, h1]
      exact avgExpect_prefix_eq_finset_avg (⊤ : SimpleGraph V) hE t
        (fun σ ↦ l1Norm (lazyWalkFin G v₀ σ - vecMean v₀))
    have hEpos : (0 : ℝ) < ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
    have hpow : (0 : ℝ) < ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) ^ t := pow_pos hEpos t
    have hterm : ∀ σ : Fin t → (⊤ : SimpleGraph V).edgeFinset,
        l1Norm (lazyWalkFin G v₀ σ - vecMean v₀) ≤ 2 := by
      intro σ
      let ω : ℕ → (⊤ : SimpleGraph V).edgeFinset := extendCompleteEdgeSeq hE σ
      have hσ : lazyWalkFin G v₀ σ = lazyWalk G v₀ t ω := by
        rw [lazyWalk_eq_lazyWalkFin]
        congr 1
        funext m
        dsimp only [ω, extendCompleteEdgeSeq]
        split_ifs with h
        · rfl
        · exact absurd m.isLt h
      rw [hσ]
      have hanti := lazy_l1Norm_sub_vecMean_antitone G v₀ ω (Nat.zero_le t)
      simp only [lazyWalk_zero] at hanti
      have h0 : l1Norm (v₀ - vecMean v₀) ≤ 2 := by
        have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        have htri : l1Norm (v₀ - vecMean v₀) ≤ l1Norm v₀ + l1Norm (vecMean v₀) := by
          simpa [sub_eq_add_neg, l1Norm_neg] using l1Norm_add_le v₀ (-vecMean v₀)
        have hmean : l1Norm (vecMean v₀) ≤ 1 := by
          rw [l1Norm_def]
          simp only [vecMean_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, abs_mul,
            abs_of_pos (inv_pos.mpr hn_pos)]
          have habs : |∑ i : V, v₀ i| ≤ 1 :=
            (Finset.abs_sum_le_sum_abs _ _).trans (by rw [← l1Norm_def]; exact le_of_eq hv₀)
          calc (Fintype.card V : ℝ) * ((Fintype.card V : ℝ)⁻¹ * |∑ i : V, v₀ i|)
              = |∑ i : V, v₀ i| := by field_simp [hn_pos.ne']
            _ ≤ 1 := habs
        have hv₀_le : l1Norm v₀ ≤ 1 := le_of_eq hv₀
        linarith
      exact hanti.trans h0
    rw [hconv]
    calc ((⊤ : SimpleGraph V).edgeFinset.card : ℝ)⁻¹ ^ t *
          ∑ σ : Fin t → (⊤ : SimpleGraph V).edgeFinset, l1Norm (lazyWalkFin G v₀ σ - vecMean v₀)
        ≤ ((⊤ : SimpleGraph V).edgeFinset.card : ℝ)⁻¹ ^ t *
            ∑ _σ : Fin t → (⊤ : SimpleGraph V).edgeFinset, (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hterm σ) (by positivity)
      _ = 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_coe (⊤ : SimpleGraph V).edgeFinset,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, inv_pow]
          field_simp [hpow.ne']
  refine csSup_le hne ?_
  rintro r ⟨v₀, hv₀, rfl⟩
  exact (lazy_complete_fastest G hE v₀ t).trans (le_csSup hbdd ⟨v₀, hv₀, rfl⟩)

/-! ### Pointwise failure counterexample (Section 5.2, Remark) -/

/-- Remark (Section 5.2, lines 1700–1718): `T_K(t) ≤ T_G(t)` holds in expectation, NOT pointwise
along every coupled edge sequence. On `K_5 \ {s(0, 1)}` starting at `e_0`, the 4-step prefix
`s(0, 1), s(0, 2), s(0, 3), s(2, 4)` produces `T_G(4) = 2 / 5 < 3 / 5 = T_K(4)`. -/
theorem lazy_pointwise_not_le_complete :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj) (v₀ : Fin 5 → ℝ) (t : ℕ)
      (ω : ℕ → (⊤ : SimpleGraph (Fin 5)).edgeFinset),
      G.Connected ∧
        l1Norm (lazyWalk G v₀ t ω - vecMean v₀) <
          l1Norm (lazyWalk (⊤ : SimpleGraph (Fin 5)) v₀ t ω - vecMean v₀) := by
  let G : SimpleGraph (Fin 5) :=
    (⊤ : SimpleGraph (Fin 5)) \ SimpleGraph.fromEdgeSet {s((0 : Fin 5), (1 : Fin 5))}
  have hG_conn : G.Connected := by decide
  let e01 : (⊤ : SimpleGraph (Fin 5)).edgeFinset := ⟨s(0, 1), by decide⟩
  let e02 : (⊤ : SimpleGraph (Fin 5)).edgeFinset := ⟨s(0, 2), by decide⟩
  let e03 : (⊤ : SimpleGraph (Fin 5)).edgeFinset := ⟨s(0, 3), by decide⟩
  let e24 : (⊤ : SimpleGraph (Fin 5)).edgeFinset := ⟨s(2, 4), by decide⟩
  let ω : ℕ → (⊤ : SimpleGraph (Fin 5)).edgeFinset := fun k ↦
    match k with
    | 0 => e01
    | 1 => e02
    | 2 => e03
    | _ => e24
  refine ⟨G, inferInstance, stdBasis 0, 4, ω, hG_conn, ?_⟩
  have he01_not : s((0 : Fin 5), (1 : Fin 5)) ∉ G.edgeSet := by decide
  have he02_mem : s((0 : Fin 5), (2 : Fin 5)) ∈ G.edgeSet := by decide
  have he03_mem : s((0 : Fin 5), (3 : Fin 5)) ∈ G.edgeSet := by decide
  have he24_mem : s((2 : Fin 5), (4 : Fin 5)) ∈ G.edgeSet := by decide
  have he01_top : s((0 : Fin 5), (1 : Fin 5)) ∈ (⊤ : SimpleGraph (Fin 5)).edgeSet := by decide
  have he02_top : s((0 : Fin 5), (2 : Fin 5)) ∈ (⊤ : SimpleGraph (Fin 5)).edgeSet := by decide
  have he03_top : s((0 : Fin 5), (3 : Fin 5)) ∈ (⊤ : SimpleGraph (Fin 5)).edgeSet := by decide
  have he24_top : s((2 : Fin 5), (4 : Fin 5)) ∈ (⊤ : SimpleGraph (Fin 5)).edgeSet := by decide
  have hmean : vecMean (stdBasis (0 : Fin 5)) = fun _ ↦ (1 / 5 : ℝ) := by
    funext k; simp
  have hG4 :
      lazyWalk G (stdBasis 0) 4 ω =
        avgStep s(2, 4) (avgStep s(0, 3) (avgStep s(0, 2) (stdBasis 0))) := by
    simp only [lazyWalk, ω, e01, e02, e03, e24,
      lazyStep_of_notMem G he01_not, lazyStep_of_mem G he02_mem,
      lazyStep_of_mem G he03_mem, lazyStep_of_mem G he24_mem]
  have hK4 :
      lazyWalk (⊤ : SimpleGraph (Fin 5)) (stdBasis 0) 4 ω =
        avgStep s(2, 4) (avgStep s(0, 3) (avgStep s(0, 2) (avgStep s(0, 1) (stdBasis 0)))) := by
    simp only [lazyWalk, ω, e01, e02, e03, e24,
      lazyStep_of_mem _ he01_top, lazyStep_of_mem _ he02_top,
      lazyStep_of_mem _ he03_top, lazyStep_of_mem _ he24_top]
  have hnormG : l1Norm (lazyWalk G (stdBasis 0) 4 ω - vecMean (stdBasis 0)) = 2 / 5 := by
    rw [hG4, hmean, l1Norm_def, Fin.sum_univ_five]
    simp only [Pi.sub_apply, avgStep_mk, stdBasis_apply]
    norm_num
  have hnormK :
      l1Norm (lazyWalk (⊤ : SimpleGraph (Fin 5)) (stdBasis 0) 4 ω - vecMean (stdBasis 0)) =
        3 / 5 := by
    rw [hK4, hmean, l1Norm_def, Fin.sum_univ_five]
    simp only [Pi.sub_apply, avgStep_mk, stdBasis_apply]
    norm_num
  linarith

end

end Papers.arxiv_2205_04535
