module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Werner, Tim Zeitz, "Combining
   Predicted and Live Traffic with Time-Dependent A* Potentials", arXiv:2207.00381,
   https://arxiv.org/abs/2207.00381, DOI: https://doi.org/10.4230/LIPIcs.ESA.2022.89. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00381.AStar
public import Papers.arxiv_2207_00381.ContractionHierarchy
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Interval

/-!
# Multi-Metric Potentials (MMP) and Metric Switching

This module formalizes Section 3.1 (Multi-Metric Potentials), the shared-topology perfect
customization of MMP (Appendix C.1), and Appendix C.2 (MMP Metric Switching) of
Nils Werner and Tim Zeitz, *Combining Predicted and Live Traffic with Time-Dependent A\*
Potentials* (`arXiv:2207.00381`, ESA 2022).

## Main definitions

- `intervalMinFun`, `intervalMinWeight`: interval-minimum static lower-bound weights
  $l[\tau', \tau''](e) = \min_{\tau' \le \tau \le \tau''} w(e, \tau)$ (`main.tex:372, 397`).
- `mmpUpperBound`: pessimistic arrival-time upper bound
  $\tau^{\max} = \tau^{\mathrm{dep}} + \mathcal{D}_{c_{\max}^+}(s, t)$ (`main.tex:378, 401`).
- `mmpPotential`, `mmpReducedPotential`: Multi-Metric Potential evaluated by Lazy RPHAST on
  $G^+$ and on the shared perfectly-customized graph $G^*$ (`main.tex:403, 980-985`).
- `selectNestedIdx`, `idealMetricSwitchPotential`, `IsValidSwitchMemo`, `memoSwitchEval`:
  nested-interval MMP metric switching and memoized Lazy RPHAST reuse (`main.tex:995-1008`).

## Main results

- `mmpPotential_strongFIFO`, `mmpPotential_feasibleOnInterval`, `mmpPotential_astar_target_exact`,
  `mmpPotential_astar_exact_and_no_reopen`, `mmpPotential_combined_astar_exact`,
  `mmpPotential_combined_astar_target_exact`:
  full correctness, zero reopening, and $\le |V|$ settled-vertex bound for MMP (with
  target-settlement exactness also proved unconditionally without target reachability).
- `mmpReducedPotential_eq_mmpPotential`: shared-topology perfect customization preserves MMP
  identically across all interval lower bounds (`main.tex:980-985`).
- `idealMetricSwitchPotential_strongFIFO`, `idealMetricSwitchPotential_feasibleOnInterval`,
  `memoSwitchEval_le_upDownDist`: soundness of nested-interval ideal and memoized metric switching.
- `counterexample_mmp_out_of_window`, `counterexample_memoized_metricSwitch_not_feasible`,
  `counterexample_nonNested_metricSwitch_not_FIFO`: sharpness and counterexample witnesses.
-/

namespace Papers.arxiv_2207_00381

open TauCeti

public section

universe u

/-! ### Interval-Minimum Static Weight Functions (`main.tex:372, 392, 397`) -/

/-- Interval minimum $\min_{\tau' \le \tau \le \tau''} f(\tau)$ for any time-dependent function
`f : ℤ → ℕ` on a nonempty closed integer interval `[τ', τ'']` (`main.tex:372`). -/
def intervalMinFun (f : ℤ → ℕ) (τ' τ'' : ℤ) (h : τ' ≤ τ'') : ℕ :=
  (Finset.Icc τ' τ'').inf' (Finset.nonempty_Icc.2 h) f

/-- `intervalMinFun f τ' τ'' h` lower-bounds `f τ` for every `τ ∈ [τ', τ'']`. -/
theorem intervalMinFun_le (f : ℤ → ℕ) {τ' τ'' τ : ℤ} (h : τ' ≤ τ'')
    (hlo : τ' ≤ τ) (hhi : τ ≤ τ'') :
    intervalMinFun f τ' τ'' h ≤ f τ :=
  Finset.inf'_le f (Finset.mem_Icc.2 ⟨hlo, hhi⟩)

/-- `a ≤ intervalMinFun f τ' τ'' h` iff `a ≤ f τ` for all `τ ∈ [τ', τ'']`. -/
theorem le_intervalMinFun_iff {f : ℤ → ℕ} {τ' τ'' : ℤ} {h : τ' ≤ τ''} {a : ℕ} :
    a ≤ intervalMinFun f τ' τ'' h ↔ ∀ τ : ℤ, τ' ≤ τ → τ ≤ τ'' → a ≤ f τ := by
  rw [intervalMinFun, Finset.le_inf'_iff]
  simp only [Finset.mem_Icc, and_imp]

/-- There exists an integer time `τ ∈ [τ', τ'']` attaining `intervalMinFun f τ' τ'' h`. -/
theorem exists_mem_Icc_intervalMinFun_eq (f : ℤ → ℕ) {τ' τ'' : ℤ} (h : τ' ≤ τ'') :
    ∃ τ : ℤ, τ' ≤ τ ∧ τ ≤ τ'' ∧ f τ = intervalMinFun f τ' τ'' h := by
  obtain ⟨τ, hmem, heq⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_Icc.2 h) f
  rcases Finset.mem_Icc.1 hmem with ⟨hlo, hhi⟩
  exact ⟨τ, hlo, hhi, heq.symm⟩

/-- Monotonicity of `intervalMinFun` under interval inclusion: smaller intervals give larger
(tighter) lower bounds (`main.tex:374, 996`). -/
theorem intervalMinFun_anti (f : ℤ → ℕ) {τ' τ'' σ' σ'' : ℤ}
    (hτ : τ' ≤ τ'') (hσ : σ' ≤ σ'') (hlo : τ' ≤ σ') (hhi : σ'' ≤ τ'') :
    intervalMinFun f τ' τ'' hτ ≤ intervalMinFun f σ' σ'' hσ :=
  le_intervalMinFun_iff.2 fun _ h1 h2 ↦
    intervalMinFun_le f hτ (le_trans hlo h1) (le_trans h2 hhi)

/-- Pointwise monotonicity of `intervalMinFun` in the underlying function `f`. -/
theorem intervalMinFun_mono_fun {f g : ℤ → ℕ} {τ' τ'' : ℤ} (h : τ' ≤ τ'')
    (hle : ∀ τ : ℤ, τ' ≤ τ → τ ≤ τ'' → f τ ≤ g τ) :
    intervalMinFun f τ' τ'' h ≤ intervalMinFun g τ' τ'' h :=
  le_intervalMinFun_iff.2 fun τ h1 h2 ↦
    le_trans (intervalMinFun_le f h h1 h2) (hle τ h1 h2)

/-- Interval-minimum static edge weight function
$l[\tau', \tau''](e) := \min_{\tau' \le \tau \le \tau''} w(e, \tau)$ (`main.tex:372, 397`). -/
def intervalMinWeight {V : Type u} {G : Digraph V} (w : TDWeight G)
    (τ' τ'' : ℤ) (h : τ' ≤ τ'') : StaticWeight G :=
  fun _ _ e ↦ intervalMinFun (w e) τ' τ'' h

/-- `intervalMinWeight w τ' τ'' h` lower-bounds `w` on `[τ', τ'']`. -/
theorem intervalMinWeight_le {V : Type u} {G : Digraph V} (w : TDWeight G)
    {τ' τ'' : ℤ} (h : τ' ≤ τ'') {u v : V} (e : G.Adj u v) {τ : ℤ}
    (hlo : τ' ≤ τ) (hhi : τ ≤ τ'') :
    intervalMinWeight w τ' τ'' h e ≤ w e τ :=
  intervalMinFun_le (w e) h hlo hhi

/-- `a ≤ intervalMinWeight w τ' τ'' h e` iff `a ≤ w e τ` for all `τ ∈ [τ', τ'']`. -/
theorem le_intervalMinWeight_iff {V : Type u} {G : Digraph V} {w : TDWeight G}
    {τ' τ'' : ℤ} {h : τ' ≤ τ''} {u v : V} {e : G.Adj u v} {a : ℕ} :
    a ≤ intervalMinWeight w τ' τ'' h e ↔ ∀ τ : ℤ, τ' ≤ τ → τ ≤ τ'' → a ≤ w e τ :=
  le_intervalMinFun_iff

/-- Monotonicity of `intervalMinWeight` under interval inclusion. -/
theorem intervalMinWeight_anti {V : Type u} {G : Digraph V} (w : TDWeight G)
    {τ' τ'' σ' σ'' : ℤ} (hτ : τ' ≤ τ'') (hσ : σ' ≤ σ'')
    (hlo : τ' ≤ σ') (hhi : σ'' ≤ τ'') {u v : V} (e : G.Adj u v) :
    intervalMinWeight w τ' τ'' hτ e ≤ intervalMinWeight w σ' σ'' hσ e :=
  intervalMinFun_anti (w e) hτ hσ hlo hhi

/-- Predicted interval-minimum weights lower-bound the combined traffic model on `[τ', τ'']`
(`main.tex:372`). -/
theorem intervalMinWeight_pred_le_combined {V : Type u} {G : Digraph V}
    (pred : TDWeight G) (live : StaticWeight G) (tEnd : ∀ ⦃u v : V⦄, G.Adj u v → ℤ)
    {τ' τ'' : ℤ} (h : τ' ≤ τ'') {u v : V} (e : G.Adj u v) {τ : ℤ}
    (hlo : τ' ≤ τ) (hhi : τ ≤ τ'') :
    intervalMinWeight pred τ' τ'' h e ≤ combinedWeight pred live tEnd e τ :=
  le_trans (intervalMinWeight_le pred h e hlo hhi)
    (pred_le_combinedWeight pred live tEnd e τ)

/-! ### Query Upper Bound $\tau^{\max}$ and MMP Potential (`main.tex:371-410`) -/

/-- Pessimistic arrival-time upper bound $\tau^{\max} = \tau^{\mathrm{dep}} +
\mathcal{D}_{c^+_{\max}}(s, t)$ computed by a static CCH query on $c^+_{\max}$
(`main.tex:378, 401`). -/
noncomputable def mmpUpperBound {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (cMaxPlus : StaticWeight H.aug) (s t : V) (tdep : ℤ) : WithTop ℤ :=
  addENat tdep (upDownDist H cMaxPlus s t)

/-- Under a valid static CH customization of an upper-bound weight `cMax ≥ w`, `mmpUpperBound`
equals `addENat tdep (staticDist G cMax s t)`. -/
theorem mmpUpperBound_eq_add_staticDist {V : Type u} {G : Digraph V} {H : CCHTopology G}
    {cMax : StaticWeight G} {cMaxPlus : StaticWeight H.aug}
    (hch : IsValidStaticCH H cMax cMaxPlus) (s t : V) (tdep : ℤ) :
    mmpUpperBound H cMaxPlus s t tdep = addENat tdep (staticDist G cMax s t) := by
  rw [mmpUpperBound, upDownDist_eq_staticDist hch]

/-- **Upper-Bound Soundness (`main.tex:378, 399, 401`)**: `mmpUpperBound` upper-bounds the true
optimal arrival time `tdArrival G w s t tdep`. -/
theorem tdArrival_le_mmpUpperBound {V : Type u} {G : Digraph V} {H : CCHTopology G}
    {w : TDWeight G} (hw : IsFIFO G w) {cMax : StaticWeight G} {cMaxPlus : StaticWeight H.aug}
    (hle : ∀ ⦃u v : V⦄ (e : G.Adj u v) (τ : ℤ), w e τ ≤ cMax e)
    (hch : IsValidStaticCH H cMax cMaxPlus) (s t : V) (tdep : ℤ) :
    tdArrival G w s t tdep ≤ mmpUpperBound H cMaxPlus s t tdep := by
  rw [mmpUpperBound_eq_add_staticDist hch, tdArrival_eq]
  apply (addENat_le_iff tdep).2
  rw [← tdDist_staticToTD (τ := tdep)]
  exact tdDist_mono_weight hw (fun _ _ e σ ↦ by rw [staticToTD_apply]; exact hle e σ) s t tdep

/-- **Multi-Metric Potential (MMP)** (`main.tex:403`): constant time-dependent potential computed
by Lazy RPHAST on `H` with customized interval lower-bound weight `lPlus`. -/
noncomputable def mmpPotential {V : Type u} [Fintype V] {G : Digraph V} (H : CCHTopology G)
    (lPlus : StaticWeight H.aug) (t : V) : TDPotential V :=
  staticPotential fun v ↦
    (lazyRPHAST H lPlus
      (fun u ↦ staticDist H.revDownGraph (reverseStaticWeight (H.downWeight lPlus)) t u) v).toNat

/-- `mmpPotential` evaluates to `(upDownDist H lPlus v t).toNat` for any shortcut weights
`lPlus`. -/
theorem mmpPotential_eq_upDownDist {V : Type u} [Fintype V] {G : Digraph V} (H : CCHTopology G)
    (lPlus : StaticWeight H.aug) (t v : V) (τ : ℤ) :
    mmpPotential H lPlus t v τ = (upDownDist H lPlus v t).toNat := by
  simp only [mmpPotential, staticPotential_apply]
  have hrev : (fun u ↦ staticDist H.revDownGraph (reverseStaticWeight (H.downWeight lPlus)) t u) =
      (fun u ↦ staticDist H.downGraph (H.downWeight lPlus) u t) :=
    funext fun u ↦ staticDist_reverse H.downGraph _ u t
  rw [hrev, lazyRPHAST_eq_upDownDist]

/-- Under a valid static CH customization `lPlus` of `l`, `mmpPotential` evaluates to the exact
static shortest distance `(staticDist G l v t).toNat` (`main.tex:408`). -/
theorem mmpPotential_eq_staticDist {V : Type u} [Fintype V] {G : Digraph V} {H : CCHTopology G}
    {l : StaticWeight G} {lPlus : StaticWeight H.aug}
    (hch : IsValidStaticCH H l lPlus) (t v : V) (τ : ℤ) :
    mmpPotential H lPlus t v τ = (staticDist G l v t).toNat := by
  rw [mmpPotential_eq_upDownDist, upDownDist_eq_staticDist hch]

/-- `mmpPotential` vanishes at the target vertex `t`. -/
theorem mmpPotential_target_zero {V : Type u} [Fintype V] {G : Digraph V} {H : CCHTopology G}
    {l : StaticWeight G} {lPlus : StaticWeight H.aug}
    (hch : IsValidStaticCH H l lPlus) (t : V) (τ : ℤ) :
    mmpPotential H lPlus t t τ = 0 := by
  rw [mmpPotential_eq_staticDist hch, staticDist_self]
  rfl

/-- `mmpPotential` is constant in `τ` and therefore trivially Strong FIFO (`main.tex:409`). -/
theorem mmpPotential_strongFIFO {V : Type u} [Fintype V] {G : Digraph V} (H : CCHTopology G)
    (lPlus : StaticWeight H.aug) (t : V) :
    IsStrongFIFO (mmpPotential H lPlus t) :=
  isStrongFIFO_staticPotential fun v ↦
    (lazyRPHAST H lPlus
      (fun u ↦ staticDist H.revDownGraph (reverseStaticWeight (H.downWeight lPlus)) t u) v).toNat

/-- **MMP Query-Window Feasibility (`main.tex:410`)**: if `l ≤ w` on `[τ', τ'']`, `lPlus` is a
valid static CH customization of `l`, and every vertex can reach `t` in `G`, then `mmpPotential`
is feasible on `[τ', τ'']`. -/
theorem mmpPotential_feasibleOnInterval {V : Type u} [Fintype V] {G : Digraph V}
    {H : CCHTopology G} {w : TDWeight G} {l : StaticWeight G} {lPlus : StaticWeight H.aug}
    {t : V} {τ' τ'' : ℤ}
    (hch : IsValidStaticCH H l lPlus)
    (hle : ∀ ⦃u v : V⦄ (e : G.Adj u v) (τ : ℤ), τ' ≤ τ → τ ≤ τ'' → l e ≤ w e τ)
    (hfin : ∀ v : V, staticDist G l v t ≠ ⊤) :
    IsFeasibleOnInterval G w (mmpPotential H lPlus t) τ' τ'' := by
  have heq : mmpPotential H lPlus t =
      staticPotential (fun v ↦ (staticDist G l v t).toNat) := by
    funext v τ
    rw [mmpPotential_eq_staticDist hch, staticPotential_apply]
  rw [heq]
  exact isFeasibleOnInterval_of_on
    (staticDist_isFeasibleOn_of_le (fun _ _ e τ h ↦ hle e τ h.1 h.2) hfin)

/-- **MMP Lower-Bound Property on the Query Window (`main.tex:373`)**: for every walk staying in
`[τ', τ'']`, `mmpPotential` lower-bounds its travel time (no global reachability needed). -/
theorem mmpPotential_le_travelTime {V : Type u} [Fintype V] {G : Digraph V} {H : CCHTopology G}
    {w : TDWeight G} {l : StaticWeight G} {lPlus : StaticWeight H.aug}
    {t v : V} {τ' τ'' τ : ℤ}
    (hch : IsValidStaticCH H l lPlus)
    (hle : ∀ ⦃u v : V⦄ (e : G.Adj u v) (σ : ℤ), τ' ≤ σ → σ ≤ τ'' → l e ≤ w e σ)
    (p : ArrowWalk G.AdjHom v t) (hlo : τ' ≤ τ) (hhi : arrivalTime w p τ ≤ τ'') :
    mmpPotential H lPlus t v τ ≤ travelTime w p τ := by
  rw [mmpPotential_eq_staticDist hch]
  have hwalk : ∀ {a b : V} (q : ArrowWalk G.AdjHom a b) (σ : ℤ),
      τ' ≤ σ → arrivalTime w q σ ≤ τ'' → staticWalkWeight l q ≤ travelTime w q σ := by
    intro a b q σ h1 h2
    induction q with
    | nil => simp
    | @cons x y q' e ih =>
      have hσx' : arrivalTime w q' σ ≤ τ'' := by
        rw [arrivalTime_cons, arrivalEdge_eq] at h2; omega
      have hq' := ih hσx'
      have hσx : τ' ≤ arrivalTime w q' σ := le_trans h1 (le_arrivalTime w q' σ)
      have hedge := hle e.down (arrivalTime w q' σ) hσx hσx'
      rw [staticWalkWeight_cons, travelTime_cons, ← arrivalTime_eq_add_travelTime]
      omega
  have hdist : staticDist G l v t ≤ (travelTime w p τ : ℕ∞) :=
    le_trans (staticDist_le_walkWeight l p) (ENat.natCast_le_natCast.2 (hwalk p τ hlo hhi))
  have hfin : staticDist G l v t ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hdist
  rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hfin]
  exact hdist

private theorem mmpPotential_target_exact_aux {V : Type u} [Fintype V] {G : Digraph V}
    {H : CCHTopology G} {w : TDWeight G} (hw : IsFIFO G w)
    {l : StaticWeight G} {lPlus : StaticWeight H.aug}
    {s t : V} {tdep τ' τ'' : ℤ}
    (hch : IsValidStaticCH H l lPlus)
    (hle : ∀ ⦃u v : V⦄ (e : G.Adj u v) (σ : ℤ), τ' ≤ σ → σ ≤ τ'' → l e ≤ w e σ)
    (hlo : τ' ≤ tdep) (hhi : tdArrival G w s t tdep ≤ (τ'' : WithTop ℤ))
    {popped : List V} {st st' : AStarState V}
    (htr : AStarTraceFrom G w (mmpPotential H lPlus t) s tdep popped st)
    (hstep : AStarStep G w (mmpPotential H lPlus t) st t st') :
    st.dist t = tdArrival G w s t tdep := by
  cases hd : tdDist G w s t tdep with
  | top =>
    rw [tdArrival_eq, hd, addENat_top] at hhi
    exact absurd (top_unique hhi) WithTop.coe_ne_top
  | coe d =>
    obtain ⟨p, _, hpOpt, _⟩ := exists_simple_prefixOptimal_walk hw hd
    have hp_le : arrivalTime w p tdep ≤ τ'' := by
      rw [hpOpt.arrivalTime_eq, WithTop.coe_le_coe] at hhi
      exact hhi
    have hlb : IsLowerBoundAlongWalk G w (mmpPotential H lPlus t) t tdep p := by
      suffices ∀ {x : V} (p₁ : ArrowWalk G.AdjHom s x) (p₂ : ArrowWalk G.AdjHom x t),
          ArrowWalk.comp p₁ p₂ = p →
          IsLowerBoundAlongWalk G w (mmpPotential H lPlus t) t tdep p₁ from
        this p (ArrowWalk.nil (Q := G.AdjHom) t) rfl
      intro x p₁
      induction p₁ with
      | nil =>
        intro p₂ heq
        have hp₂ : p₂ = p := by
          have hnil : ArrowWalk.comp (ArrowWalk.nil (Q := G.AdjHom) s) p₂ = p₂ :=
            @Quiver.Path.nil_comp V ⟨G.AdjHom⟩ _ _ p₂
          exact hnil.symm.trans heq
        rw [isLowerBoundAlongWalk_nil_iff, isLowerBoundAt_iff]
        have htw := mmpPotential_le_travelTime hch hle p₂ hlo (hp₂ ▸ hp_le)
        have hopt_s : (travelTime w p₂ tdep : ℕ∞) = tdDist G w s t tdep := by
          have h1 := hpOpt.arrivalTime_eq
          rw [← hp₂, tdArrival_eq, hd, addENat_coe, WithTop.coe_inj,
            arrivalTime_eq_add_travelTime] at h1
          rw [hd]
          exact ENat.natCast_inj.2 (by omega)
        rw [← hopt_s]
        exact ENat.natCast_le_natCast.2 htw
      | @cons u v p₁' e ih =>
        intro p₂ heq
        rw [isLowerBoundAlongWalk_cons_iff]
        have heq_shift : ArrowWalk.comp p₁'
            (ArrowWalk.comp (ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) u) e) p₂) = p := by
          have hassoc := @Quiver.Path.comp_assoc V ⟨G.AdjHom⟩ _ _ _ _ p₁'
            (ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) u) e) p₂
          have h1 : ArrowWalk.comp p₁' (ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) u) e) =
              ArrowWalk.cons p₁' e := rfl
          exact (hassoc.symm.trans (congrArg (fun q ↦ ArrowWalk.comp q p₂) h1)).trans heq
        refine ⟨ih (ArrowWalk.comp (ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) u) e) p₂)
          heq_shift, ?_⟩
        rw [isLowerBoundAt_iff]
        let τv := arrivalTime w (ArrowWalk.cons p₁' e) tdep
        have htw := mmpPotential_le_travelTime hch hle p₂
          (le_trans hlo (le_arrivalTime w (ArrowWalk.cons p₁' e) tdep))
          (by rw [← arrivalTime_comp, heq]; exact hp_le)
        have hpOpt' : IsPrefixOptimal w tdep (ArrowWalk.comp (ArrowWalk.cons p₁' e) p₂) :=
          heq ▸ hpOpt
        have hopt_v : (travelTime w p₂ τv : ℕ∞) = tdDist G w v t τv :=
          hpOpt'.suffix_travelTime_eq.symm
        rw [← hopt_v]
        exact ENat.natCast_le_natCast.2 htw
    exact astar_target_exact_of_lowerBound hw htr hstep p hpOpt hlb

/-- **MMP Target-Settlement Exactness without Reachability (§3.1, `main.tex:371-410`)**:
when `t` is popped, its distance label equals `tdArrival G w s t tdep` without assuming `hfin`
for vertices outside the optimal `s`-`t` walk. -/
theorem mmpPotential_astar_target_exact {V : Type u} [Fintype V] {G : Digraph V}
    {H : CCHTopology G} {w : TDWeight G} (hw : IsFIFO G w)
    {l : StaticWeight G} {lPlus : StaticWeight H.aug}
    {s t : V} {tdep τ' τ'' : ℤ}
    (hch : IsValidStaticCH H l lPlus)
    (hle : ∀ ⦃u v : V⦄ (e : G.Adj u v) (σ : ℤ), τ' ≤ σ → σ ≤ τ'' → l e ≤ w e σ)
    (hlo : τ' ≤ tdep) (hhi : tdArrival G w s t tdep ≤ (τ'' : WithTop ℤ))
    {popped : List V} {st st' : AStarState V}
    (htr : AStarTraceFrom G w (mmpPotential H lPlus t) s tdep popped st)
    (hstep : AStarStep G w (mmpPotential H lPlus t) st t st') :
    st.dist t = tdArrival G w s t tdep :=
  mmpPotential_target_exact_aux hw hch hle hlo hhi htr hstep

/-- **End-to-End MMP A* Correctness and Zero-Reopening Theorem (§3.1, `main.tex:371-410`)**:
For any query `(s, t, tdep)` covered by `[τ', τ'']` (`τ' ≤ tdep` and `tdArrival G w s t tdep ≤ τ''`)
and any valid CH customization `lPlus` of a lower-bound weight `l ≤ w` on `[τ', τ'']`,
time-dependent A* guided by `mmpPotential H lPlus t`:
1. settles every popped vertex before `t` with its exact optimal arrival time and never reopens
   any vertex (`popped.Nodup`);
2. when `t` is popped next, settles `t` with exact optimal arrival time `tdArrival G w s t tdep`,
   with `(popped ++ [t]).Nodup` and total settled count `≤ Fintype.card V`. -/
theorem mmpPotential_astar_exact_and_no_reopen {V : Type u} [Fintype V] {G : Digraph V}
    {H : CCHTopology G} {w : TDWeight G} (hw : IsFIFO G w)
    {l : StaticWeight G} {lPlus : StaticWeight H.aug}
    {s t : V} {tdep τ' τ'' : ℤ}
    (hch : IsValidStaticCH H l lPlus)
    (hle : ∀ ⦃u v : V⦄ (e : G.Adj u v) (σ : ℤ), τ' ≤ σ → σ ≤ τ'' → l e ≤ w e σ)
    (hfin : ∀ x : V, staticDist G l x t ≠ ⊤)
    (hlo : τ' ≤ tdep) (hhi : tdArrival G w s t tdep ≤ (τ'' : WithTop ℤ))
    {popped : List V} {st : AStarState V}
    (htr : AStarTraceFrom G w (mmpPotential H lPlus t) s tdep popped st)
    (hno_t : t ∉ popped) :
    popped.Nodup ∧
      (∀ v ∈ popped, st.dist v = tdArrival G w s v tdep ∧ v ∉ st.queue) ∧
      (∀ st' : AStarState V, AStarStep G w (mmpPotential H lPlus t) st t st' →
        st.dist t = tdArrival G w s t tdep ∧
        (popped ++ [t]).Nodup ∧
        (popped ++ [t]).length ≤ Fintype.card V) := by
  have hsf : ∀ v : V, IsStrongFIFOFrom (mmpPotential H lPlus t) v τ' := fun v ↦
    (mmpPotential_strongFIFO H lPlus t).toFrom v τ'
  have hf : IsFeasibleOnInterval G w (mmpPotential H lPlus t) τ' τ'' :=
    mmpPotential_feasibleOnInterval hch hle hfin
  have ht0 : ∀ σ : ℤ, τ' ≤ σ → σ ≤ τ'' → mmpPotential H lPlus t t σ = 0 := fun σ _ _ ↦
    mmpPotential_target_zero hch t σ
  obtain ⟨hnodup, hsettled⟩ :=
    astar_interval_feasible_optimal_and_nodup hw hlo hhi hsf hf ht0 htr hno_t
  refine ⟨hnodup, hsettled, ?_⟩
  intro st' hstep
  have ht_exact := mmpPotential_target_exact_aux hw hch hle hlo hhi htr hstep
  have hnodup' : (popped ++ [t]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnodup, List.nodup_singleton t, ?_⟩
    intro x hx y hy hxy
    rw [List.mem_singleton] at hy
    subst hy; subst hxy
    exact hno_t hx
  exact ⟨ht_exact, hnodup', hnodup'.length_le_card⟩

/-- **Combined-Traffic MMP End-to-End Corollary (§2.1 + §3.1, `main.tex:371-410`)**:
instantiates `mmpPotential_astar_exact_and_no_reopen` for the combined predicted + live traffic
model using predicted interval-minimum weights `intervalMinWeight pred τ' τ'' h` and the
pessimistic CCH upper bound `mmpUpperBound H cMaxPlus s t tdep ≤ τ''`. -/
theorem mmpPotential_combined_astar_exact {V : Type u} [Fintype V] {G : Digraph V}
    {H : CCHTopology G} {pred : TDWeight G} {live cMax : StaticWeight G}
    {tEnd : ∀ ⦃u v : V⦄, G.Adj u v → ℤ}
    {cMaxPlus lPlus : StaticWeight H.aug} {s t : V} {tdep τ' τ'' : ℤ}
    (hpred : IsFIFO G pred)
    (hcMax : ∀ ⦃u v : V⦄ (e : G.Adj u v) (σ : ℤ),
      combinedWeight pred live tEnd e σ ≤ cMax e)
    (hchMax : IsValidStaticCH H cMax cMaxPlus)
    (hτ : τ' ≤ τ'')
    (hchL : IsValidStaticCH H (intervalMinWeight pred τ' τ'' hτ) lPlus)
    (hfin : ∀ x : V, staticDist G (intervalMinWeight pred τ' τ'' hτ) x t ≠ ⊤)
    (hlo : τ' ≤ tdep)
    (hhi : mmpUpperBound H cMaxPlus s t tdep ≤ (τ'' : WithTop ℤ))
    {popped : List V} {st : AStarState V}
    (htr : AStarTraceFrom G (combinedWeight pred live tEnd)
      (mmpPotential H lPlus t) s tdep popped st)
    (hno_t : t ∉ popped) :
    popped.Nodup ∧
      (∀ v ∈ popped,
        st.dist v = tdArrival G (combinedWeight pred live tEnd) s v tdep ∧
        v ∉ st.queue) ∧
      (∀ st' : AStarState V,
        AStarStep G (combinedWeight pred live tEnd) (mmpPotential H lPlus t) st t st' →
        st.dist t = tdArrival G (combinedWeight pred live tEnd) s t tdep ∧
        (popped ++ [t]).Nodup ∧
        (popped ++ [t]).length ≤ Fintype.card V) := by
  have hcombFIFO := isFIFO_combinedWeight hpred live tEnd
  have hhi' : tdArrival G (combinedWeight pred live tEnd) s t tdep ≤ (τ'' : WithTop ℤ) :=
    le_trans (tdArrival_le_mmpUpperBound hcombFIFO hcMax hchMax s t tdep) hhi
  exact mmpPotential_astar_exact_and_no_reopen hcombFIFO hchL
    (fun _ _ e σ h1 h2 ↦ intervalMinWeight_pred_le_combined pred live tEnd hτ e h1 h2)
    hfin hlo hhi' htr hno_t

/-- **Combined-Traffic MMP Target-Settlement Exactness without Reachability**:
target-settlement exactness for combined predicted + live traffic without assuming `hfin`. -/
theorem mmpPotential_combined_astar_target_exact {V : Type u} [Fintype V] {G : Digraph V}
    {H : CCHTopology G} {pred : TDWeight G} {live cMax : StaticWeight G}
    {tEnd : ∀ ⦃u v : V⦄, G.Adj u v → ℤ}
    {cMaxPlus lPlus : StaticWeight H.aug} {s t : V} {tdep τ' τ'' : ℤ}
    (hpred : IsFIFO G pred)
    (hcMax : ∀ ⦃u v : V⦄ (e : G.Adj u v) (σ : ℤ),
      combinedWeight pred live tEnd e σ ≤ cMax e)
    (hchMax : IsValidStaticCH H cMax cMaxPlus)
    (hτ : τ' ≤ τ'')
    (hchL : IsValidStaticCH H (intervalMinWeight pred τ' τ'' hτ) lPlus)
    (hlo : τ' ≤ tdep)
    (hhi : mmpUpperBound H cMaxPlus s t tdep ≤ (τ'' : WithTop ℤ))
    {popped : List V} {st st' : AStarState V}
    (htr : AStarTraceFrom G (combinedWeight pred live tEnd)
      (mmpPotential H lPlus t) s tdep popped st)
    (hstep : AStarStep G (combinedWeight pred live tEnd)
      (mmpPotential H lPlus t) st t st') :
    st.dist t = tdArrival G (combinedWeight pred live tEnd) s t tdep := by
  have hcombFIFO := isFIFO_combinedWeight hpred live tEnd
  have hhi' : tdArrival G (combinedWeight pred live tEnd) s t tdep ≤ (τ'' : WithTop ℤ) :=
    le_trans (tdArrival_le_mmpUpperBound hcombFIFO hcMax hchMax s t tdep) hhi
  exact mmpPotential_astar_target_exact hcombFIFO hchL
    (fun _ _ e σ h1 h2 ↦ intervalMinWeight_pred_le_combined pred live tEnd hτ e h1 h2)
    hlo hhi' htr hstep

/-! ### Shared-Topology Perfect Customization for MMP (Appendix C.1, `main.tex:980-985`) -/

/-- MMP potential evaluated on the shared reduced augmented graph $G^*$ obtained by removing
edges `uv ∈ E⁺` with $\mathcal{D}_{c_{\max}}(u, v) < l_{\mathrm{full}}^+(uv)$
(`main.tex:980-985`). -/
noncomputable def mmpReducedPotential {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (cMax : StaticWeight G) (lFullPlus lPlus : StaticWeight H.aug) (t : V) : TDPotential V :=
  staticPotential fun v ↦
    (reducedUpDownDist H
      (fun u w h ↦ ¬ (staticDist G cMax u w < (lFullPlus h : ℕ∞))) lPlus v t).toNat

/-- **Shared-Topology MMP Perfect Customization Theorem (Appendix C.1, `main.tex:980-985`)**:
`mmpReducedPotential` on the single reduced topology $G^*$ is identically equal to `mmpPotential`
on $G^+$ for every interval lower bound `l ≤ cMax` with `lFullPlus ≤ lPlus`. -/
theorem mmpReducedPotential_eq_mmpPotential {V : Type u} [Fintype V] {G : Digraph V}
    {H : CCHTopology G} {cMax l : StaticWeight G} {lFullPlus lPlus : StaticWeight H.aug}
    (hl_le : ∀ ⦃u v : V⦄ (e : G.Adj u v), l e ≤ cMax e)
    (hlFull_le : ∀ ⦃u v : V⦄ (h : H.aug.Adj u v), lFullPlus h ≤ lPlus h)
    (hch : IsValidStaticCH H l lPlus) (t : V) :
    mmpReducedPotential H cMax lFullPlus lPlus t = mmpPotential H lPlus t := by
  funext v τ
  rw [mmpPotential_eq_staticDist hch]
  simp only [mmpReducedPotential, staticPotential_apply]
  rw [mmp_perfect_customization_exact hl_le hlFull_le hch]

/-! ### Sharpness Counterexample: Out-of-Window MMP (`main.tex:371-374`) -/

private theorem isFIFO_of_arrival_mono {V : Type u} {G : Digraph V} {w : TDWeight G}
    (h : ∀ ⦃u v : V⦄ (e : G.Adj u v) {τ₁ τ₂ : ℤ},
      τ₁ ≤ τ₂ → τ₁ + (w e τ₁ : ℤ) ≤ τ₂ + (w e τ₂ : ℤ)) :
    IsFIFO G w :=
  isFIFO_iff.2 fun _ _ e ↦ isFIFOFun_iff_monotone.2 fun _ _ hle ↦ h e hle

/-- **Sharpness of the MMP Query Window**: for evaluation times $\tau > \tau''$ outside the
selected interval $[\tau', \tau'']$, the interval-minimum potential $l[\tau', \tau'']$ can violate
both feasibility and the lower-bound property. -/
theorem counterexample_mmp_out_of_window :
    ∃ (G : Digraph (Fin 2)) (w : TDWeight G) (τ' τ'' : ℤ) (hτ : τ' ≤ τ''),
      IsFIFO G w ∧
      let l := intervalMinWeight w τ' τ'' hτ
      let π := staticPotential fun v ↦ (staticDist G l v 1).toNat
      (∃ τ : ℤ, τ'' < τ ∧ ¬ IsLowerBoundAt G w π 1 0 τ) ∧
      (∃ (e : G.Adj 0 1) (τ : ℤ), τ'' < τ ∧ ¬ IsFeasibleAt w π e τ) := by
  let G : Digraph (Fin 2) := { Adj := fun u v ↦ u = 0 ∧ v = 1 }
  let w : TDWeight G := fun _ _ _ τ ↦ (10 - τ).toNat
  have hw : IsFIFO G w := isFIFO_of_arrival_mono fun _ _ _ _ _ hle ↦ by dsimp only [w]; omega
  have hτ : (0 : ℤ) ≤ 5 := by omega
  let l := intervalMinWeight w 0 5 hτ
  let π := staticPotential fun v ↦ (staticDist G l v 1).toNat
  have hl01 : l (⟨rfl, rfl⟩ : G.Adj 0 1) = 5 := by
    apply le_antisymm
    · exact intervalMinWeight_le w hτ ⟨rfl, rfl⟩ (by omega) (by omega)
    · exact le_intervalMinFun_iff.2 fun τ h1 h2 ↦ by dsimp only [w]; omega
  have hdist01 : staticDist G l 0 1 = 5 := by
    apply le_antisymm
    · let p : ArrowWalk G.AdjHom 0 1 :=
        ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) 0) ⟨⟨rfl, rfl⟩⟩
      have hle := staticDist_le_walkWeight l p
      simpa [p, hl01] using hle
    · rw [le_staticDist_iff]
      intro p
      cases p with
      | @cons u _ p' e =>
        rcases e.down with ⟨rfl, _⟩
        change ((5 : ℕ) : ℕ∞) ≤ (staticWalkWeight l (ArrowWalk.cons p' e) : ℕ∞)
        rw [staticWalkWeight_cons, hl01]
        exact ENat.natCast_le_natCast.2 (by omega)
  have htd01 : tdDist G w 0 1 10 ≤ 0 := by
    let p : ArrowWalk G.AdjHom 0 1 :=
      ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) 0) ⟨⟨rfl, rfl⟩⟩
    have hle := tdDist_le_travelTime w p 10
    simpa [p, w] using hle
  refine ⟨G, w, 0, 5, hτ, hw, ?_, ?_⟩
  · refine ⟨10, by omega, ?_⟩
    rw [isLowerBoundAt_iff]
    intro hlb
    simp only [staticPotential_apply] at hlb
    change ((staticDist G l 0 1).toNat : ℕ∞) ≤ tdDist G w 0 1 10 at hlb
    rw [hdist01] at hlb
    have h50 : ((5 : ℕ) : ℕ∞) ≤ ((0 : ℕ) : ℕ∞) := le_trans hlb htd01
    have := ENat.natCast_le_natCast.1 h50
    omega
  · refine ⟨⟨rfl, rfl⟩, 10, by omega, ?_⟩
    rw [isFeasibleAt_iff, arrivalEdge_eq]
    simp only [staticPotential_apply]
    change ¬ (((staticDist G l 0 1).toNat : ℤ) ≤
      (w ⟨rfl, rfl⟩ 10 : ℤ) + ((staticDist G l 1 1).toNat : ℤ))
    rw [hdist01, staticDist_self]
    simp [w]

/-! ### Appendix C.2: MMP Metric Switching (`main.tex:993-1008`) -/

/-- A nested chain of `k + 1` closed time intervals `I 0 ⊇ I 1 ⊇ ⋯ ⊇ I k`, all containing a
common upper bound `τMax` (`main.tex:996`, repaired to nested sub-intervals). -/
structure NestedIntervalChain (k : ℕ) (τMax : ℤ) where
  /-- Left endpoints of the intervals. -/
  lo : Fin (k + 1) → ℤ
  /-- Right endpoints of the intervals. -/
  hi : Fin (k + 1) → ℤ
  /-- Left endpoints are non-decreasing (`I 0 ⊇ I 1 ⊇ ⋯`). -/
  lo_mono : Monotone lo
  /-- Right endpoints are non-increasing (`I 0 ⊇ I 1 ⊇ ⋯`). -/
  hi_anti : Antitone hi
  /-- Every interval contains `τMax` (`τ_j'' ≥ τMax`, `main.tex:996`). -/
  τMax_le_hi : ∀ j : Fin (k + 1), τMax ≤ hi j
  /-- Every interval is nonempty. -/
  lo_le_hi : ∀ j : Fin (k + 1), lo j ≤ hi j

/-- Select the largest index `j` (shortest interval) in a nested chain whose left endpoint satisfies
`lo j ≤ τ` (defaulting to `0`). For `τ ∈ [lo 0, τMax]`, this is the shortest interval containing
`τ` (`main.tex:997`). -/
def selectNestedIdx {k : ℕ} {τMax : ℤ} (C : NestedIntervalChain k τMax) (τ : ℤ) : Fin (k + 1) :=
  Finset.univ.sup fun j : Fin (k + 1) ↦ if C.lo j ≤ τ then j else 0

/-- `selectNestedIdx` is monotone in `τ` (`main.tex:1005-1006`). -/
theorem selectNestedIdx_mono {k : ℕ} {τMax : ℤ} (C : NestedIntervalChain k τMax)
    {τ₁ τ₂ : ℤ} (hle : τ₁ ≤ τ₂) :
    selectNestedIdx C τ₁ ≤ selectNestedIdx C τ₂ := by
  unfold selectNestedIdx
  refine Finset.sup_mono_fun fun j _ ↦ ?_
  by_cases h1 : C.lo j ≤ τ₁ <;> by_cases h2 : C.lo j ≤ τ₂
  · simp [h1, h2]
  · exact absurd (le_trans h1 hle) h2
  · simp [h1, h2]
  · simp [h1, h2]

/-- Every index `j` with `C.lo j ≤ τ` is `≤ selectNestedIdx C τ`. -/
theorem le_selectNestedIdx {k : ℕ} {τMax : ℤ} (C : NestedIntervalChain k τMax)
    {τ : ℤ} {j : Fin (k + 1)} (h : C.lo j ≤ τ) :
    j ≤ selectNestedIdx C τ := by
  unfold selectNestedIdx
  have hmem := Finset.le_sup (f := fun i : Fin (k + 1) ↦ if C.lo i ≤ τ then i else 0)
    (Finset.mem_univ j)
  simpa [h] using hmem

/-- Whenever `C.lo 0 ≤ τ`, the selected interval has `C.lo (selectNestedIdx C τ) ≤ τ`. -/
theorem lo_selectNestedIdx_le {k : ℕ} {τMax : ℤ} (C : NestedIntervalChain k τMax)
    {τ : ℤ} (h0 : C.lo 0 ≤ τ) :
    C.lo (selectNestedIdx C τ) ≤ τ := by
  have hfin : (Finset.univ : Finset (Fin (k + 1))).Nonempty := Finset.univ_nonempty
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ hfin
    (fun i : Fin (k + 1) ↦ if C.lo i ≤ τ then i else 0)
  have hsel : selectNestedIdx C τ = if C.lo j ≤ τ then j else 0 := hj
  rw [hsel]
  split_ifs with h
  · exact h
  · exact h0

/-- Ideal (unmemoized) nested-interval metric-switching potential (`main.tex:997`): evaluates the
exact static shortest-path distance in the metric `l (selectNestedIdx C τ)`. -/
noncomputable def idealMetricSwitchPotential {V : Type u} {G : Digraph V} {k : ℕ} {τMax : ℤ}
    (C : NestedIntervalChain k τMax) (l : Fin (k + 1) → StaticWeight G) (t : V) :
    TDPotential V :=
  fun v τ ↦ (staticDist G (l (selectNestedIdx C τ)) v t).toNat

/-- Unfolding equation for `idealMetricSwitchPotential`. -/
theorem idealMetricSwitchPotential_apply {V : Type u} {G : Digraph V} {k : ℕ} {τMax : ℤ}
    {C : NestedIntervalChain k τMax} (l : Fin (k + 1) → StaticWeight G) (t v : V) (τ : ℤ) :
    idealMetricSwitchPotential C l t v τ = (staticDist G (l (selectNestedIdx C τ)) v t).toNat := by
  rw [idealMetricSwitchPotential]

/-- **Ideal Nested Metric Switching is Strong FIFO (`main.tex:1005-1006`)**: if the metrics are
monotone (`i ≤ j → l i ≤ l j`, e.g. interval minima on a nested chain), then
`idealMetricSwitchPotential` is monotonically non-decreasing in `τ` and hence Strong FIFO (no
target-reachability assumption needed). -/
theorem idealMetricSwitchPotential_strongFIFO {V : Type u} {G : Digraph V} {k : ℕ} {τMax : ℤ}
    (C : NestedIntervalChain k τMax) {l : Fin (k + 1) → StaticWeight G} {t : V}
    (hmono : ∀ {i j : Fin (k + 1)}, i ≤ j → ∀ ⦃u v : V⦄ (e : G.Adj u v), l i e ≤ l j e) :
    IsStrongFIFO (idealMetricSwitchPotential C l t) := by
  apply isStrongFIFO_of_monotone
  intro v τ₁ τ₂ hle
  have hidx := selectNestedIdx_mono C hle
  have hdist : staticDist G (l (selectNestedIdx C τ₁)) v t ≤
      staticDist G (l (selectNestedIdx C τ₂)) v t :=
    staticDist_mono_weight (hmono hidx) v t
  dsimp only [idealMetricSwitchPotential]
  by_cases htop : staticDist G (l (selectNestedIdx C τ₂)) v t = ⊤
  · have hempty : IsEmpty (ArrowWalk G.AdjHom v t) := by
      by_contra hne
      obtain ⟨p⟩ := not_isEmpty_iff.1 hne
      exact absurd (top_le_iff.1 (htop ▸ staticDist_le_walkWeight _ p)) (ENat.natCast_ne_top _)
    have htop1 : staticDist G (l (selectNestedIdx C τ₁)) v t = ⊤ :=
      eq_top_iff.2 (le_staticDist_iff.2 fun p ↦ hempty.elim p)
    simp [htop, htop1]
  · exact ENat.toNat_le_toNat hdist htop

/-- **Ideal Nested Metric Switching Preserves Feasibility on `[C.lo 0, τMax]`**:
without memoized reuse of coarser metrics, nested metric switching is feasible on `[C.lo 0, τMax]`
(provided edge arrivals stay `≤ τMax` or `hmono` holds globally, and `hmono` already gives
non-decreasing potential at the head vertex!). -/
theorem idealMetricSwitchPotential_feasibleOnInterval {V : Type u} {G : Digraph V}
    {w : TDWeight G} {k : ℕ} {τMax : ℤ} (C : NestedIntervalChain k τMax)
    {l : Fin (k + 1) → StaticWeight G} {t : V}
    (hmono : ∀ {i j : Fin (k + 1)}, i ≤ j → ∀ ⦃u v : V⦄ (e : G.Adj u v), l i e ≤ l j e)
    (hlw : ∀ (j : Fin (k + 1)) ⦃u v : V⦄ (e : G.Adj u v) (τ : ℤ),
      C.lo j ≤ τ → τ ≤ C.hi j → l j e ≤ w e τ)
    (hfin : ∀ (j : Fin (k + 1)) (v : V), staticDist G (l j) v t ≠ ⊤) :
    IsFeasibleOnInterval G w (idealMetricSwitchPotential C l t) (C.lo 0) τMax := by
  apply isFeasibleOnInterval_of_on
  rw [isFeasibleOn_iff]
  intro u v e τ ⟨hlo, hhi⟩
  rw [isFeasibleAt_iff]
  let i := selectNestedIdx C τ
  let j := selectNestedIdx C (τ + (w e τ : ℤ))
  have hij : i ≤ j := selectNestedIdx_mono C (by omega)
  have hlo_i : C.lo i ≤ τ := lo_selectNestedIdx_le C hlo
  have hhi_i : τ ≤ C.hi i := le_trans hhi (C.τMax_le_hi i)
  have hle_w : l i e ≤ w e τ := hlw i e τ hlo_i hhi_i
  have htri : staticDist G (l i) u t ≤ (l i e : ℕ∞) + staticDist G (l i) v t :=
    staticDist_le_edge_add (t := t) (l i) e
  have hdv : staticDist G (l i) v t ≤ staticDist G (l j) v t :=
    staticDist_mono_weight (hmono hij) v t
  have hcomb := le_trans htri (add_le_add_right hdv _)
  have hu_eq : staticDist G (l i) u t = ((staticDist G (l i) u t).toNat : ℕ∞) :=
    (ENat.natCast_toNat (hfin i u)).symm
  have hv_eq : staticDist G (l j) v t = ((staticDist G (l j) v t).toNat : ℕ∞) :=
    (ENat.natCast_toNat (hfin j v)).symm
  rw [hu_eq, hv_eq, ← Nat.cast_add, ENat.natCast_le_natCast] at hcomb
  dsimp only [idealMetricSwitchPotential]
  rw [arrivalEdge_eq]
  change ((staticDist G (l i) u t).toNat : ℤ) ≤
    (w e τ : ℤ) + ((staticDist G (l j) v t).toNat : ℤ)
  omega

/-- Validity invariant for the memoized metric-switching Lazy RPHAST table `(W[v], D[v])`
(`main.tex:999-1003`): every cached entry `(j, d)` satisfies `d ≤ upDownDist H (lPlus j) v t`. -/
def IsValidSwitchMemo {V : Type u} {G : Digraph V} {k : ℕ} (H : CCHTopology G)
    (lPlus : Fin (k + 1) → StaticWeight H.aug) (t : V)
    (memo : V → Option (Fin (k + 1) × ℕ∞)) : Prop :=
  ∀ (v : V) (j : Fin (k + 1)) (d : ℕ∞),
    memo v = some (j, d) → d ≤ upDownDist H (lPlus j) v t

/-- Characterization of `IsValidSwitchMemo` for downstream modules. -/
theorem isValidSwitchMemo_iff {V : Type u} {G : Digraph V} {k : ℕ} {H : CCHTopology G}
    {lPlus : Fin (k + 1) → StaticWeight H.aug} {t : V}
    {memo : V → Option (Fin (k + 1) × ℕ∞)} :
    IsValidSwitchMemo H lPlus t memo ↔
      ∀ (v : V) (j : Fin (k + 1)) (d : ℕ∞),
        memo v = some (j, d) → d ≤ upDownDist H (lPlus j) v t := by
  rfl

/-- Recursive evaluation of metric-switching Lazy RPHAST (`main.tex:999-1003`):
if `memo u = some (w_u, d_u)` with `w_u ≤ j` (so the cached interval is a superset of interval `j`),
reuse `d_u`; otherwise recurse along `H.upGraph` with index `j` unmodified. -/
noncomputable def memoSwitchEval {V : Type u} [Fintype V] {G : Digraph V} {k : ℕ}
    (H : CCHTopology G) (lPlus : Fin (k + 1) → StaticWeight H.aug)
    (t : V) (memo : V → Option (Fin (k + 1) × ℕ∞)) (j : Fin (k + 1)) (u : V) : ℕ∞ :=
  match memo u with
  | some (w_u, d_u) =>
    if w_u ≤ j then d_u
    else min (staticDist H.downGraph (H.downWeight (lPlus j)) u t)
      (⨅ v : {v : V // H.upGraph.Adj u v},
        (lPlus j v.2.1 : ℕ∞) + memoSwitchEval H lPlus t memo j v.1)
  | none =>
    min (staticDist H.downGraph (H.downWeight (lPlus j)) u t)
      (⨅ v : {v : V // H.upGraph.Adj u v},
        (lPlus j v.2.1 : ℕ∞) + memoSwitchEval H lPlus t memo j v.1)
termination_by H.maxRank - H.rank u
decreasing_by
  all_goals
    have h1 : H.rank u < H.rank v.1 := v.2.2
    have h2 : H.rank v.1 ≤ H.maxRank := H.rank_le_maxRank v.1
    omega

/-- Evaluation of `memoSwitchEval` when `memo u` hits a superset interval (`w_u ≤ j`). -/
theorem memoSwitchEval_of_some_le {V : Type u} [Fintype V] {G : Digraph V} {k : ℕ}
    {H : CCHTopology G} (lPlus : Fin (k + 1) → StaticWeight H.aug)
    (t : V) (memo : V → Option (Fin (k + 1) × ℕ∞)) {j w_u : Fin (k + 1)} {u : V} {d_u : ℕ∞}
    (hsome : memo u = some (w_u, d_u)) (hle : w_u ≤ j) :
    memoSwitchEval H lPlus t memo j u = d_u := by
  rw [memoSwitchEval, hsome]
  simp [hle]

/-- Evaluation of `memoSwitchEval` when `memo u` is cached for a strictly smaller interval
(`¬ w_u ≤ j`). -/
theorem memoSwitchEval_of_some_not_le {V : Type u} [Fintype V] {G : Digraph V} {k : ℕ}
    {H : CCHTopology G} (lPlus : Fin (k + 1) → StaticWeight H.aug)
    (t : V) (memo : V → Option (Fin (k + 1) × ℕ∞)) {j w_u : Fin (k + 1)} {u : V} {d_u : ℕ∞}
    (hsome : memo u = some (w_u, d_u)) (hnle : ¬ w_u ≤ j) :
    memoSwitchEval H lPlus t memo j u =
      min (staticDist H.downGraph (H.downWeight (lPlus j)) u t)
        (⨅ v : {v : V // H.upGraph.Adj u v},
          (lPlus j v.2.1 : ℕ∞) + memoSwitchEval H lPlus t memo j v.1) := by
  rw [memoSwitchEval, hsome]
  simp [hnle]

/-- Evaluation of `memoSwitchEval` when `memo u = none`. -/
theorem memoSwitchEval_of_none {V : Type u} [Fintype V] {G : Digraph V} {k : ℕ}
    {H : CCHTopology G} (lPlus : Fin (k + 1) → StaticWeight H.aug)
    (t : V) (memo : V → Option (Fin (k + 1) × ℕ∞)) (j : Fin (k + 1)) {u : V}
    (hnone : memo u = none) :
    memoSwitchEval H lPlus t memo j u =
      min (staticDist H.downGraph (H.downWeight (lPlus j)) u t)
        (⨅ v : {v : V // H.upGraph.Adj u v},
          (lPlus j v.2.1 : ℕ∞) + memoSwitchEval H lPlus t memo j v.1) := by
  rw [memoSwitchEval, hnone]

/-- One-step unfolding equation for `memoSwitchEval`. -/
theorem memoSwitchEval_eq {V : Type u} [Fintype V] {G : Digraph V} {k : ℕ}
    {H : CCHTopology G} (lPlus : Fin (k + 1) → StaticWeight H.aug)
    (t : V) (memo : V → Option (Fin (k + 1) × ℕ∞)) (j : Fin (k + 1)) (u : V) :
    memoSwitchEval H lPlus t memo j u =
      match memo u with
      | some (w_u, d_u) =>
        if w_u ≤ j then d_u
        else min (staticDist H.downGraph (H.downWeight (lPlus j)) u t)
          (⨅ v : {v : V // H.upGraph.Adj u v},
            (lPlus j v.2.1 : ℕ∞) + memoSwitchEval H lPlus t memo j v.1)
      | none =>
        min (staticDist H.downGraph (H.downWeight (lPlus j)) u t)
          (⨅ v : {v : V // H.upGraph.Adj u v},
            (lPlus j v.2.1 : ℕ∞) + memoSwitchEval H lPlus t memo j v.1) := by
  cases hmu : memo u with
  | none => exact memoSwitchEval_of_none lPlus t memo j hmu
  | some p =>
    rcases p with ⟨w_u, d_u⟩
    by_cases hle : w_u ≤ j
    · simpa [hle] using memoSwitchEval_of_some_le lPlus t memo hmu hle
    · simpa [hle] using memoSwitchEval_of_some_not_le lPlus t memo hmu hle

/-- **Memoized Metric-Switching Soundness (`main.tex:1002-1004`)**:
reusing any cached distance from a superset interval (`w_u ≤ j`) only underestimates
`upDownDist H (lPlus j) u t`, hence preserves the lower-bound property! -/
theorem memoSwitchEval_le_upDownDist {V : Type u} [Fintype V] {G : Digraph V} {k : ℕ}
    {H : CCHTopology G} {lPlus : Fin (k + 1) → StaticWeight H.aug} {t : V}
    {memo : V → Option (Fin (k + 1) × ℕ∞)}
    (hmono : ∀ {i j : Fin (k + 1)}, i ≤ j →
      ∀ ⦃u v : V⦄ (h : H.aug.Adj u v), lPlus i h ≤ lPlus j h)
    (hmemo : IsValidSwitchMemo H lPlus t memo) (j : Fin (k + 1)) (u : V) :
    memoSwitchEval H lPlus t memo j u ≤ upDownDist H (lPlus j) u t := by
  suffices ∀ (n : ℕ) (x : V), H.maxRank - H.rank x ≤ n →
      memoSwitchEval H lPlus t memo j x ≤ upDownDist H (lPlus j) x t from
    this (H.maxRank - H.rank u) u le_rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [memoSwitchEval]
    have hbase : min (staticDist H.downGraph (H.downWeight (lPlus j)) x t)
        (⨅ v : {v : V // H.upGraph.Adj x v},
          (lPlus j v.2.1 : ℕ∞) + memoSwitchEval H lPlus t memo j v.1) ≤
        upDownDist H (lPlus j) x t := by
      rw [← lazyRPHAST_eq_upDownDist H (lPlus j) t x, lazyRPHAST_eq]
      refine min_le_min le_rfl (le_iInf fun v ↦ ?_)
      have h1 : H.rank x < H.rank v.1 := v.2.2
      have h2 : H.rank v.1 ≤ H.maxRank := H.rank_le_maxRank v.1
      omega
    cases hmx : memo x with
    | none => exact hbase
    | some p =>
      rcases p with ⟨w_x, d_x⟩
      dsimp only
      split_ifs with hle
      · exact le_trans (hmemo x w_x d_x hmx) (upDownDist_mono_weight H (hmono hle) x t)
      · exact hbase
  | succ n ih =>
    intro x hx
    rw [memoSwitchEval]
    have hbase : min (staticDist H.downGraph (H.downWeight (lPlus j)) x t)
        (⨅ v : {v : V // H.upGraph.Adj x v},
          (lPlus j v.2.1 : ℕ∞) + memoSwitchEval H lPlus t memo j v.1) ≤
        upDownDist H (lPlus j) x t := by
      rw [← lazyRPHAST_eq_upDownDist H (lPlus j) t x, lazyRPHAST_eq]
      refine min_le_min le_rfl (le_iInf fun v ↦ le_trans (iInf_le _ v) ?_)
      have h1 : H.rank x < H.rank v.1 := v.2.2
      have h2 : H.rank v.1 ≤ H.maxRank := H.rank_le_maxRank v.1
      rw [lazyRPHAST_eq_upDownDist H (lPlus j) t v.1]
      exact add_le_add_right (ih v.1 (by omega)) _
    cases hmx : memo x with
    | none => exact hbase
    | some p =>
      rcases p with ⟨w_x, d_x⟩
      dsimp only
      split_ifs with hle
      · exact le_trans (hmemo x w_x d_x hmx) (upDownDist_mono_weight H (hmono hle) x t)
      · exact hbase

/-- **Counterexample: Memoized Metric Switching Breaks Feasibility (`main.tex:1007`)**:
when vertex `1` has exact Lazy RPHAST distance cached from the coarser interval `I₀ = [0, 10]`
(`D[1] = 1, W[1] = 0`) and vertex `0` is freshly evaluated on the tighter interval `I₁ = [5, 10]`
(`D[0] = 11, W[0] = 1`), with `l j` bound to `intervalMinWeight w (C.lo j) (C.hi j)` and finite
target reachability from every vertex, reusing `D[1]` at `τ' = 6 ∈ I₁` gives
`π(0, 5) = 11 > 1 + 1 = w(0→1, 5) + π(1, 6)`. -/
theorem counterexample_memoized_metricSwitch_not_feasible :
    ∃ (G : Digraph (Fin 3)) (H : CCHTopology G) (w : TDWeight G)
      (C : NestedIntervalChain 1 10)
      (lPlus : Fin 2 → StaticWeight H.aug)
      (memo : Fin 3 → Option (Fin 2 × ℕ∞)),
      let l : Fin 2 → StaticWeight G :=
        fun j ↦ intervalMinWeight w (C.lo j) (C.hi j) (C.lo_le_hi j)
      IsFIFO G w ∧
      (∀ j, IsValidStaticCH H (l j) (lPlus j)) ∧
      (∀ (j : Fin 2) (v : Fin 3), staticDist G (l j) v 2 ≠ ⊤) ∧
      (∀ (v : Fin 3) (j : Fin 2) (d : ℕ∞),
        memo v = some (j, d) → d = upDownDist H (lPlus j) v 2) ∧
      let π : TDPotential (Fin 3) :=
        fun v τ ↦ (memoSwitchEval H lPlus 2 memo (selectNestedIdx C τ) v).toNat
      ∃ (e : G.Adj 0 1) (τ : ℤ), C.lo 0 ≤ τ ∧ τ ≤ 10 ∧ ¬ IsFeasibleAt w π e τ := by
  let G : Digraph (Fin 3) := { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) }
  let H : CCHTopology G :=
    { aug := G
      rank := fun v ↦ 2 - v.1
      rank_injective := by
        intro a b h
        dsimp only at h
        ext; omega
      base_le := fun _ _ h ↦ h
      triangle_closed := by
        intro a x b h1 h2 hxa hxb
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · change 2 - (1 : Fin 3).1 < 2 - (0 : Fin 3).1 at hxa; omega
        · change 2 - (2 : Fin 3).1 < 2 - (1 : Fin 3).1 at hxa; omega }
  let w : TDWeight G := fun u v _ τ ↦
    if u = 0 ∧ v = 1 then 1
    else if τ < 5 then 1 else 10
  have hw : IsFIFO G w :=
    isFIFO_of_arrival_mono fun _ _ _ _ _ hle ↦ by dsimp only [w]; split_ifs <;> omega
  let C : NestedIntervalChain 1 10 :=
    { lo := fun j ↦ if j = 0 then 0 else 5
      hi := fun _ ↦ 10
      lo_mono := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all
      hi_anti := fun _ _ _ ↦ le_rfl
      τMax_le_hi := fun _ ↦ le_rfl
      lo_le_hi := fun j ↦ by fin_cases j <;> decide }
  let l : Fin 2 → StaticWeight G := fun j ↦ intervalMinWeight w (C.lo j) (C.hi j) (C.lo_le_hi j)
  let lPlus : Fin 2 → StaticWeight H.aug := l
  have hl0_01 : l 0 (Or.inl ⟨rfl, rfl⟩) = 1 := by
    apply le_antisymm
    · exact intervalMinWeight_le w (C.lo_le_hi 0) (Or.inl ⟨rfl, rfl⟩) (τ := 0)
        (by decide) (by decide)
    · exact le_intervalMinFun_iff.2 fun τ _ _ ↦ by simp [w]
  have hl0_12 : l 0 (Or.inr ⟨rfl, rfl⟩) = 1 := by
    apply le_antisymm
    · exact intervalMinWeight_le w (C.lo_le_hi 0) (Or.inr ⟨rfl, rfl⟩) (τ := 0)
        (show C.lo 0 ≤ 0 by decide) (show (0 : ℤ) ≤ C.hi 0 by decide)
    · exact le_intervalMinFun_iff.2 fun τ _ _ ↦ by dsimp only [w]; split_ifs <;> omega
  have hl1_01 : l 1 (Or.inl ⟨rfl, rfl⟩) = 1 := by
    apply le_antisymm
    · exact intervalMinWeight_le w (C.lo_le_hi 1) (Or.inl ⟨rfl, rfl⟩) (τ := 5)
        (by decide) (by decide)
    · exact le_intervalMinFun_iff.2 fun τ _ _ ↦ by simp [w]
  have hl1_12 : l 1 (Or.inr ⟨rfl, rfl⟩) = 10 := by
    apply le_antisymm
    · exact intervalMinWeight_le w (C.lo_le_hi 1) (Or.inr ⟨rfl, rfl⟩) (τ := 5)
        (show C.lo 1 ≤ 5 by decide) (show (5 : ℤ) ≤ C.hi 1 by decide)
    · exact le_intervalMinFun_iff.2 fun τ h1 _ ↦ by
        have hlo5 : (5 : ℤ) ≤ τ := h1
        dsimp only [w]
        split_ifs with h01 hlt
        · omega
        · omega
        · exact le_rfl
  have hch : ∀ j : Fin 2, IsValidStaticCH H (l j) (lPlus j) := by
    intro j
    rw [isValidStaticCH_iff]
    intro u v h
    refine ⟨?_, ?_⟩
    · let p : ArrowWalk G.AdjHom u v := ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) u) ⟨h⟩
      simpa [p, lPlus] using staticDist_le_walkWeight (l j) p
    · rw [le_staticDistLower_iff]
      intro p _
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases p with
        | @cons x _ p' e =>
          rcases e.down with ⟨rfl, _⟩ | ⟨_, h2⟩
          · change (lPlus j (Or.inl ⟨rfl, rfl⟩) : ℕ∞) ≤
              (staticWalkWeight (l j) (ArrowWalk.cons p' e) : ℕ∞)
            rw [staticWalkWeight_cons]
            exact ENat.natCast_le_natCast.2 (by simp [lPlus])
          · exact absurd h2 (by decide)
      · cases p with
        | @cons x _ p' e =>
          rcases e.down with ⟨_, h2⟩ | ⟨rfl, _⟩
          · exact absurd h2 (by decide)
          · change (lPlus j (Or.inr ⟨rfl, rfl⟩) : ℕ∞) ≤
              (staticWalkWeight (l j) (ArrowWalk.cons p' e) : ℕ∞)
            rw [staticWalkWeight_cons]
            exact ENat.natCast_le_natCast.2 (by simp [lPlus])
  have hfin : ∀ (j : Fin 2) (v : Fin 3), staticDist G (l j) v 2 ≠ ⊤ := by
    intro j v
    fin_cases v
    · let p : ArrowWalk G.AdjHom 0 2 :=
        ArrowWalk.cons
          (ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) 0) ⟨Or.inl ⟨rfl, rfl⟩⟩)
          ⟨Or.inr ⟨rfl, rfl⟩⟩
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (staticDist_le_walkWeight (l j) p)
    · let p : ArrowWalk G.AdjHom 1 2 :=
        ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) 1) ⟨Or.inr ⟨rfl, rfl⟩⟩
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (staticDist_le_walkWeight (l j) p)
    · change staticDist G (l j) 2 2 ≠ ⊤; rw [staticDist_self]; exact ENat.zero_ne_top
  have hdist0_12 : staticDist G (l 0) 1 2 = 1 := by
    apply le_antisymm
    · let p : ArrowWalk G.AdjHom 1 2 :=
        ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) 1) ⟨Or.inr ⟨rfl, rfl⟩⟩
      simpa [p, hl0_12] using staticDist_le_walkWeight (l 0) p
    · rw [le_staticDist_iff]
      intro p
      cases p with
      | @cons x _ p' e =>
        rcases e.down with ⟨_, h2⟩ | ⟨rfl, _⟩
        · exact absurd h2 (by decide)
        · change ((1 : ℕ) : ℕ∞) ≤ (staticWalkWeight (l 0) (ArrowWalk.cons p' e) : ℕ∞)
          rw [staticWalkWeight_cons, hl0_12]
          exact ENat.natCast_le_natCast.2 (by omega)
  have hdist1_02 : staticDist H.downGraph (H.downWeight (lPlus 1)) 0 2 = 11 := by
    have hdn01 : H.downGraph.Adj 0 1 := ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩
    have hdn12 : H.downGraph.Adj 1 2 := ⟨Or.inr ⟨rfl, rfl⟩, by decide⟩
    apply le_antisymm
    · let p : ArrowWalk H.downGraph.AdjHom 0 2 :=
        ArrowWalk.cons (ArrowWalk.cons (ArrowWalk.nil (Q := H.downGraph.AdjHom) 0) ⟨hdn01⟩) ⟨hdn12⟩
      have hle := staticDist_le_walkWeight (H.downWeight (lPlus 1)) p
      simpa [p, H.downWeight_apply, lPlus, hl1_01, hl1_12] using hle
    · rw [le_staticDist_iff]
      intro p
      cases p with
      | @cons x _ p' e =>
        rcases e.down.1 with ⟨_, h2⟩ | ⟨rfl, _⟩
        · exact absurd h2 (by decide)
        · cases p' with
          | @cons y _ p'' e' =>
            rcases e'.down.1 with ⟨rfl, _⟩ | ⟨_, h2⟩
            · change ((11 : ℕ) : ℕ∞) ≤
                (staticWalkWeight (H.downWeight (lPlus 1))
                  (ArrowWalk.cons (ArrowWalk.cons p'' e') e) : ℕ∞)
              rw [staticWalkWeight_cons, staticWalkWeight_cons,
                H.downWeight_apply, H.downWeight_apply]
              dsimp only [lPlus]
              rw [hl1_01, hl1_12]
              exact ENat.natCast_le_natCast.2 (by omega)
            · exact absurd h2 (by decide)
  let memo : Fin 3 → Option (Fin 2 × ℕ∞) := fun v ↦
    if v = 1 then some (0, 1) else none
  have hmemo : ∀ (v : Fin 3) (j : Fin 2) (d : ℕ∞),
      memo v = some (j, d) → d = upDownDist H (lPlus j) v 2 := by
    intro v j d hmv
    dsimp only [memo] at hmv
    split_ifs at hmv with hv
    subst hv
    cases hmv
    rw [upDownDist_eq_staticDist (hch 0), hdist0_12]
  have hsel5 : selectNestedIdx C 5 = 1 := by
    apply le_antisymm (Fin.le_last _)
    exact le_selectNestedIdx C (show C.lo 1 ≤ 5 by decide)
  have hsel6 : selectNestedIdx C 6 = 1 := by
    apply le_antisymm (Fin.le_last _)
    exact le_selectNestedIdx C (show C.lo 1 ≤ 6 by decide)
  have heval0 : memoSwitchEval H lPlus 2 memo 1 0 = 11 := by
    rw [memoSwitchEval]
    have hnone : memo 0 = none := rfl
    rw [hnone]
    have hempty : IsEmpty {v : Fin 3 // H.upGraph.Adj 0 v} :=
      ⟨fun v ↦ by
        have hlt : H.rank 0 < H.rank v.1 := v.2.2
        dsimp only [H] at hlt
        omega⟩
    simp [hdist1_02]
  have heval1 : memoSwitchEval H lPlus 2 memo 1 1 = 1 := by
    rw [memoSwitchEval]
    have hsome : memo 1 = some (0, 1) := rfl
    rw [hsome]
    simp
  refine ⟨G, H, w, C, lPlus, memo, hw, hch, hfin, hmemo, Or.inl ⟨rfl, rfl⟩, 5,
    by decide, by omega, ?_⟩
  rw [isFeasibleAt_iff, arrivalEdge_eq]
  have hw01 : w (Or.inl ⟨rfl, rfl⟩ : G.Adj 0 1) 5 = 1 := rfl
  rw [hw01]
  change ¬ (((memoSwitchEval H lPlus 2 memo (selectNestedIdx C 5) 0).toNat : ℤ) ≤
    (1 : ℤ) + ((memoSwitchEval H lPlus 2 memo (selectNestedIdx C (5 + 1)) 1).toNat : ℤ))
  rw [hsel5, show (5 : ℤ) + 1 = 6 by omega, hsel6, heval0, heval1]
  decide

/-- **Counterexample: Non-Nested Metric Switching Violates Strong FIFO (`main.tex:996, 1005-1006`,
`arXiv:2207.00381`)**:
selecting two non-nested sub-intervals `I₁ = [0, 10]` (length 10) and `I₂ = [3, 12]` (length 9)
inside `I₀ = [0, 14]`, both containing `τMax = 10 ≥ 0` (satisfying `main.tex:996`), causes the
shortest-containing-interval potential over `{I₀, I₁, I₂}` to jump *downward* from `2` at `τ = 2`
to `0` at `τ = 3` strictly inside `[0, τMax]`, violating Strong FIFO (`3 + 0 = 3 ≤ 4 = 2 + 2`).
Requiring nested sub-intervals (`NestedIntervalChain`) restores Strong FIFO
(`idealMetricSwitchPotential_strongFIFO`). -/
theorem counterexample_nonNested_metricSwitch_not_FIFO :
    ∃ (G : Digraph (Fin 2)) (w : TDWeight G) (τMax : ℤ),
      0 ≤ τMax ∧
      IsFIFO G w ∧
      let I₀ : ℤ × ℤ := (0, 14)
      let I₁ : ℤ × ℤ := (0, 10)
      let I₂ : ℤ × ℤ := (3, 12)
      -- Both sub-intervals lie inside `I₀` and contain `τMax` (`main.tex:996`).
      (I₀.1 ≤ I₁.1 ∧ I₁.2 ≤ I₀.2 ∧ τMax ≤ I₁.2) ∧
      (I₀.1 ≤ I₂.1 ∧ I₂.2 ≤ I₀.2 ∧ τMax ≤ I₂.2) ∧
      -- `I₂` is strictly shorter than `I₁` (and both are shorter than `I₀`).
      (I₂.2 - I₂.1 < I₁.2 - I₁.1) ∧
      (I₁.2 - I₁.1 < I₀.2 - I₀.1) ∧
      let l₀ := intervalMinWeight w 0 14 (by decide)
      let l₁ := intervalMinWeight w 0 10 (by decide)
      let l₂ := intervalMinWeight w 3 12 (by decide)
      -- Shortest-containing-interval rule over `{I₀, I₁, I₂}` (`main.tex:997`).
      let π : TDPotential (Fin 2) := fun v τ ↦
        if I₂.1 ≤ τ ∧ τ ≤ I₂.2 then (staticDist G l₂ v 1).toNat
        else if I₁.1 ≤ τ ∧ τ ≤ I₁.2 then (staticDist G l₁ v 1).toNat
        else (staticDist G l₀ v 1).toNat
      ∃ τ₁ τ₂ : ℤ, 0 ≤ τ₁ ∧ τ₁ < τ₂ ∧ τ₂ ≤ τMax ∧
        potentialArrival π 0 τ₂ ≤ potentialArrival π 0 τ₁ := by
  let G : Digraph (Fin 2) := { Adj := fun u v ↦ u = 0 ∧ v = 1 }
  let w : TDWeight G := fun _ _ _ τ ↦ (12 - τ).toNat
  have hw : IsFIFO G w := isFIFO_of_arrival_mono fun _ _ _ _ _ hle ↦ by dsimp only [w]; omega
  let l₀ := intervalMinWeight w 0 14 (by decide)
  let l₁ := intervalMinWeight w 0 10 (by decide)
  let l₂ := intervalMinWeight w 3 12 (by decide)
  have hl₁01 : l₁ (⟨rfl, rfl⟩ : G.Adj 0 1) = 2 := by
    apply le_antisymm
    · exact intervalMinWeight_le w (by decide) ⟨rfl, rfl⟩ (τ := 10) (by omega) (by omega)
    · exact le_intervalMinFun_iff.2 fun τ _ h2 ↦ by dsimp only [w]; omega
  have hl₂01 : l₂ (⟨rfl, rfl⟩ : G.Adj 0 1) = 0 := by
    apply le_antisymm
    · exact intervalMinWeight_le w (by decide) ⟨rfl, rfl⟩ (τ := 12) (by omega) (by omega)
    · exact Nat.zero_le _
  have hdist₁ : staticDist G l₁ 0 1 = 2 := by
    apply le_antisymm
    · let p : ArrowWalk G.AdjHom 0 1 :=
        ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) 0) ⟨⟨rfl, rfl⟩⟩
      have hle := staticDist_le_walkWeight l₁ p
      simpa [p, hl₁01] using hle
    · rw [le_staticDist_iff]
      intro p
      cases p with
      | @cons u _ p' e =>
        rcases e.down with ⟨rfl, _⟩
        change ((2 : ℕ) : ℕ∞) ≤ (staticWalkWeight l₁ (ArrowWalk.cons p' e) : ℕ∞)
        rw [staticWalkWeight_cons, hl₁01]
        exact ENat.natCast_le_natCast.2 (by omega)
  have hdist₂ : staticDist G l₂ 0 1 = 0 := by
    apply le_antisymm
    · let p : ArrowWalk G.AdjHom 0 1 :=
        ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) 0) ⟨⟨rfl, rfl⟩⟩
      have hle := staticDist_le_walkWeight l₂ p
      simpa [p, hl₂01] using hle
    · exact bot_le
  refine ⟨G, w, 10, by omega, hw, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
    by omega, by omega, 2, 3, by omega, by omega, by omega, ?_⟩
  rw [potentialArrival_eq, potentialArrival_eq]
  have h2 : (if (3 : ℤ) ≤ 2 ∧ (2 : ℤ) ≤ 12 then ((staticDist G l₂ 0 1).toNat : ℤ)
      else if (0 : ℤ) ≤ 2 ∧ (2 : ℤ) ≤ 10 then ((staticDist G l₁ 0 1).toNat : ℤ)
      else ((staticDist G l₀ 0 1).toNat : ℤ)) = 2 := by
    rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, hdist₁]; rfl
  have h3 : (if (3 : ℤ) ≤ 3 ∧ (3 : ℤ) ≤ 12 then ((staticDist G l₂ 0 1).toNat : ℤ)
      else if (0 : ℤ) ≤ 3 ∧ (3 : ℤ) ≤ 10 then ((staticDist G l₁ 0 1).toNat : ℤ)
      else ((staticDist G l₀ 0 1).toNat : ℤ)) = 0 := by
    rw [ite_eq_left ⟨by omega, by omega⟩, hdist₂]; rfl
  change 3 + (if (3 : ℤ) ≤ 3 ∧ (3 : ℤ) ≤ 12 then ((staticDist G l₂ 0 1).toNat : ℤ)
      else if (0 : ℤ) ≤ 3 ∧ (3 : ℤ) ≤ 10 then ((staticDist G l₁ 0 1).toNat : ℤ)
      else ((staticDist G l₀ 0 1).toNat : ℤ)) ≤
    2 + (if (3 : ℤ) ≤ 2 ∧ (2 : ℤ) ≤ 12 then ((staticDist G l₂ 0 1).toNat : ℤ)
      else if (0 : ℤ) ≤ 2 ∧ (2 : ℤ) ≤ 10 then ((staticDist G l₁ 0 1).toNat : ℤ)
      else ((staticDist G l₀ 0 1).toNat : ℤ))
  rw [h2, h3]
  omega

end

end Papers.arxiv_2207_00381
