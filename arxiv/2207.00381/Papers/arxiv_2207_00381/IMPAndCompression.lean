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

public import Papers.arxiv_2207_00381.MMP
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Interval

/-!
# Interval-Minimum Potentials (IMP), Compression, and Evaluation-Time Tightening

This module formalizes Section 3.2 (Interval-Minimum Potentials, bucketization, and AILR),
Section 3.3 (weight-function compression and resumable early-stopping squared-difference sums),
Appendix C.1 (reduced-graph IMP/AILR via perfect customization), and Appendix C.2 (IMP
evaluation-time arrival-interval tightening and bucket-memo reuse) of
Nils Werner and Tim Zeitz, *Combining Predicted and Live Traffic with Time-Dependent A\*
Potentials* (`arXiv:2207.00381`, ESA 2022).

## Main definitions

- `bucketIndex`, `bucketStart`, `bucketMinFun`, `bucketMinWeight`: piecewise-constant bucket
  lower-bound functions $\underline{b'^+}(uv, \tau)$ of duration $\beta > 0$ (`main.tex:432-437`).
- `IsValidTDLowerCH`: CATCHUp time-dependent lower-bound customization specification
  $\underline{b^+}(uv, \tau) \le \mathcal{D}^\prec_p(u, v, \tau)$ (`main.tex:431`).
- `ailrLowDist`, `ailrHighDist`, `ailrLow`, `ailrHigh`: Arrival Interval Lazy RPHAST (AILR)
  (`main.tex:443-447`).
- `impEdgeWeight`, `impPotential`, `impReducedPotential`: Interval-Minimum Potential evaluated by
  Lazy RPHAST on $G^+$ and on the perfectly-customized reduced graph $G^*$
  (`main.tex:448-457, 988-991`).
- `mergeStaticWeights`, `compressedWeightFamily`, `sqDiffPartialSum`, `sqDiffFullSum`:
  indirection-based weight compression and resumable partial squared-difference sums
  (`main.tex:478-494`).
- `splitUpDownDist`, `impTightenedEdgeWeight`, `impTightenedPotential`: IMP evaluation-time
  arrival-interval tightening $[\max(\tau_{\min}(v), \tau), \tau_{\max}(v)]$ on the upward DFS
  combined with an untightened downward pass (`main.tex:451-458, 1010-1018`).

## Main results

- `staticDistLower_min_le_iInf_tdDistLower`: time-dependent CATCHUp lower bounds $b^+_{\min}$ are
  always at least as tight as static-lower-bound customization $w^+_{\min}$ (`main.tex:439`).
- `ailrInterval_mem_optimal`, `ailrReducedInterval_mem_optimal`: AILR arrival intervals enclose
  every optimal arrival time on both $G^+$ and $G^*$ (`main.tex:443-447, 988-991`).
- `impPotential_strongFIFO`, `impPotential_lowerBound_along_walk`, `impPotential_astar_exact`,
  `impReducedPotential_astar_exact`: Strong FIFO, lower-bound property, and exact A* target
  settlement for IMP on both $G^+$ and $G^*$.
- `counterexample_imp_not_feasible`: piecewise-constant bucketization breaks IMP feasibility
  (`main.tex:470`).
- `compressedMMP_astar_exact`, `compressedIMP_astar_exact`, `sqDiffPartialSum_early_stop_sound`,
  `sqDiffPartialSum_resume_eq`: compression soundness and early-stopping/resumption exactness.
- `impTightenedPotential_eq_upDownDist`, `impTightenedPotential_eq_splitUpDownDist`,
  `impTightenedPotential_ge_standard`, `impTightenedPotential_strongFIFO`,
  `impTightenedPotential_astar_exact`, `impBucketMemo_reuse_sound`,
  `counterexample_impBucketMemo_smaller_bucket_unsound`: soundness of IMP tightening and bucket
  memoization (`main.tex:1010-1018`).
-/

namespace Papers.arxiv_2207_00381

open TauCeti

public section

universe u

/-! ### Bucketization and CATCHUp Time-Dependent Lower Bounds (`main.tex:430-439`) -/

/-- Bucket index $\lfloor \tau / \beta \rfloor$ using Euclidean floor division on `ℤ`
(`main.tex:433`). -/
def bucketIndex (β : ℕ) (τ : ℤ) : ℤ :=
  τ / (β : ℤ)

/-- Unfolding equation for `bucketIndex`. -/
theorem bucketIndex_eq (β : ℕ) (τ : ℤ) :
    bucketIndex β τ = τ / (β : ℤ) := by
  rw [bucketIndex]

/-- Start time $\beta \lfloor \tau / \beta \rfloor$ of the bucket of length `β` containing `τ`
(`main.tex:433`). -/
def bucketStart (β : ℕ) (τ : ℤ) : ℤ :=
  (β : ℤ) * bucketIndex β τ

/-- Unfolding equation for `bucketStart`. -/
theorem bucketStart_eq (β : ℕ) (τ : ℤ) :
    bucketStart β τ = (β : ℤ) * bucketIndex β τ := by
  rw [bucketStart]

/-- `bucketStart β τ ≤ τ` for every `β > 0`. -/
theorem bucketStart_le {β : ℕ} (hβ : 0 < β) (τ : ℤ) :
    bucketStart β τ ≤ τ := by
  unfold bucketStart bucketIndex
  have hpos : (0 : ℤ) < (β : ℤ) := Int.natCast_pos.2 hβ
  have hmod : 0 ≤ τ % (β : ℤ) := Int.emod_nonneg τ (ne_of_gt hpos)
  have hdiv : (β : ℤ) * (τ / (β : ℤ)) + τ % (β : ℤ) = τ := Int.mul_ediv_add_emod τ (β : ℤ)
  omega

/-- `τ < bucketStart β τ + β` for every `β > 0`. -/
theorem lt_bucketStart_add {β : ℕ} (hβ : 0 < β) (τ : ℤ) :
    τ < bucketStart β τ + (β : ℤ) := by
  unfold bucketStart bucketIndex
  have hpos : (0 : ℤ) < (β : ℤ) := Int.natCast_pos.2 hβ
  have hmod : τ % (β : ℤ) < (β : ℤ) := Int.emod_lt_of_pos τ hpos
  have hdiv : (β : ℤ) * (τ / (β : ℤ)) + τ % (β : ℤ) = τ := Int.mul_ediv_add_emod τ (β : ℤ)
  omega

/-- `bucketIndex` is monotone in `τ` for `β > 0`. -/
theorem bucketIndex_mono {β : ℕ} (hβ : 0 < β) {τ₁ τ₂ : ℤ} (hle : τ₁ ≤ τ₂) :
    bucketIndex β τ₁ ≤ bucketIndex β τ₂ := by
  unfold bucketIndex
  exact Int.ediv_le_ediv (Int.natCast_pos.2 hβ) hle

/-- Piecewise-constant bucket lower bound
$\underline{b'^+}(e, \tau) := \min \{ f(\tau') \mid \beta \lfloor \tau/\beta \rfloor \le \tau'
< \beta (\lfloor \tau/\beta \rfloor + 1) \}$ (`main.tex:433`). -/
def bucketMinFun (f : ℤ → ℕ) (β : ℕ) (hβ : 0 < β) (τ : ℤ) : ℕ :=
  (Finset.Ico (bucketStart β τ) (bucketStart β τ + (β : ℤ))).inf'
    (Finset.nonempty_Ico.2 (by have : (0 : ℤ) < (β : ℤ) := Int.natCast_pos.2 hβ; omega)) f

/-- `bucketMinFun f β hβ τ ≤ f σ` for every `σ` in the same bucket as `τ`. -/
theorem bucketMinFun_le_of_mem (f : ℤ → ℕ) {β : ℕ} (hβ : 0 < β) {τ σ : ℤ}
    (hlo : bucketStart β τ ≤ σ) (hhi : σ < bucketStart β τ + (β : ℤ)) :
    bucketMinFun f β hβ τ ≤ f σ :=
  Finset.inf'_le f (Finset.mem_Ico.2 ⟨hlo, hhi⟩)

/-- `bucketMinFun f β hβ τ ≤ f τ` everywhere (`main.tex:433`). -/
theorem bucketMinFun_le (f : ℤ → ℕ) {β : ℕ} (hβ : 0 < β) (τ : ℤ) :
    bucketMinFun f β hβ τ ≤ f τ :=
  bucketMinFun_le_of_mem f hβ (bucketStart_le hβ τ) (lt_bucketStart_add hβ τ)

/-- `a ≤ bucketMinFun f β hβ τ` iff `a ≤ f σ` for every `σ` in the bucket of `τ`. -/
theorem le_bucketMinFun_iff {f : ℤ → ℕ} {β : ℕ} {hβ : 0 < β} {τ : ℤ} {a : ℕ} :
    a ≤ bucketMinFun f β hβ τ ↔
      ∀ σ : ℤ, bucketStart β τ ≤ σ → σ < bucketStart β τ + (β : ℤ) → a ≤ f σ := by
  rw [bucketMinFun, Finset.le_inf'_iff]
  simp only [Finset.mem_Ico, and_imp]

/-- `bucketMinFun` is constant on each bucket (`main.tex:432-436`). -/
theorem bucketMinFun_const_on_bucket (f : ℤ → ℕ) {β : ℕ} (hβ : 0 < β) {τ₁ τ₂ : ℤ}
    (h : bucketIndex β τ₁ = bucketIndex β τ₂) :
    bucketMinFun f β hβ τ₁ = bucketMinFun f β hβ τ₂ := by
  have hs : bucketStart β τ₁ = bucketStart β τ₂ := by
    unfold bucketStart; rw [h]
  simp only [bucketMinFun, hs]

/-- Edgewise bucketization of a time-dependent weight function on `G` (`main.tex:433`). -/
def bucketMinWeight {V : Type u} {G : Digraph V} (w : TDWeight G) (β : ℕ) (hβ : 0 < β) :
    TDWeight G :=
  fun _ _ h τ ↦ bucketMinFun (w h) β hβ τ

/-- Evaluation equation for `bucketMinWeight`. -/
theorem bucketMinWeight_apply {V : Type u} {G : Digraph V} (w : TDWeight G)
    {β : ℕ} (hβ : 0 < β) {u v : V} (h : G.Adj u v) (τ : ℤ) :
    bucketMinWeight w β hβ h τ = bucketMinFun (w h) β hβ τ := by
  rw [bucketMinWeight]

/-- `bucketMinWeight` is pointwise `≤ w`. -/
theorem bucketMinWeight_le {V : Type u} {G : Digraph V} (w : TDWeight G) {β : ℕ} (hβ : 0 < β)
    {u v : V} (h : G.Adj u v) (τ : ℤ) :
    bucketMinWeight w β hβ h τ ≤ w h τ :=
  bucketMinFun_le (w h) hβ τ

/-- **Scalar Bound Tightness (`main.tex:439`)**: for any global scalar lower bound `wMin ≤ w`,
the static lower-bound customization $w^+_{\min}(u, v) = \mathcal{D}^\prec_{w_{\min}}(u, v)$ is
always $\le$ the infimum over time of the time-dependent CATCHUp lower bound
$b^+_{\min}(u, v) = \inf_\tau \mathcal{D}^\prec_w(u, v, \tau)$. -/
theorem staticDistLower_min_le_iInf_tdDistLower {V : Type u} {G : Digraph V}
    {w : TDWeight G} {wMin : StaticWeight G}
    (hle : ∀ ⦃u v : V⦄ (e : G.Adj u v) (τ : ℤ), wMin e ≤ w e τ)
    (rank : V → ℕ) (u v : V) :
    staticDistLower G wMin rank u v ≤ ⨅ τ : ℤ, tdDistLower G w rank u v τ := by
  refine le_iInf fun τ ↦ ?_
  rw [le_tdDistLower_iff]
  intro p hp
  have h1 : staticDistLower G wMin rank u v ≤ (staticWalkWeight wMin p : ℕ∞) :=
    staticDistLower_le_walkWeight wMin p hp
  have h2 : staticWalkWeight wMin p ≤ travelTime w p τ := by
    rw [← travelTime_staticToTD wMin p τ]
    exact travelTime_mono_weight (isFIFO_staticToTD G wMin)
      (fun _ _ e σ ↦ by rw [staticToTD_apply]; exact hle e σ) p τ
  exact le_trans h1 (ENat.natCast_le_natCast.2 h2)

/-- CATCHUp time-dependent lower-bound customization specification (`main.tex:431`):
every edge `uv ∈ E⁺` satisfies $\underline{b^+}(uv, \tau) \le \mathcal{D}^\prec_w(u, v, \tau)$
for all departure times `τ`. -/
def IsValidTDLowerCH {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (w : TDWeight G) (bLow : TDWeight H.aug) : Prop :=
  ∀ ⦃u v : V⦄ (h : H.aug.Adj u v) (τ : ℤ), (bLow h τ : ℕ∞) ≤ tdDistLower G w H.rank u v τ

/-- Characterization of `IsValidTDLowerCH` for downstream modules. -/
theorem isValidTDLowerCH_iff {V : Type u} {G : Digraph V} {H : CCHTopology G}
    {w : TDWeight G} {bLow : TDWeight H.aug} :
    IsValidTDLowerCH H w bLow ↔
      ∀ ⦃u v : V⦄ (h : H.aug.Adj u v) (τ : ℤ),
        (bLow h τ : ℕ∞) ≤ tdDistLower G w H.rank u v τ := by
  rfl

/-- Bucketization preserves `IsValidTDLowerCH` (`main.tex:433`). -/
theorem bucketMinWeight_isValidTDLowerCH {V : Type u} {G : Digraph V} {H : CCHTopology G}
    {w : TDWeight G} {bLow : TDWeight H.aug} (hb : IsValidTDLowerCH H w bLow)
    {β : ℕ} (hβ : 0 < β) :
    IsValidTDLowerCH H w (bucketMinWeight bLow β hβ) := fun _ _ h τ ↦
  le_trans (ENat.natCast_le_natCast.2 (bucketMinWeight_le bLow hβ h τ)) (hb h τ)

/-- Any valid CATCHUp lower bound for `w₁` (with `w₁` FIFO) remains valid for any larger weight
`w₂ ≥ w₁` (in particular, predicted CATCHUp bounds remain valid for combined traffic). -/
theorem isValidTDLowerCH_of_le_weight {V : Type u} {G : Digraph V} {H : CCHTopology G}
    {w₁ w₂ : TDWeight G} {bLow : TDWeight H.aug}
    (h₁ : IsFIFO G w₁)
    (hle : ∀ ⦃u v : V⦄ (e : G.Adj u v) (τ : ℤ), w₁ e τ ≤ w₂ e τ)
    (hb : IsValidTDLowerCH H w₁ bLow) :
    IsValidTDLowerCH H w₂ bLow := fun _ _ h τ ↦
  le_trans (hb h τ) (tdDistLower_mono_weight h₁ hle H.rank _ _ τ)

/-! ### AILR: Arrival Interval Lazy RPHAST (`main.tex:443-448, 988-991`) -/

/-- AILR travel-time lower bound from `s` to `v` computed by reverse Lazy RPHAST on `bMinPlus`
(`main.tex:444-447`). -/
noncomputable def ailrLowDist {V : Type u} [Fintype V] {G : Digraph V} (H : CCHTopology G)
    (bMinPlus : StaticWeight H.aug) (s v : V) : ℕ∞ :=
  reverseLazyRPHAST H bMinPlus
    (fun x ↦ staticDist H.upGraph (H.upWeight bMinPlus) s x) v

/-- AILR travel-time upper bound from `s` to `v` computed by reverse Lazy RPHAST on `cMaxPlus`
(`main.tex:444-447`). -/
noncomputable def ailrHighDist {V : Type u} [Fintype V] {G : Digraph V} (H : CCHTopology G)
    (cMaxPlus : StaticWeight H.aug) (s v : V) : ℕ∞ :=
  reverseLazyRPHAST H cMaxPlus
    (fun x ↦ staticDist H.upGraph (H.upWeight cMaxPlus) s x) v

/-- AILR lower arrival-time bound $\tau_{\min}(v)$ (`main.tex:444-447`). -/
noncomputable def ailrLow {V : Type u} [Fintype V] {G : Digraph V} (H : CCHTopology G)
    (bMinPlus : StaticWeight H.aug) (s : V) (tdep : ℤ) (v : V) : WithTop ℤ :=
  addENat tdep (ailrLowDist H bMinPlus s v)

/-- AILR upper arrival-time bound $\tau_{\max}(v)$ (`main.tex:444-447`). -/
noncomputable def ailrHigh {V : Type u} [Fintype V] {G : Digraph V} (H : CCHTopology G)
    (cMaxPlus : StaticWeight H.aug) (s : V) (tdep : ℤ) (v : V) : WithTop ℤ :=
  addENat tdep (ailrHighDist H cMaxPlus s v)

/-- **AILR Soundness Theorem (§3.2, `main.tex:443-447`)**:
for every vertex `v`, the true optimal arrival time `tdArrival G w s v tdep` lies in the
AILR arrival interval `[ailrLow H bMinPlus s tdep v, ailrHigh H cMaxPlus s tdep v]`. -/
theorem ailrInterval_mem_optimal {V : Type u} [Fintype V] {G : Digraph V} {H : CCHTopology G}
    {w : TDWeight G} (hw : IsFIFO G w)
    {bMinPlus : StaticWeight H.aug} {cMax : StaticWeight G} {cMaxPlus : StaticWeight H.aug}
    (hbMin : ∀ ⦃u v : V⦄ (h : H.aug.Adj u v) (τ : ℤ),
      (bMinPlus h : ℕ∞) ≤ tdDistLower G w H.rank u v τ)
    (hcMax : ∀ ⦃u v : V⦄ (e : G.Adj u v) (τ : ℤ), w e τ ≤ cMax e)
    (hchMax : IsValidStaticCH H cMax cMaxPlus)
    (s : V) (tdep : ℤ) (v : V) :
    ailrLow H bMinPlus s tdep v ≤ tdArrival G w s v tdep ∧
      tdArrival G w s v tdep ≤ ailrHigh H cMaxPlus s tdep v := by
  constructor
  · rw [ailrLow, ailrLowDist, reverseLazyRPHAST_eq_upDownDist, tdArrival_eq]
    apply (addENat_le_iff tdep).2
    cases hd : tdDist G w s v tdep with
    | top => exact le_top
    | coe d =>
      obtain ⟨p, hpPath, _, hpTime⟩ := exists_simple_prefixOptimal_walk hw hd
      rw [← hpTime]
      refine upDownDist_le_travelTime_of_simple hpPath fun p₁ r p₂ h _ hr ↦ ?_
      have h1 := le_trans (hbMin h (arrivalTime w p₁ tdep))
        (tdDistLower_le_travelTime w r hr (arrivalTime w p₁ tdep))
      exact ENat.natCast_le_natCast.1 h1
  · rw [ailrHigh, ailrHighDist, reverseLazyRPHAST_eq_upDownDist,
      upDownDist_eq_staticDist hchMax, tdArrival_eq]
    apply (addENat_le_iff tdep).2
    rw [← tdDist_staticToTD (τ := tdep)]
    exact tdDist_mono_weight hw (fun _ _ e σ ↦ by rw [staticToTD_apply]; exact hcMax e σ) s v tdep

/-- Reduced-graph keep predicate for IMP perfect customization (Appendix C.1, `main.tex:991`):
removes edges `uv ∈ E⁺` where $\mathcal{D}_{c_{\max}}(u, v) < b^+_{\min}(uv)$. -/
def impReducedKeep {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (cMax : StaticWeight G) (bMinPlus : StaticWeight H.aug) :
    ∀ ⦃u v : V⦄, H.aug.Adj u v → Prop :=
  fun u v h ↦ ¬ (staticDist G cMax u v < (bMinPlus h : ℕ∞))

/-- Characterization of `impReducedKeep` for downstream modules. -/
theorem impReducedKeep_iff {V : Type u} {G : Digraph V} {H : CCHTopology G}
    {cMax : StaticWeight G} {bMinPlus : StaticWeight H.aug} {u v : V} {h : H.aug.Adj u v} :
    impReducedKeep H cMax bMinPlus h ↔ ¬ (staticDist G cMax u v < (bMinPlus h : ℕ∞)) := by
  rfl

/-- **Reduced-Graph AILR Soundness Theorem (Appendix C.1, `main.tex:988-991`)**:
on the perfectly-customized reduced graph $G^*$ defined by `impReducedKeep`, the reduced
up-down arrival interval still encloses every optimal arrival time `tdArrival G w s v tdep`. -/
theorem ailrReducedInterval_mem_optimal {V : Type u} {G : Digraph V} {H : CCHTopology G}
    {w : TDWeight G} (hw : IsFIFO G w)
    {bMinPlus : StaticWeight H.aug} {cMax : StaticWeight G} {cMaxPlus : StaticWeight H.aug}
    (hbMin : ∀ ⦃u v : V⦄ (h : H.aug.Adj u v) (τ : ℤ),
      (bMinPlus h : ℕ∞) ≤ tdDistLower G w H.rank u v τ)
    (hcMax : ∀ ⦃u v : V⦄ (e : G.Adj u v) (τ : ℤ), w e τ ≤ cMax e)
    (hchMax : IsValidStaticCH H cMax cMaxPlus)
    (s : V) (tdep : ℤ) (v : V) :
    addENat tdep (reducedUpDownDist H (impReducedKeep H cMax bMinPlus) bMinPlus s v) ≤
        tdArrival G w s v tdep ∧
      tdArrival G w s v tdep ≤
        addENat tdep (reducedUpDownDist H (impReducedKeep H cMax bMinPlus) cMaxPlus s v) := by
  have hupper : ∀ ⦃a b : V⦄ (_ : H.aug.Adj a b) (τ : ℤ),
      tdDist G w a b τ ≤ staticDist G cMax a b := fun a b _ τ ↦ by
    rw [← tdDist_staticToTD (τ := τ)]
    exact tdDist_mono_weight hw (fun _ _ e σ ↦ by rw [staticToTD_apply]; exact hcMax e σ) a b τ
  constructor
  · rw [tdArrival_eq]
    apply (addENat_le_iff tdep).2
    cases hd : tdDist G w s v tdep with
    | top => exact le_top
    | coe d =>
      obtain ⟨p, hpPath, hpOpt, hpTime⟩ := exists_simple_prefixOptimal_walk hw hd
      rw [← hpTime]
      refine reducedUpDownDist_le_travelTime_of_prefixOptimal hupper hbMin
        (fun _ _ _ h ↦ h) hpPath hpOpt fun p₁ r p₂ h _ hr ↦ ?_
      have h1 := le_trans (hbMin h (arrivalTime w p₁ tdep))
        (tdDistLower_le_travelTime w r hr (arrivalTime w p₁ tdep))
      exact ENat.natCast_le_natCast.1 h1
  · rw [tdArrival_eq]
    apply (addENat_le_iff tdep).2
    have h1 : tdDist G w s v tdep ≤ staticDist G cMax s v := by
      rw [← tdDist_staticToTD (τ := tdep)]
      exact tdDist_mono_weight hw (fun _ _ e σ ↦ by rw [staticToTD_apply]; exact hcMax e σ) s v tdep
    have h2 : staticDist G cMax s v = upDownDist H cMaxPlus s v :=
      (upDownDist_eq_staticDist hchMax s v).symm
    have h3 : upDownDist H cMaxPlus s v ≤
        reducedUpDownDist H (impReducedKeep H cMax bMinPlus) cMaxPlus s v :=
      upDownDist_le_reducedUpDownDist H _ cMaxPlus s v
    exact le_trans h1 (h2 ▸ h3)

/-! ### IMP: Interval-Minimum Potentials (`main.tex:448-471, 988-991`) -/

/-- Effective static edge weight on `H.aug` used by IMP (`main.tex:450-456`):
each edge `u → v` (both in the downward Dijkstra on $G^\downarrow$ and in the upward Lazy RPHAST
DFS on $G^\uparrow$) is evaluated as $\min_{\tau \in [\tau_{\min}(u), \tau_{\max}(u)]}
\underline{b'^+}(uv, \tau)$ using the arrival interval of its tail vertex `u`. -/
def impEdgeWeight {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (bPrime : TDWeight H.aug) (τMin τMax : V → ℤ)
    (hI : ∀ u : V, τMin u ≤ τMax u) : StaticWeight H.aug :=
  fun u _ h ↦ intervalMinFun (bPrime h) (τMin u) (τMax u) (hI u)

/-- Evaluation equation for `impEdgeWeight`. -/
theorem impEdgeWeight_apply {V : Type u} {G : Digraph V} {H : CCHTopology G}
    (bPrime : TDWeight H.aug) (τMin τMax : V → ℤ)
    (hI : ∀ u : V, τMin u ≤ τMax u) {u v : V} (h : H.aug.Adj u v) :
    impEdgeWeight H bPrime τMin τMax hI h = intervalMinFun (bPrime h) (τMin u) (τMax u) (hI u) := by
  rw [impEdgeWeight]

/-- **Interval-Minimum Potential (IMP)** (`main.tex:448-457`): constant-per-query time-dependent
potential computed by Lazy RPHAST on `H` with `impEdgeWeight`. -/
noncomputable def impPotential {V : Type u} [Fintype V] {G : Digraph V} (H : CCHTopology G)
    (bPrime : TDWeight H.aug) (τMin τMax : V → ℤ)
    (hI : ∀ u : V, τMin u ≤ τMax u) (t : V) : TDPotential V :=
  staticPotential fun v ↦
    (lazyRPHAST H (impEdgeWeight H bPrime τMin τMax hI)
      (fun u ↦ staticDist H.revDownGraph
        (reverseStaticWeight (H.downWeight (impEdgeWeight H bPrime τMin τMax hI))) t u) v).toNat

/-- `impPotential` equals `(upDownDist H (impEdgeWeight ...) v t).toNat`. -/
theorem impPotential_eq_upDownDist {V : Type u} [Fintype V] {G : Digraph V} (H : CCHTopology G)
    (bPrime : TDWeight H.aug) (τMin τMax : V → ℤ)
    (hI : ∀ u : V, τMin u ≤ τMax u) (t v : V) (τ : ℤ) :
    impPotential H bPrime τMin τMax hI t v τ =
      (upDownDist H (impEdgeWeight H bPrime τMin τMax hI) v t).toNat := by
  simp only [impPotential, staticPotential_apply]
  have hrev : (fun u ↦ staticDist H.revDownGraph
      (reverseStaticWeight (H.downWeight (impEdgeWeight H bPrime τMin τMax hI))) t u) =
      (fun u ↦ staticDist H.downGraph (H.downWeight (impEdgeWeight H bPrime τMin τMax hI)) u t) :=
    funext fun u ↦ staticDist_reverse H.downGraph _ u t
  rw [hrev, lazyRPHAST_eq_upDownDist]

/-- `impPotential` is constant in `τ` for a given query, hence Strong FIFO (`main.tex:469`). -/
theorem impPotential_strongFIFO {V : Type u} [Fintype V] {G : Digraph V} (H : CCHTopology G)
    (bPrime : TDWeight H.aug) (τMin τMax : V → ℤ)
    (hI : ∀ u : V, τMin u ≤ τMax u) (t : V) :
    IsStrongFIFO (impPotential H bPrime τMin τMax hI t) :=
  isStrongFIFO_staticPotential fun v ↦
    (lazyRPHAST H (impEdgeWeight H bPrime τMin τMax hI)
      (fun u ↦ staticDist H.revDownGraph
        (reverseStaticWeight (H.downWeight (impEdgeWeight H bPrime τMin τMax hI))) t u) v).toNat

/-- Helper: any subpath of a simple walk is simple. -/
private theorem isPath_of_comp_right {V : Type u} {G : Digraph V} {s u t : V}
    {p₁ : ArrowWalk G.AdjHom s u} {p₂ : ArrowWalk G.AdjHom u t}
    (hp : ArrowWalk.IsPath (ArrowWalk.comp p₁ p₂)) :
    ArrowWalk.IsPath p₂ := by
  rw [ArrowWalk.isPath_def] at hp ⊢
  rw [ArrowWalk.vertices_comp, List.nodup_append] at hp
  exact hp.2.1

/-- Helper: every suffix `p₂` of a prefix-optimal walk `p₁.comp p₂` is prefix-optimal from
`arrivalTime w p₁ tdep`. -/
private theorem isPrefixOptimal_of_comp_right {V : Type u} {G : Digraph V} {w : TDWeight G}
    {s x t : V} {tdep : ℤ} {p₁ : ArrowWalk G.AdjHom s x} {p₂ : ArrowWalk G.AdjHom x t}
    (hp : IsPrefixOptimal w tdep (ArrowWalk.comp p₁ p₂)) :
    IsPrefixOptimal w (arrivalTime w p₁ tdep) p₂ := by
  induction p₂ with
  | nil =>
    exact isPrefixOptimal_nil w (arrivalTime w p₁ tdep) x
  | @cons u v p₂' e ih =>
    have hcons : ArrowWalk.comp p₁ (ArrowWalk.cons p₂' e) =
        ArrowWalk.cons (ArrowWalk.comp p₁ p₂') e := rfl
    rw [isPrefixOptimal_cons_iff]
    have hp_prev : IsPrefixOptimal w tdep (ArrowWalk.comp p₁ p₂') :=
      ((isPrefixOptimal_cons_iff w tdep (ArrowWalk.comp p₁ p₂') e).1 (hcons ▸ hp)).1
    refine ⟨ih hp_prev, ?_⟩
    rw [tdArrival_eq, hp.suffix_travelTime_eq, addENat_coe]
    congr 1
    exact (arrivalTime_eq_add_travelTime w (ArrowWalk.cons p₂' e) (arrivalTime w p₁ tdep)).symm

/-- Helper: proves `IsLowerBoundAlongWalk` along `p` from a pointwise bound on every
prefix-suffix decomposition `p₁.comp p₂ = p`. -/
private theorem isLowerBoundAlongWalk_of_splits {V : Type u} {G : Digraph V} {w : TDWeight G}
    {π : TDPotential V} {s t : V} {tdep : ℤ} {p : ArrowWalk G.AdjHom s t}
    (hpoint : ∀ (x : V) (p₁ : ArrowWalk G.AdjHom s x) (p₂ : ArrowWalk G.AdjHom x t),
      ArrowWalk.comp p₁ p₂ = p → IsLowerBoundAt G w π t x (arrivalTime w p₁ tdep)) :
    IsLowerBoundAlongWalk G w π t tdep p := by
  suffices ∀ {x : V} (p₁ : ArrowWalk G.AdjHom s x) (p₂ : ArrowWalk G.AdjHom x t),
      ArrowWalk.comp p₁ p₂ = p → IsLowerBoundAlongWalk G w π t tdep p₁ from
    this p (ArrowWalk.nil (Q := G.AdjHom) t) rfl
  intro x p₁
  induction p₁ with
  | nil =>
    intro p₂ heq
    rw [isLowerBoundAlongWalk_nil_iff]
    simpa using hpoint s (ArrowWalk.nil (Q := G.AdjHom) s) p₂ heq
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
    exact ⟨ih _ heq_shift, hpoint v (ArrowWalk.cons p₁' e) p₂ heq⟩

private theorem astar_target_exact_of_simple_lowerBound {V : Type u} {G : Digraph V}
    {w : TDWeight G} (hw : IsFIFO G w) {π : TDPotential V} {s t : V} {tdep : ℤ}
    {popped : List V} {st st' : AStarState V}
    (htr : AStarTraceFrom G w π s tdep popped st) (hstep : AStarStep G w π st t st')
    (hlb : ∀ (p : ArrowWalk G.AdjHom s t), ArrowWalk.IsPath p → IsPrefixOptimal w tdep p →
      IsLowerBoundAlongWalk G w π t tdep p) :
    st.dist t = tdArrival G w s t tdep := by
  have hinv := astarInv_trace hw htr
  obtain ⟨dt, hdt, _⟩ := hstep.relax_spec
  cases hd : tdDist G w s t tdep with
  | top =>
    have hle := hinv.arrival_le t
    rw [tdArrival_eq, hd, addENat_top, hdt] at hle
    exact absurd (top_unique hle) WithTop.coe_ne_top
  | coe d =>
    obtain ⟨p, hpPath, hpOpt, _⟩ := exists_simple_prefixOptimal_walk hw hd
    exact astar_target_exact_of_lowerBound hw htr hstep p hpOpt (hlb p hpPath hpOpt)

/-- Helper: extracts the optimal arrival interval `[τMin u, τMax u]` at an intermediate vertex `u`
of a prefix-optimal walk `p = p₁.comp ((q₁.comp r).comp q₂)`. -/
private theorem prefix_subpath_arrival_in_interval {V : Type u} {G : Digraph V} {w : TDWeight G}
    {τMin τMax : V → ℤ} {s x u v t : V} {tdep : ℤ} {p : ArrowWalk G.AdjHom s t}
    (hpOpt : IsPrefixOptimal w tdep p)
    (hcover : ∀ (y : V) (a : ℤ),
      tdArrival G w s y tdep = (a : WithTop ℤ) → τMin y ≤ a ∧ a ≤ τMax y)
    {p₁ : ArrowWalk G.AdjHom s x} {p₂ : ArrowWalk G.AdjHom x t} (heq : ArrowWalk.comp p₁ p₂ = p)
    {q₁ : ArrowWalk G.AdjHom x u} {r : ArrowWalk G.AdjHom u v} {q₂ : ArrowWalk G.AdjHom v t}
    (hq : ArrowWalk.comp (ArrowWalk.comp q₁ r) q₂ = p₂) :
    τMin u ≤ arrivalTime w q₁ (arrivalTime w p₁ tdep) ∧
      arrivalTime w q₁ (arrivalTime w p₁ tdep) ≤ τMax u := by
  have hpref : ArrowWalk.comp (ArrowWalk.comp p₁ q₁) (ArrowWalk.comp r q₂) = p := by
    have hassoc1 := @Quiver.Path.comp_assoc V ⟨G.AdjHom⟩ _ _ _ _ p₁ q₁ (ArrowWalk.comp r q₂)
    have hassoc2 := @Quiver.Path.comp_assoc V ⟨G.AdjHom⟩ _ _ _ _ q₁ r q₂
    exact hassoc1.trans ((congrArg (ArrowWalk.comp p₁) (hassoc2.symm.trans hq)).trans heq)
  have hpOptSplit :
      IsPrefixOptimal w tdep (ArrowWalk.comp (ArrowWalk.comp p₁ q₁) (ArrowWalk.comp r q₂)) :=
    hpref ▸ hpOpt
  have hopt_u : tdArrival G w s u tdep =
      (arrivalTime w (ArrowWalk.comp p₁ q₁) tdep : WithTop ℤ) :=
    hpOptSplit.of_comp_left.arrivalTime_eq
  rw [arrivalTime_comp] at hopt_u
  exact hcover u _ hopt_u

/-- **IMP Lower-Bound Property along Prefix-Optimal Walks (§3.2, `main.tex:467-468`)**:
for any prefix-optimal simple walk `p` from `s` to `t` departing at `tdep`, if `bPrime` is a valid
time-dependent lower-bound CH customization for `w` and `[τMin u, τMax u]` encloses the optimal
arrival time of every reachable vertex `u`, then `impPotential` satisfies `IsLowerBoundAlongWalk`
at every vertex along `p`. -/
theorem impPotential_lowerBound_along_walk {V : Type u} [Fintype V] {G : Digraph V}
    {H : CCHTopology G} {w : TDWeight G} {bPrime : TDWeight H.aug}
    {τMin τMax : V → ℤ} {hI : ∀ u : V, τMin u ≤ τMax u} {s t : V} {tdep : ℤ}
    (hb : IsValidTDLowerCH H w bPrime)
    (hcover : ∀ (u : V) (a : ℤ),
      tdArrival G w s u tdep = (a : WithTop ℤ) → τMin u ≤ a ∧ a ≤ τMax u)
    {p : ArrowWalk G.AdjHom s t} (hpPath : ArrowWalk.IsPath p) (hpOpt : IsPrefixOptimal w tdep p) :
    IsLowerBoundAlongWalk G w (impPotential H bPrime τMin τMax hI t) t tdep p := by
  refine isLowerBoundAlongWalk_of_splits fun x p₁ p₂ heq ↦ ?_
  rw [isLowerBoundAt_iff, impPotential_eq_upDownDist]
  have hpPath₂ : ArrowWalk.IsPath p₂ := isPath_of_comp_right (heq.symm ▸ hpPath)
  have hpOpt' : IsPrefixOptimal w tdep (ArrowWalk.comp p₁ p₂) := heq ▸ hpOpt
  have hud : upDownDist H (impEdgeWeight H bPrime τMin τMax hI) x t ≤
      (travelTime w p₂ (arrivalTime w p₁ tdep) : ℕ∞) := by
    refine upDownDist_le_travelTime_of_simple hpPath₂ fun q₁ r q₂ h hq hr ↦ ?_
    obtain ⟨hlo_u, hhi_u⟩ := prefix_subpath_arrival_in_interval hpOpt hcover heq hq
    have h1 : impEdgeWeight H bPrime τMin τMax hI h ≤
        bPrime h (arrivalTime w q₁ (arrivalTime w p₁ tdep)) :=
      intervalMinFun_le (bPrime h) (hI _) hlo_u hhi_u
    have h2 : (bPrime h (arrivalTime w q₁ (arrivalTime w p₁ tdep)) : ℕ∞) ≤
        (travelTime w r (arrivalTime w q₁ (arrivalTime w p₁ tdep)) : ℕ∞) :=
      le_trans (hb h _) (tdDistLower_le_travelTime w r hr _)
    exact le_trans h1 (ENat.natCast_le_natCast.1 h2)
  have hfin : upDownDist H (impEdgeWeight H bPrime τMin τMax hI) x t ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hud
  rw [ENat.natCast_toNat hfin, hpOpt'.suffix_travelTime_eq]
  exact hud

/-- **End-to-End IMP A* Exactness Theorem (§3.2, `main.tex:466-469`)**:
when time-dependent A* guided by `impPotential` extracts the target `t`, its distance label equals
the exact optimal arrival time `tdArrival G w s t tdep`. -/
theorem impPotential_astar_exact {V : Type u} [Fintype V] {G : Digraph V} {H : CCHTopology G}
    {w : TDWeight G} (hw : IsFIFO G w) {bPrime : TDWeight H.aug}
    {τMin τMax : V → ℤ} {hI : ∀ u : V, τMin u ≤ τMax u} {s t : V} {tdep : ℤ}
    (hb : IsValidTDLowerCH H w bPrime)
    (hcover : ∀ (u : V) (a : ℤ),
      tdArrival G w s u tdep = (a : WithTop ℤ) → τMin u ≤ a ∧ a ≤ τMax u)
    {popped : List V} {st st' : AStarState V}
    (htr : AStarTraceFrom G w (impPotential H bPrime τMin τMax hI t) s tdep popped st)
    (hstep : AStarStep G w (impPotential H bPrime τMin τMax hI t) st t st') :
    st.dist t = tdArrival G w s t tdep :=
  astar_target_exact_of_simple_lowerBound hw htr hstep fun _ hpPath hpOpt ↦
    impPotential_lowerBound_along_walk hb hcover hpPath hpOpt

/-- IMP potential evaluated on the perfectly-customized reduced augmented graph $G^*$
(Appendix C.1, `main.tex:988-991`). -/
noncomputable def impReducedPotential {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (cMax : StaticWeight G) (bMinPlus : StaticWeight H.aug)
    (bPrime : TDWeight H.aug) (τMin τMax : V → ℤ)
    (hI : ∀ u : V, τMin u ≤ τMax u) (t : V) : TDPotential V :=
  staticPotential fun v ↦
    (reducedUpDownDist H (impReducedKeep H cMax bMinPlus)
      (impEdgeWeight H bPrime τMin τMax hI) v t).toNat

/-- **Reduced-Graph IMP A* Exactness Theorem (Appendix C.1, `main.tex:988-991`)**:
removing all edges `uv ∈ E⁺` with $\mathcal{D}_{c_{\max}}(u, v) < b^+_{\min}(uv)$ preserves the
lower-bound property of IMP along every prefix-optimal walk and exact A* target settlement. -/
theorem impReducedPotential_astar_exact {V : Type u} {G : Digraph V} {H : CCHTopology G}
    {w : TDWeight G} (hw : IsFIFO G w)
    {cMax : StaticWeight G} {bMinPlus : StaticWeight H.aug} {bPrime : TDWeight H.aug}
    {τMin τMax : V → ℤ} {hI : ∀ u : V, τMin u ≤ τMax u} {s t : V} {tdep : ℤ}
    (hcMax : ∀ ⦃u v : V⦄ (e : G.Adj u v) (τ : ℤ), w e τ ≤ cMax e)
    (hbMin : ∀ ⦃u v : V⦄ (h : H.aug.Adj u v) (τ : ℤ),
      (bMinPlus h : ℕ∞) ≤ tdDistLower G w H.rank u v τ)
    (hb : IsValidTDLowerCH H w bPrime)
    (hcover : ∀ (u : V) (a : ℤ),
      tdArrival G w s u tdep = (a : WithTop ℤ) → τMin u ≤ a ∧ a ≤ τMax u)
    {popped : List V} {st st' : AStarState V}
    (htr : AStarTraceFrom G w (impReducedPotential H cMax bMinPlus bPrime τMin τMax hI t)
      s tdep popped st)
    (hstep : AStarStep G w (impReducedPotential H cMax bMinPlus bPrime τMin τMax hI t)
      st t st') :
    st.dist t = tdArrival G w s t tdep := by
  refine astar_target_exact_of_simple_lowerBound hw htr hstep fun p hpPath hpOpt ↦ ?_
  have hupper : ∀ ⦃a b : V⦄ (_ : H.aug.Adj a b) (τ : ℤ),
      tdDist G w a b τ ≤ staticDist G cMax a b := fun a b _ τ ↦ by
    rw [← tdDist_staticToTD (τ := τ)]
    exact tdDist_mono_weight hw (fun _ _ e σ ↦ by rw [staticToTD_apply]; exact hcMax e σ) a b τ
  refine isLowerBoundAlongWalk_of_splits fun x p₁ p₂ heq ↦ ?_
  rw [isLowerBoundAt_iff]
  simp only [impReducedPotential, staticPotential_apply]
  have hpPath₂ : ArrowWalk.IsPath p₂ := isPath_of_comp_right (heq.symm ▸ hpPath)
  have hpOpt' : IsPrefixOptimal w tdep (ArrowWalk.comp p₁ p₂) := heq ▸ hpOpt
  have hpOpt₂ : IsPrefixOptimal w (arrivalTime w p₁ tdep) p₂ :=
    isPrefixOptimal_of_comp_right hpOpt'
  have hud : reducedUpDownDist H (impReducedKeep H cMax bMinPlus)
      (impEdgeWeight H bPrime τMin τMax hI) x t ≤
      (travelTime w p₂ (arrivalTime w p₁ tdep) : ℕ∞) := by
    refine reducedUpDownDist_le_travelTime_of_prefixOptimal hupper hbMin
      (fun _ _ _ h ↦ h) hpPath₂ hpOpt₂ fun q₁ r q₂ h hq hr ↦ ?_
    obtain ⟨hlo_u, hhi_u⟩ := prefix_subpath_arrival_in_interval hpOpt hcover heq hq
    have h1 : impEdgeWeight H bPrime τMin τMax hI h ≤
        bPrime h (arrivalTime w q₁ (arrivalTime w p₁ tdep)) :=
      intervalMinFun_le (bPrime h) (hI _) hlo_u hhi_u
    have h2 : (bPrime h (arrivalTime w q₁ (arrivalTime w p₁ tdep)) : ℕ∞) ≤
        (travelTime w r (arrivalTime w q₁ (arrivalTime w p₁ tdep)) : ℕ∞) :=
      le_trans (hb h _) (tdDistLower_le_travelTime w r hr _)
    exact le_trans h1 (ENat.natCast_le_natCast.1 h2)
  have hfin : reducedUpDownDist H (impReducedKeep H cMax bMinPlus)
      (impEdgeWeight H bPrime τMin τMax hI) x t ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hud
  rw [ENat.natCast_toNat hfin, hpOpt'.suffix_travelTime_eq]
  exact hud

/-! ### Counterexample: IMP Feasibility Failure Due to Bucketization (`main.tex:470`) -/

/-- **Counterexample: IMP Fails Feasibility (`main.tex:470`)**:
on the 3-vertex path `0 → 1 → 2` with FIFO weights `w(0→1) = 1`, `w(1→2, τ) = (10 - τ).toNat`,
exact CATCHUp shortcut `0 → 2` (`rank 1 = 0 < rank 0 = 1 < rank 2 = 2`), exact singleton arrival
intervals at `tdep = 1` (`τMin = τMax`), and bucket size `β = 2`, the bucketized IMP potential
gives `π(0, 1) = 9` and `π(1, 2) = 7`, violating feasibility on `0 → 1` at `τ = 1`
(`9 > 1 + 7 = 8`). -/
theorem counterexample_imp_not_feasible :
    ∃ (G : Digraph (Fin 3)) (H : CCHTopology G) (w : TDWeight G) (bLow : TDWeight H.aug)
      (τMin τMax : Fin 3 → ℤ) (hI : ∀ u, τMin u ≤ τMax u),
      IsFIFO G w ∧
      IsValidTDLowerCH H w bLow ∧
      (∀ ⦃u v : Fin 3⦄ (h : H.aug.Adj u v) (τ : ℤ),
        (bLow h τ : ℕ∞) = tdDistLower G w H.rank u v τ) ∧
      (∀ (u : Fin 3) (τ : ℤ), tdDist G w u 2 τ ≠ ⊤) ∧
      (∀ (u : Fin 3) (a : ℤ),
        tdArrival G w 0 u 1 = (a : WithTop ℤ) → τMin u ≤ a ∧ a ≤ τMax u) ∧
      let bPrime := bucketMinWeight bLow 2 (by decide)
      let π := impPotential H bPrime τMin τMax hI 2
      (∀ u : Fin 3, upDownDist H (impEdgeWeight H bPrime τMin τMax hI) u 2 ≠ ⊤) ∧
      ∃ (e : G.Adj 0 1), ¬ IsFeasibleAt w π e 1 := by
  let G : Digraph (Fin 3) := { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) }
  let augG : Digraph (Fin 3) :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) }
  let rankFn : Fin 3 → ℕ := fun v ↦
    if v = 1 then 0 else if v = 0 then 1 else 2
  let H : CCHTopology G :=
    { aug := augG
      rank := rankFn
      rank_injective := by
        intro a b h
        fin_cases a <;> fin_cases b <;> simp_all [rankFn]
      base_le := by
        intro u v h
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      triangle_closed := by
        intro a x b h1 h2 hxa hxb
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases h2 with ⟨h3, _⟩ | ⟨_, rfl⟩ | ⟨h3, _⟩
          · exact absurd h3 (by decide)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact absurd h3 (by decide)
        · change rankFn 2 < rankFn 1 at hxa
          simp [rankFn] at hxa
        · change rankFn 2 < rankFn 0 at hxa
          simp [rankFn] at hxa }
  let w : TDWeight G := fun u v _ τ ↦
    if u = 0 ∧ v = 1 then 1 else (10 - τ).toNat
  have hw : IsFIFO G w := by
    rw [isFIFO_iff]
    intro u v h
    rw [isFIFOFun_iff_monotone]
    intro τ₁ τ₂ hle
    dsimp only [w]
    split_ifs <;> omega
  let bLow : TDWeight H.aug := fun u v _ τ ↦
    if u = 0 ∧ v = 1 then 1
    else if u = 1 ∧ v = 2 then (10 - τ).toNat
    else 1 + (9 - τ).toNat
  have hb : IsValidTDLowerCH H w bLow := by
    rw [isValidTDLowerCH_iff]
    intro u v h τ
    rw [le_tdDistLower_iff]
    intro p _
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases p with
      | @cons a _ p' e =>
        rcases e.down with ⟨rfl, _⟩ | ⟨_, h2⟩
        · change ((1 : ℕ) : ℕ∞) ≤ (travelTime w (ArrowWalk.cons p' e) τ : ℕ∞)
          rw [travelTime_cons]
          exact ENat.natCast_le_natCast.2 (by simp [w])
        · exact absurd h2 (by decide)
    · cases p with
      | @cons a _ p' e =>
        rcases e.down with ⟨_, h2⟩ | ⟨rfl, _⟩
        · exact absurd h2 (by decide)
        · have hle : (10 - τ).toNat ≤ travelTime w (ArrowWalk.cons p' e) τ := by
            rw [travelTime_cons]
            dsimp only [w]
            split_ifs with h01
            · exact absurd h01.1 (by decide)
            · omega
          change (((10 - τ).toNat : ℕ) : ℕ∞) ≤ (travelTime w (ArrowWalk.cons p' e) τ : ℕ∞)
          exact ENat.natCast_le_natCast.2 hle
    · cases p with
      | @cons a _ p' e =>
        rcases e.down with ⟨_, h2⟩ | ⟨rfl, _⟩
        · exact absurd h2 (by decide)
        · cases p' with
          | @cons c _ p'' e' =>
            rcases e'.down with ⟨rfl, _⟩ | ⟨_, h2⟩
            · have hle : 1 + (9 - τ).toNat ≤
                  travelTime w (ArrowWalk.cons (ArrowWalk.cons p'' e') e) τ := by
                rw [travelTime_cons, travelTime_cons]
                simp only [w, and_self, ↓reduceIte,
                  show ¬ ((1 : Fin 3) = 0 ∧ (2 : Fin 3) = 1) by decide]
                omega
              change ((1 + (9 - τ).toNat : ℕ) : ℕ∞) ≤
                (travelTime w (ArrowWalk.cons (ArrowWalk.cons p'' e') e) τ : ℕ∞)
              exact ENat.natCast_le_natCast.2 hle
            · exact absurd h2 (by decide)
  have hb_exact : ∀ ⦃u v : Fin 3⦄ (h : H.aug.Adj u v) (τ : ℤ),
      (bLow h τ : ℕ∞) = tdDistLower G w H.rank u v τ := by
    intro u v h τ
    apply le_antisymm (hb h τ)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · let p : ArrowWalk G.AdjHom 0 1 :=
        ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) 0) ⟨Or.inl ⟨rfl, rfl⟩⟩
      have hp : HasLowerInternal H.rank 0 1 p := by
        rw [hasLowerInternal_iff]; intro x hx hx0 hx1
        have hv : ArrowWalk.vertices p = [0, 1] := rfl
        rw [hv] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> contradiction
      simpa [p, bLow, w] using tdDistLower_le_travelTime w p hp τ
    · let p : ArrowWalk G.AdjHom 1 2 :=
        ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) 1) ⟨Or.inr ⟨rfl, rfl⟩⟩
      have hp : HasLowerInternal H.rank 1 2 p := by
        rw [hasLowerInternal_iff]; intro x hx hx1 hx2
        have hv : ArrowWalk.vertices p = [1, 2] := rfl
        rw [hv] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> contradiction
      simpa [p, bLow, w] using tdDistLower_le_travelTime w p hp τ
    · let p : ArrowWalk G.AdjHom 0 2 := ArrowWalk.cons
        (ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) 0) ⟨Or.inl ⟨rfl, rfl⟩⟩) ⟨Or.inr ⟨rfl, rfl⟩⟩
      have hp : HasLowerInternal H.rank 0 2 p := by
        rw [hasLowerInternal_iff]; intro x hx hx0 hx2
        have hv : ArrowWalk.vertices p = [0, 1, 2] := rfl
        rw [hv] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact absurd rfl hx0
        · simp [H, rankFn]
        · exact absurd rfl hx2
      have htw : travelTime w p τ = 1 + (9 - τ).toNat := by
        rw [travelTime_cons, travelTime_cons, travelTime_nil]
        simp only [w, and_self, ↓reduceIte,
          show ¬ ((1 : Fin 3) = 0 ∧ (2 : Fin 3) = 1) by decide]
        omega
      simpa [htw, bLow] using tdDistLower_le_travelTime w p hp τ
  have htd_reach : ∀ (u : Fin 3) (τ : ℤ), tdDist G w u 2 τ ≠ ⊤ := by
    intro u τ
    rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2) with rfl | rfl | rfl
    · exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (tdDist_le_travelTime w (ArrowWalk.cons
        (ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) 0) ⟨Or.inl ⟨rfl, rfl⟩⟩)
        ⟨Or.inr ⟨rfl, rfl⟩⟩) τ)
    · exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (tdDist_le_travelTime w
        (ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) 1) ⟨Or.inr ⟨rfl, rfl⟩⟩) τ)
    · rw [tdDist_self]; exact ENat.zero_ne_top
  let τArr : Fin 3 → ℤ := fun u ↦ if u = 0 then 1 else if u = 1 then 2 else 10
  have hcover : ∀ (u : Fin 3) (a : ℤ),
      tdArrival G w 0 u 1 = (a : WithTop ℤ) → τArr u ≤ a ∧ a ≤ τArr u := by
    intro u a ha
    rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2) with rfl | rfl | rfl
    · rw [tdArrival_eq, tdDist_self] at ha
      change addENat 1 ((0 : ℕ) : ℕ∞) = ↑a at ha
      rw [addENat_coe, WithTop.coe_inj] at ha; dsimp only [τArr]; omega
    · have hd01 : tdDist G w 0 1 1 = 1 := by
        apply le_antisymm
        · let p : ArrowWalk G.AdjHom 0 1 :=
            ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) 0) ⟨Or.inl ⟨rfl, rfl⟩⟩
          simpa [p, w] using tdDist_le_travelTime w p 1
        · rw [le_tdDist_iff]; intro p; cases p with
          | @cons x _ p' e =>
            rcases e.down with ⟨rfl, _⟩ | ⟨_, h2⟩
            · change ((1 : ℕ) : ℕ∞) ≤ (travelTime w (ArrowWalk.cons p' e) 1 : ℕ∞)
              rw [travelTime_cons]; exact ENat.natCast_le_natCast.2 (by simp [w])
            · exact absurd h2 (by decide)
      rw [tdArrival_eq, hd01] at ha; change addENat 1 ((1 : ℕ) : ℕ∞) = ↑a at ha
      rw [addENat_coe, WithTop.coe_inj] at ha; dsimp only [τArr]; omega
    · have hd02 : tdDist G w 0 2 1 = 9 := by
        apply le_antisymm
        · let p : ArrowWalk G.AdjHom 0 2 := ArrowWalk.cons
            (ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) 0) ⟨Or.inl ⟨rfl, rfl⟩⟩)
            ⟨Or.inr ⟨rfl, rfl⟩⟩
          simpa [p, w] using tdDist_le_travelTime w p 1
        · rw [le_tdDist_iff]; intro p; cases p with
          | @cons x _ p' e =>
            rcases e.down with ⟨_, h2⟩ | ⟨rfl, _⟩
            · exact absurd h2 (by decide)
            · cases p' with
              | @cons y _ p'' e' =>
                rcases e'.down with ⟨rfl, _⟩ | ⟨_, h2⟩
                · have hle : 9 ≤ travelTime w (ArrowWalk.cons (ArrowWalk.cons p'' e') e) 1 := by
                    rw [travelTime_cons, travelTime_cons]
                    simp only [w, and_self, ↓reduceIte,
                      show ¬ ((1 : Fin 3) = 0 ∧ (2 : Fin 3) = 1) by decide]; omega
                  change ((9 : ℕ) : ℕ∞) ≤
                    (travelTime w (ArrowWalk.cons (ArrowWalk.cons p'' e') e) 1 : ℕ∞)
                  exact ENat.natCast_le_natCast.2 hle
                · exact absurd h2 (by decide)
      rw [tdArrival_eq, hd02] at ha; change addENat 1 ((9 : ℕ) : ℕ∞) = ↑a at ha
      rw [addENat_coe, WithTop.coe_inj] at ha; dsimp only [τArr]; omega
  let bPrime := bucketMinWeight bLow 2 (by decide)
  let wImp := impEdgeWeight H bPrime τArr τArr (fun _ ↦ le_rfl)
  have h02_val : wImp (Or.inr (Or.inr ⟨rfl, rfl⟩) : H.aug.Adj 0 2) = 9 := by
    have hbp : bPrime (Or.inr (Or.inr ⟨rfl, rfl⟩) : H.aug.Adj 0 2) 1 = 9 := by
      apply le_antisymm
      · exact bucketMinFun_le (bLow (Or.inr (Or.inr ⟨rfl, rfl⟩) : H.aug.Adj 0 2)) (β := 2)
          (by decide) 1
      · refine le_bucketMinFun_iff.2 fun σ h1 h2 ↦ ?_
        have hs : bucketStart 2 1 = 0 := by decide
        rw [hs] at h1 h2; dsimp only [bLow]; split_ifs <;> omega
    apply le_antisymm
    · exact (intervalMinFun_le _ le_rfl (le_refl 1) (le_refl 1)).trans_eq hbp
    · exact le_intervalMinFun_iff.2 fun τ h1 h2 ↦ by
        have ht : τ = 1 := by dsimp only [τArr] at h1 h2; omega
        rw [ht, hbp]
  have h12_val : wImp (Or.inr (Or.inl ⟨rfl, rfl⟩) : H.aug.Adj 1 2) = 7 := by
    have hbp : bPrime (Or.inr (Or.inl ⟨rfl, rfl⟩) : H.aug.Adj 1 2) 2 = 7 := by
      apply le_antisymm
      · have hs : bucketStart 2 2 = 2 := by decide
        have hle := bucketMinFun_le_of_mem
          (bLow (Or.inr (Or.inl ⟨rfl, rfl⟩) : H.aug.Adj 1 2)) (β := 2) (by decide) (τ := 2)
          (σ := 3) (by rw [hs]; omega) (by rw [hs]; omega)
        exact hle.trans_eq (by simp [bLow])
      · refine le_bucketMinFun_iff.2 fun σ h1 h2 ↦ ?_
        have hs : bucketStart 2 2 = 2 := by decide
        rw [hs] at h1 h2; dsimp only [bLow]; split_ifs <;> omega
    apply le_antisymm
    · exact (intervalMinFun_le _ le_rfl (le_refl 2) (le_refl 2)).trans_eq hbp
    · exact le_intervalMinFun_iff.2 fun τ h1 h2 ↦ by
        have ht : τ = 2 := by dsimp only [τArr] at h1 h2; omega
        rw [ht, hbp]
  have hdn_none : ∀ u : Fin 3, u ≠ 2 → staticDist H.downGraph (H.downWeight wImp) u 2 = ⊤ := by
    intro u hu; rw [eq_top_iff, le_staticDist_iff]; intro p; cases p with
    | nil => exact absurd rfl hu
    | @cons x _ p' e =>
      have hgt : H.rank 2 < H.rank x := e.down.2; fin_cases x <;> simp [H, rankFn] at hgt
  have hud0 : upDownDist H wImp 0 2 = 9 := by
    apply le_antisymm
    · have hup02 : H.upGraph.Adj 0 2 := ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), by decide⟩
      let pUp : ArrowWalk H.upGraph.AdjHom 0 2 :=
        ArrowWalk.cons (ArrowWalk.nil (Q := H.upGraph.AdjHom) 0) ⟨hup02⟩
      simpa [pUp, H.upWeight_apply, h02_val] using
        upDownDist_le_add H wImp pUp (ArrowWalk.nil (Q := H.downGraph.AdjHom) 2)
    · rw [le_upDownDist_iff]; intro peak; by_cases hp2 : peak = 2
      · subst hp2; rw [staticDist_self, add_zero, le_staticDist_iff]; intro p; cases p with
        | @cons x _ p' e =>
          rcases e.down.1 with ⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact absurd h2 (by decide)
          · cases p' with
            | @cons y _ p'' e' =>
              have hlt : H.rank y < H.rank 1 := e'.down.2; fin_cases y <;> simp [H, rankFn] at hlt
          · change ((9 : ℕ) : ℕ∞) ≤ (staticWalkWeight (H.upWeight wImp) (ArrowWalk.cons p' e) : ℕ∞)
            rw [staticWalkWeight_cons, H.upWeight_apply, h02_val]
            exact ENat.natCast_le_natCast.2 (by omega)
      · rw [hdn_none peak hp2, add_top]; exact le_top
  have hud1_le : upDownDist H wImp 1 2 ≤ 7 := by
    have hup12 : H.upGraph.Adj 1 2 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), by decide⟩
    let pUp : ArrowWalk H.upGraph.AdjHom 1 2 :=
      ArrowWalk.cons (ArrowWalk.nil (Q := H.upGraph.AdjHom) 1) ⟨hup12⟩
    simpa [pUp, H.upWeight_apply, h12_val] using
      upDownDist_le_add H wImp pUp (ArrowWalk.nil (Q := H.downGraph.AdjHom) 2)
  have hud_reach : ∀ u : Fin 3, upDownDist H wImp u 2 ≠ ⊤ := by
    intro u
    rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2) with rfl | rfl | rfl
    · rw [hud0]; exact ENat.natCast_ne_top 9
    · exact ne_top_of_le_ne_top (ENat.natCast_ne_top 7) hud1_le
    · have h22 : upDownDist H wImp 2 2 ≤ ((0 : ℕ) : ℕ∞) := by
        simpa using upDownDist_le_add H wImp
          (ArrowWalk.nil (Q := H.upGraph.AdjHom) 2) (ArrowWalk.nil (Q := H.downGraph.AdjHom) 2)
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top 0) h22
  refine ⟨G, H, w, bLow, τArr, τArr, fun _ ↦ le_rfl, hw, hb, hb_exact, htd_reach, hcover,
    hud_reach, Or.inl ⟨rfl, rfl⟩, ?_⟩
  rw [isFeasibleAt_iff, impPotential_eq_upDownDist, impPotential_eq_upDownDist]
  change ¬ (((upDownDist H wImp 0 2).toNat : ℤ) ≤
    (w (Or.inl ⟨rfl, rfl⟩) 1 : ℤ) + ((upDownDist H wImp 1 2).toNat : ℤ))
  have h1_le : (upDownDist H wImp 1 2).toNat ≤ 7 := by
    have hfin : upDownDist H wImp 1 2 ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top 7) hud1_le
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hfin]; exact hud1_le
  rw [hud0]; have hw01 : w (Or.inl ⟨rfl, rfl⟩ : G.Adj 0 1) 1 = 1 := rfl; rw [hw01]
  change ¬ (((9 : ℕ) : ℤ) ≤ (1 : ℤ) + ((upDownDist H wImp 1 2).toNat : ℤ)); omega

/-! ### Section 3.3: Compression and Early-Stopping Resumable Comparisons (`main.tex:473-495`) -/

/-- Pairwise merged static weight function $l_{1 \cup 2}(e) := \min(l_1(e), l_2(e))$
(`main.tex:479`). -/
def mergeStaticWeights {V : Type u} {G : Digraph V} (w₁ w₂ : StaticWeight G) : StaticWeight G :=
  fun _ _ h ↦ min (w₁ h) (w₂ h)

/-- `mergeStaticWeights` is `≤` the left weight function. -/
theorem mergeStaticWeights_le_left {V : Type u} {G : Digraph V} (w₁ w₂ : StaticWeight G)
    {u v : V} (h : G.Adj u v) :
    mergeStaticWeights w₁ w₂ h ≤ w₁ h :=
  min_le_left _ _

/-- `mergeStaticWeights` is `≤` the right weight function. -/
theorem mergeStaticWeights_le_right {V : Type u} {G : Digraph V} (w₁ w₂ : StaticWeight G)
    {u v : V} (h : G.Adj u v) :
    mergeStaticWeights w₁ w₂ h ≤ w₂ h :=
  min_le_right _ _

/-- Pairwise merging of customized weights only decreases `upDownDist`, preserving lower bounds for
both merged intervals/buckets (`main.tex:478-481`). -/
theorem upDownDist_merge_le_min {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (w₁ w₂ : StaticWeight H.aug) (s t : V) :
    upDownDist H (mergeStaticWeights w₁ w₂) s t ≤
      min (upDownDist H w₁ s t) (upDownDist H w₂ s t) :=
  le_min (upDownDist_mono_weight H (fun _ _ h ↦ mergeStaticWeights_le_left w₁ w₂ h) s t)
    (upDownDist_mono_weight H (fun _ _ h ↦ mergeStaticWeights_le_right w₁ w₂ h) s t)

/-- Indirection-table compressed weight family (`main.tex:482-484`): given a family of static
weights `W : ι → StaticWeight G` and a surjective cluster map `cluster : ι → κ`, each merged
weight function `c : κ` assigns to edge `h` the minimum weight across all `i` mapped to `c`. -/
def compressedWeightFamily {V : Type u} {G : Digraph V} {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (W : ι → StaticWeight G) (cluster : ι → κ) (hsurj : Function.Surjective cluster) :
    κ → StaticWeight G :=
  fun c _ _ h ↦
    (Finset.univ.filter fun i : ι ↦ cluster i = c).inf'
      (by obtain ⟨i, hi⟩ := hsurj c; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩)
      (fun i ↦ W i h)

/-- Every compressed weight function is pointwise `≤` every constituent weight function
(`main.tex:484`). -/
theorem compressedWeightFamily_le {V : Type u} {G : Digraph V} {ι κ : Type*}
    [Fintype ι] [DecidableEq κ] (W : ι → StaticWeight G) (cluster : ι → κ)
    (hsurj : Function.Surjective cluster) (i : ι) {u v : V} (h : G.Adj u v) :
    compressedWeightFamily W cluster hsurj (cluster i) h ≤ W i h := by
  unfold compressedWeightFamily
  exact Finset.inf'_le (s := Finset.univ.filter fun j : ι ↦ cluster j = cluster i)
    (fun j ↦ W j h) (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩)

/-- **Compressed MMP Soundness (§3.3, `main.tex:478-484`)**:
compressing customized MMP weights `lPlus : ι → StaticWeight H.aug` via indirection `cluster`
produces a Strong-FIFO potential `≤ mmpPotential H (lPlus i) t` that still guarantees exact A*
target settlement on every query covered by interval `i` (no reachability assumption needed). -/
theorem compressedMMP_astar_exact {V : Type u} [Fintype V] {G : Digraph V} {H : CCHTopology G}
    {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {w : TDWeight G} (hw : IsFIFO G w)
    {lPlus : ι → StaticWeight H.aug} {cluster : ι → κ} (hsurj : Function.Surjective cluster)
    {i : ι} {l : StaticWeight G} {s t : V} {tdep τ' τ'' : ℤ}
    (hch : IsValidStaticCH H l (lPlus i))
    (hle : ∀ ⦃u v : V⦄ (e : G.Adj u v) (σ : ℤ), τ' ≤ σ → σ ≤ τ'' → l e ≤ w e σ)
    (hlo : τ' ≤ tdep) (hhi : tdArrival G w s t tdep ≤ (τ'' : WithTop ℤ))
    {popped : List V} {st st' : AStarState V}
    (htr : AStarTraceFrom G w
      (mmpPotential H (compressedWeightFamily lPlus cluster hsurj (cluster i)) t)
      s tdep popped st)
    (hstep : AStarStep G w
      (mmpPotential H (compressedWeightFamily lPlus cluster hsurj (cluster i)) t) st t st') :
    st.dist t = tdArrival G w s t tdep := by
  let wComp := compressedWeightFamily lPlus cluster hsurj (cluster i)
  have hpi_le : ∀ (v : V) (σ : ℤ), upDownDist H (lPlus i) v t ≠ ⊤ →
      mmpPotential H wComp t v σ ≤ mmpPotential H (lPlus i) t v σ := by
    intro v σ hfin_i
    rw [mmpPotential_eq_upDownDist, mmpPotential_eq_upDownDist]
    have hud_le := upDownDist_mono_weight H
      (fun _ _ h ↦ compressedWeightFamily_le lPlus cluster hsurj i h) v t
    exact ENat.toNat_le_toNat hud_le hfin_i
  cases hd : tdDist G w s t tdep with
  | top =>
    rw [tdArrival_eq, hd, addENat_top] at hhi
    exact absurd (top_unique hhi) WithTop.coe_ne_top
  | coe d =>
    obtain ⟨p, _, hpOpt, _⟩ := exists_simple_prefixOptimal_walk hw hd
    have hp_le : arrivalTime w p tdep ≤ τ'' := by
      rw [hpOpt.arrivalTime_eq, WithTop.coe_le_coe] at hhi
      exact hhi
    have hlb : IsLowerBoundAlongWalk G w (mmpPotential H wComp t) t tdep p := by
      refine isLowerBoundAlongWalk_of_splits fun x p₁ p₂ heq ↦ ?_
      rw [isLowerBoundAt_iff]
      have hpOpt' : IsPrefixOptimal w tdep (ArrowWalk.comp p₁ p₂) := heq ▸ hpOpt
      have h2 := mmpPotential_le_travelTime hch hle p₂
        (le_trans hlo (le_arrivalTime w p₁ tdep))
        (by rw [← arrivalTime_comp, heq]; exact hp_le)
      have hfin_x : upDownDist H (lPlus i) x t ≠ ⊤ := by
        rw [upDownDist_eq_staticDist hch]
        have hle_x : staticDist G l x t ≤ (travelTime w p₂ (arrivalTime w p₁ tdep) : ℕ∞) := by
          have hwalk : ∀ {a b : V} (q : ArrowWalk G.AdjHom a b) (σ : ℤ),
              τ' ≤ σ → arrivalTime w q σ ≤ τ'' → staticWalkWeight l q ≤ travelTime w q σ := by
            intro a b q σ hq1 hq2
            induction q with
            | nil => simp
            | @cons y₁ y₂ q' e ih =>
              have hσy' : arrivalTime w q' σ ≤ τ'' := by
                rw [arrivalTime_cons, arrivalEdge_eq] at hq2; omega
              have hq' := ih hσy'
              have hσy : τ' ≤ arrivalTime w q' σ := le_trans hq1 (le_arrivalTime w q' σ)
              have hedge := hle e.down (arrivalTime w q' σ) hσy hσy'
              rw [staticWalkWeight_cons, travelTime_cons, ← arrivalTime_eq_add_travelTime]
              omega
          exact le_trans (staticDist_le_walkWeight l p₂)
            (ENat.natCast_le_natCast.2
              (hwalk p₂ _ (le_trans hlo (le_arrivalTime w p₁ tdep))
                (by rw [← arrivalTime_comp, heq]; exact hp_le)))
        exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle_x
      have h1 := hpi_le x (arrivalTime w p₁ tdep) hfin_x
      rw [hpOpt'.suffix_travelTime_eq]
      exact ENat.natCast_le_natCast.2 (le_trans h1 h2)
    exact astar_target_exact_of_lowerBound hw htr hstep p hpOpt hlb

/-- **Compressed IMP Soundness (§3.3, `main.tex:480-484`)**:
replacing bucketized time-dependent weights `bPrime` with any pointwise lower-bound compressed
weight `bComp ≤ bPrime` preserves `IsValidTDLowerCH`, yields `impPotential bComp ≤ impPotential
bPrime`, and guarantees exact A* target settlement. -/
theorem compressedIMP_astar_exact {V : Type u} [Fintype V] {G : Digraph V} {H : CCHTopology G}
    {w : TDWeight G} (hw : IsFIFO G w) {bPrime bComp : TDWeight H.aug}
    {τMin τMax : V → ℤ} {hI : ∀ u : V, τMin u ≤ τMax u} {s t : V} {tdep : ℤ}
    (hb : IsValidTDLowerCH H w bPrime)
    (hcomp : ∀ ⦃u v : V⦄ (h : H.aug.Adj u v) (τ : ℤ), bComp h τ ≤ bPrime h τ)
    (hcover : ∀ (u : V) (a : ℤ),
      tdArrival G w s u tdep = (a : WithTop ℤ) → τMin u ≤ a ∧ a ≤ τMax u)
    {popped : List V} {st st' : AStarState V}
    (htr : AStarTraceFrom G w (impPotential H bComp τMin τMax hI t) s tdep popped st)
    (hstep : AStarStep G w (impPotential H bComp τMin τMax hI t) st t st') :
    st.dist t = tdArrival G w s t tdep := by
  have hbComp : IsValidTDLowerCH H w bComp := fun _ _ h τ ↦
    le_trans (ENat.natCast_le_natCast.2 (hcomp h τ)) (hb h τ)
  exact impPotential_astar_exact hw hbComp hcover htr hstep

/-- Squared difference $(f(e) - g(e))^2$ on a single edge `j : Fin m` (`main.tex:487`). -/
def sqDiffTerm {m : ℕ} (f g : Fin m → ℕ) (j : Fin m) : ℕ :=
  ((f j : ℤ) - (g j : ℤ)).natAbs ^ 2

/-- Partial sum of squared edge-weight differences over edges `j < k` (`main.tex:488-490`). -/
def sqDiffPartialSum {m : ℕ} (f g : Fin m → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), sqDiffTerm f g j

/-- Full sum of squared edge-weight differences across all `m` edges (`main.tex:487`). -/
def sqDiffFullSum {m : ℕ} (f g : Fin m → ℕ) : ℕ :=
  ∑ j : Fin m, sqDiffTerm f g j

/-- `sqDiffPartialSum` starts at `0`. -/
theorem sqDiffPartialSum_zero {m : ℕ} (f g : Fin m → ℕ) :
    sqDiffPartialSum f g 0 = 0 := by
  simp [sqDiffPartialSum]

/-- Once `m ≤ k`, `sqDiffPartialSum` equals `sqDiffFullSum`. -/
theorem sqDiffPartialSum_eq_full {m : ℕ} (f g : Fin m → ℕ) {k : ℕ} (hk : m ≤ k) :
    sqDiffPartialSum f g k = sqDiffFullSum f g := by
  unfold sqDiffPartialSum sqDiffFullSum
  congr 1
  ext j
  simp [lt_of_lt_of_le j.2 hk]

/-- `sqDiffPartialSum` is monotonically non-decreasing in the prefix length `k`. -/
theorem sqDiffPartialSum_mono {m : ℕ} (f g : Fin m → ℕ) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    sqDiffPartialSum f g k₁ ≤ sqDiffPartialSum f g k₂ := by
  unfold sqDiffPartialSum
  refine Finset.sum_le_sum_of_subset ?_
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  omega

/-- Every partial sum lower-bounds the full squared-difference sum. -/
theorem sqDiffPartialSum_le_full {m : ℕ} (f g : Fin m → ℕ) (k : ℕ) :
    sqDiffPartialSum f g k ≤ sqDiffFullSum f g := by
  unfold sqDiffPartialSum sqDiffFullSum
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- **Early-Stopping Soundness (§3.3, `main.tex:488`)**:
if the partial squared-difference sum up to edge `k` already exceeds `ΔMin`, then the full
squared-difference sum also exceeds `ΔMin`, so stopping the comparison early never discards an
optimal merge candidate. -/
theorem sqDiffPartialSum_early_stop_sound {m : ℕ} (f g : Fin m → ℕ) {k ΔMin : ℕ}
    (h : ΔMin < sqDiffPartialSum f g k) :
    ΔMin < sqDiffFullSum f g :=
  lt_of_lt_of_le h (sqDiffPartialSum_le_full f g k)

/-- **Resumable Comparison Exactness (§3.3, `main.tex:489-490`)**:
resuming from a stored partial sum `sqDiffPartialSum f g k₁` at edge index `k₁` and adding
squared differences for `k₁ ≤ j < k₂` reproduces `sqDiffPartialSum f g k₂` identically. -/
theorem sqDiffPartialSum_resume_eq {m : ℕ} (f g : Fin m → ℕ) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    sqDiffPartialSum f g k₂ =
      sqDiffPartialSum f g k₁ +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k₁ ≤ j.1 ∧ j.1 < k₂), sqDiffTerm f g j := by
  unfold sqDiffPartialSum
  have hunion : Finset.univ.filter (fun j : Fin m ↦ j.1 < k₂) =
      Finset.univ.filter (fun j : Fin m ↦ j.1 < k₁) ∪
        Finset.univ.filter (fun j : Fin m ↦ k₁ ≤ j.1 ∧ j.1 < k₂) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin m ↦ j.1 < k₁))
      (Finset.univ.filter (fun j : Fin m ↦ k₁ ≤ j.1 ∧ j.1 < k₂)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [hunion, Finset.sum_union hdisj]

/-! ### Appendix C.2: IMP Evaluation-Time Tightening (`main.tex:1010-1018`) -/

/-- Split up-down distance in `H` using `wUp` on $G^\uparrow$ and `wDown` on $G^\downarrow$,
matching IMP evaluation-time tightening where only the upward Lazy RPHAST DFS is tightened after
an untightened backward Dijkstra pass (`main.tex:451-458, 1010-1018`). -/
noncomputable def splitUpDownDist {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (wUp wDown : StaticWeight H.aug) (s t : V) : ℕ∞ :=
  ⨅ peak : V, staticDist H.upGraph (H.upWeight wUp) s peak +
    staticDist H.downGraph (H.downWeight wDown) peak t

/-- Unfolding equation for `splitUpDownDist`. -/
theorem splitUpDownDist_eq {V : Type u} {G : Digraph V} {H : CCHTopology G}
    (wUp wDown : StaticWeight H.aug) (s t : V) :
    splitUpDownDist H wUp wDown s t =
      ⨅ peak : V, staticDist H.upGraph (H.upWeight wUp) s peak +
        staticDist H.downGraph (H.downWeight wDown) peak t := by
  rw [splitUpDownDist]

private theorem staticDist_eq_top_of_eq_top {V : Type u} {G : Digraph V}
    {w₁ w₂ : StaticWeight G} {s t : V} (h : staticDist G w₂ s t = ⊤) :
    staticDist G w₁ s t = ⊤ := by
  have hempty : IsEmpty (ArrowWalk G.AdjHom s t) := by
    by_contra hne; obtain ⟨p⟩ := not_isEmpty_iff.1 hne
    exact absurd (top_le_iff.1 (h ▸ staticDist_le_walkWeight _ p)) (ENat.natCast_ne_top _)
  exact eq_top_iff.2 (le_staticDist_iff.2 fun p ↦ hempty.elim p)

private theorem splitUpDownDist_mono_weight {V : Type u} {G : Digraph V} (H : CCHTopology G)
    {wUp₁ wUp₂ wDown₁ wDown₂ : StaticWeight H.aug}
    (hup : ∀ ⦃u v : V⦄ (h : H.aug.Adj u v), wUp₁ h ≤ wUp₂ h)
    (hdn : ∀ ⦃u v : V⦄ (h : H.aug.Adj u v), wDown₁ h ≤ wDown₂ h) (s t : V) :
    splitUpDownDist H wUp₁ wDown₁ s t ≤ splitUpDownDist H wUp₂ wDown₂ s t := by
  refine le_iInf fun peak ↦ le_trans (iInf_le _ peak) (add_le_add ?_ ?_)
  · exact staticDist_mono_weight (G := H.upGraph)
      (fun _ _ h ↦ by simp only [H.upWeight_apply]; exact hup h.1) s peak
  · exact staticDist_mono_weight (G := H.downGraph)
      (fun _ _ h ↦ by simp only [H.downWeight_apply]; exact hdn h.1) peak t

private theorem splitUpDownDist_eq_top_of_eq_top {V : Type u} {G : Digraph V} (H : CCHTopology G)
    {wUp₁ wUp₂ wDown₁ wDown₂ : StaticWeight H.aug} {s t : V}
    (h : splitUpDownDist H wUp₂ wDown₂ s t = ⊤) :
    splitUpDownDist H wUp₁ wDown₁ s t = ⊤ := by
  dsimp only [splitUpDownDist] at h ⊢; rw [eq_top_iff, le_iInf_iff]; intro peak
  have hp : staticDist H.upGraph (H.upWeight wUp₂) s peak +
      staticDist H.downGraph (H.downWeight wDown₂) peak t = ⊤ :=
    top_le_iff.1 (le_trans (le_of_eq h.symm) (iInf_le _ peak))
  rcases WithTop.add_eq_top.1 hp with hup | hdn
  · rw [staticDist_eq_top_of_eq_top hup, top_add]
  · rw [staticDist_eq_top_of_eq_top hdn, add_top]

/-- When `wUp = wDown`, `splitUpDownDist` reduces to `upDownDist`. -/
theorem splitUpDownDist_self {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (w : StaticWeight H.aug) (s t : V) :
    splitUpDownDist H w w s t = upDownDist H w s t :=
  le_antisymm ((le_upDownDist_iff (H := H)).2 fun peak ↦ iInf_le _ peak)
    (le_iInf fun peak ↦ (le_upDownDist_iff (H := H)).1 le_rfl peak)

/-- `splitUpDownDist H wUp wDown` equals `upDownDist` for the combined edge weight using `wUp` on
upward edges ($u \prec v$) and `wDown` on downward edges ($v \prec u$). -/
theorem splitUpDownDist_eq_upDownDist {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (wUp wDown : StaticWeight H.aug) (s t : V) :
    splitUpDownDist H wUp wDown s t =
      upDownDist H (fun u v h ↦ if H.rank u < H.rank v then wUp h else wDown h) s t := by
  have hup : H.upWeight wUp =
      H.upWeight (fun u v h ↦ if H.rank u < H.rank v then wUp h else wDown h) := by
    funext u v h; simp [h.2]
  have hdn : H.downWeight wDown =
      H.downWeight (fun u v h ↦ if H.rank u < H.rank v then wUp h else wDown h) := by
    funext u v h; simp [not_lt_of_gt h.2]
  rw [← splitUpDownDist_self, splitUpDownDist, splitUpDownDist, hup, hdn]

/-- Effective IMP edge weight tightened at query evaluation time `τ` (`main.tex:1014`):
evaluates `bPrime` over `[min (max (τMin u) τ) (τMax u), τMax u]` (which equals
`[max (τMin u) τ, τMax u]` whenever `τ ≤ τMax u`). -/
def impTightenedEdgeWeight {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (bPrime : TDWeight H.aug) (τMin τMax : V → ℤ) (τ : ℤ) : StaticWeight H.aug :=
  fun u _ h ↦ intervalMinFun (bPrime h) (min (max (τMin u) τ) (τMax u)) (τMax u) (min_le_right _ _)

/-- Evaluation equation for `impTightenedEdgeWeight`. -/
theorem impTightenedEdgeWeight_apply {V : Type u} {G : Digraph V} {H : CCHTopology G}
    (bPrime : TDWeight H.aug) (τMin τMax : V → ℤ) (τ : ℤ) {u v : V} (h : H.aug.Adj u v) :
    impTightenedEdgeWeight H bPrime τMin τMax τ h =
      intervalMinFun (bPrime h) (min (max (τMin u) τ) (τMax u)) (τMax u) (min_le_right _ _) := by
  rw [impTightenedEdgeWeight]

/-- **IMP Potential with Evaluation-Time Tightening (Appendix C.2, `main.tex:1010-1018`)**:
uses the untightened backward Dijkstra pass (`impEdgeWeight`) on `H.revDownGraph` and tightens
only the upward Lazy RPHAST DFS (`impTightenedEdgeWeight`) with evaluation time `τ` passed
unmodified to recursive upward calls. -/
noncomputable def impTightenedPotential {V : Type u} [Fintype V] {G : Digraph V}
    (H : CCHTopology G) (bPrime : TDWeight H.aug) (τMin τMax : V → ℤ)
    (hI : ∀ u : V, τMin u ≤ τMax u) (t : V) :
    TDPotential V :=
  fun v τ ↦
    (lazyRPHAST H (impTightenedEdgeWeight H bPrime τMin τMax τ)
      (fun u ↦ staticDist H.revDownGraph
        (reverseStaticWeight (H.downWeight (impEdgeWeight H bPrime τMin τMax hI))) t u)
      v).toNat

/-- `impTightenedPotential` equals the `splitUpDownDist` combining tightened upward weights and
untightened downward weights. -/
theorem impTightenedPotential_eq_splitUpDownDist {V : Type u} [Fintype V] {G : Digraph V}
    (H : CCHTopology G) (bPrime : TDWeight H.aug) (τMin τMax : V → ℤ)
    (hI : ∀ u : V, τMin u ≤ τMax u) (t v : V) (τ : ℤ) :
    impTightenedPotential H bPrime τMin τMax hI t v τ =
      (splitUpDownDist H (impTightenedEdgeWeight H bPrime τMin τMax τ)
        (impEdgeWeight H bPrime τMin τMax hI) v t).toNat := by
  dsimp only [impTightenedPotential, splitUpDownDist]
  have hrev : (fun u ↦ staticDist H.revDownGraph
      (reverseStaticWeight (H.downWeight (impEdgeWeight H bPrime τMin τMax hI))) t u) =
      (fun u ↦ staticDist H.downGraph
        (H.downWeight (impEdgeWeight H bPrime τMin τMax hI)) u t) :=
    funext fun u ↦ staticDist_reverse H.downGraph _ u t
  rw [hrev, lazyRPHAST_eq_iInf_up]

/-- `impTightenedPotential` equals `(upDownDist H wEff v t).toNat`, where `wEff` applies
`impTightenedEdgeWeight` to upward edges ($u \prec v$) and untightened `impEdgeWeight` to
downward edges ($v \prec u$). -/
theorem impTightenedPotential_eq_upDownDist {V : Type u} [Fintype V] {G : Digraph V}
    (H : CCHTopology G) (bPrime : TDWeight H.aug) (τMin τMax : V → ℤ)
    (hI : ∀ u : V, τMin u ≤ τMax u) (t v : V) (τ : ℤ) :
    impTightenedPotential H bPrime τMin τMax hI t v τ =
      (upDownDist H
        (fun u v h ↦ if H.rank u < H.rank v
          then impTightenedEdgeWeight H bPrime τMin τMax τ h
          else impEdgeWeight H bPrime τMin τMax hI h)
        v t).toNat := by
  rw [impTightenedPotential_eq_splitUpDownDist, splitUpDownDist_eq_upDownDist H]

/-- `impTightenedEdgeWeight` is monotonically non-decreasing in `τ`. -/
theorem impTightenedEdgeWeight_mono {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (bPrime : TDWeight H.aug) (τMin τMax : V → ℤ) {τ₁ τ₂ : ℤ} (hle : τ₁ ≤ τ₂)
    {u v : V} (h : H.aug.Adj u v) :
    impTightenedEdgeWeight H bPrime τMin τMax τ₁ h ≤
      impTightenedEdgeWeight H bPrime τMin τMax τ₂ h :=
  intervalMinFun_anti (bPrime (h : H.aug.Adj u v)) (min_le_right _ _) (min_le_right _ _)
    (min_le_min_right _ (max_le_max_left _ hle)) le_rfl

/-- `impTightenedEdgeWeight` is always `≥ impEdgeWeight` (tighter lower bounds,
`main.tex:1013-1014`). -/
theorem impEdgeWeight_le_impTightenedEdgeWeight {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (bPrime : TDWeight H.aug) (τMin τMax : V → ℤ) (hI : ∀ u, τMin u ≤ τMax u) (τ : ℤ)
    {u v : V} (h : H.aug.Adj u v) :
    impEdgeWeight H bPrime τMin τMax hI h ≤ impTightenedEdgeWeight H bPrime τMin τMax τ h :=
  intervalMinFun_anti (bPrime (h : H.aug.Adj u v)) (hI u) (min_le_right _ _)
    (le_min (le_max_left _ _) (hI u)) le_rfl

/-- **IMP Evaluation-Time Tightening Improves Estimates (`main.tex:1013-1014`)**:
`impPotential ≤ impTightenedPotential` everywhere (no target-reachability assumption needed). -/
theorem impTightenedPotential_ge_standard {V : Type u} [Fintype V] {G : Digraph V}
    (H : CCHTopology G) (bPrime : TDWeight H.aug) (τMin τMax : V → ℤ)
    (hI : ∀ u, τMin u ≤ τMax u) {t v : V} {τ : ℤ} :
    impPotential H bPrime τMin τMax hI t v τ ≤
      impTightenedPotential H bPrime τMin τMax hI t v τ := by
  rw [impPotential_eq_upDownDist, impTightenedPotential_eq_splitUpDownDist,
    ← splitUpDownDist_self]
  have hle : splitUpDownDist H (impEdgeWeight H bPrime τMin τMax hI)
        (impEdgeWeight H bPrime τMin τMax hI) v t ≤
      splitUpDownDist H (impTightenedEdgeWeight H bPrime τMin τMax τ)
        (impEdgeWeight H bPrime τMin τMax hI) v t :=
    splitUpDownDist_mono_weight H
      (fun _ _ h ↦ impEdgeWeight_le_impTightenedEdgeWeight H bPrime τMin τMax hI τ h)
      (fun _ _ _ ↦ le_rfl) v t
  by_cases htop : splitUpDownDist H (impTightenedEdgeWeight H bPrime τMin τMax τ)
      (impEdgeWeight H bPrime τMin τMax hI) v t = ⊤
  · have htop' : splitUpDownDist H (impEdgeWeight H bPrime τMin τMax hI)
        (impEdgeWeight H bPrime τMin τMax hI) v t = ⊤ :=
      splitUpDownDist_eq_top_of_eq_top H htop
    simp [htop, htop']
  · exact ENat.toNat_le_toNat hle htop

/-- **IMP Evaluation-Time Tightening Preserves Strong FIFO (`main.tex:1010-1018`)**:
`impTightenedPotential` is monotonically non-decreasing in `τ` and therefore Strong FIFO
(no target-reachability assumption needed). -/
theorem impTightenedPotential_strongFIFO {V : Type u} [Fintype V] {G : Digraph V}
    (H : CCHTopology G) (bPrime : TDWeight H.aug) (τMin τMax : V → ℤ)
    (hI : ∀ u, τMin u ≤ τMax u) (t : V) :
    IsStrongFIFO (impTightenedPotential H bPrime τMin τMax hI t) := by
  apply isStrongFIFO_of_monotone
  intro v τ₁ τ₂ hle
  rw [impTightenedPotential_eq_splitUpDownDist, impTightenedPotential_eq_splitUpDownDist]
  have hmono : splitUpDownDist H (impTightenedEdgeWeight H bPrime τMin τMax τ₁)
        (impEdgeWeight H bPrime τMin τMax hI) v t ≤
      splitUpDownDist H (impTightenedEdgeWeight H bPrime τMin τMax τ₂)
        (impEdgeWeight H bPrime τMin τMax hI) v t :=
    splitUpDownDist_mono_weight H
      (fun _ _ h ↦ impTightenedEdgeWeight_mono H bPrime τMin τMax hle h)
      (fun _ _ _ ↦ le_rfl) v t
  by_cases htop : splitUpDownDist H (impTightenedEdgeWeight H bPrime τMin τMax τ₂)
      (impEdgeWeight H bPrime τMin τMax hI) v t = ⊤
  · have htop' := splitUpDownDist_eq_top_of_eq_top H
      (wUp₁ := impTightenedEdgeWeight H bPrime τMin τMax τ₁)
      (wDown₁ := impEdgeWeight H bPrime τMin τMax hI) htop
    simp [htop, htop']
  · exact ENat.toNat_le_toNat hmono htop

/-- **IMP Evaluation-Time Tightening A* Exactness Theorem (Appendix C.2, `main.tex:1010-1018`)**:
passing the evaluation time `τ` unmodified through the upward Lazy RPHAST DFS (with untightened
backward Dijkstra distances on $\overleftarrow{G^\downarrow}$) preserves the lower-bound property
along every prefix-optimal shortest `s`-`t` walk and guarantees exact A* target settlement. -/
theorem impTightenedPotential_astar_exact {V : Type u} [Fintype V] {G : Digraph V}
    {H : CCHTopology G} {w : TDWeight G} (hw : IsFIFO G w) {bPrime : TDWeight H.aug}
    {τMin τMax : V → ℤ} {hI : ∀ u : V, τMin u ≤ τMax u} {s t : V} {tdep : ℤ}
    (hb : IsValidTDLowerCH H w bPrime)
    (hcover : ∀ (u : V) (a : ℤ),
      tdArrival G w s u tdep = (a : WithTop ℤ) → τMin u ≤ a ∧ a ≤ τMax u)
    {popped : List V} {st st' : AStarState V}
    (htr : AStarTraceFrom G w (impTightenedPotential H bPrime τMin τMax hI t) s tdep popped st)
    (hstep : AStarStep G w (impTightenedPotential H bPrime τMin τMax hI t) st t st') :
    st.dist t = tdArrival G w s t tdep := by
  refine astar_target_exact_of_simple_lowerBound hw htr hstep fun p hpPath hpOpt ↦ ?_
  refine isLowerBoundAlongWalk_of_splits fun x p₁ p₂ heq ↦ ?_
  rw [isLowerBoundAt_iff, impTightenedPotential_eq_splitUpDownDist]
  have hpPath₂ : ArrowWalk.IsPath p₂ := isPath_of_comp_right (heq.symm ▸ hpPath)
  have hpOpt' : IsPrefixOptimal w tdep (ArrowWalk.comp p₁ p₂) := heq ▸ hpOpt
  have hsplit_le : splitUpDownDist H
      (impTightenedEdgeWeight H bPrime τMin τMax (arrivalTime w p₁ tdep))
      (impEdgeWeight H bPrime τMin τMax hI) x t ≤
      upDownDist H (impTightenedEdgeWeight H bPrime τMin τMax (arrivalTime w p₁ tdep)) x t := by
    rw [← splitUpDownDist_self]
    exact splitUpDownDist_mono_weight H (fun _ _ _ ↦ le_rfl)
      (fun _ _ h ↦ impEdgeWeight_le_impTightenedEdgeWeight H bPrime τMin τMax hI _ h) x t
  have hud : upDownDist H
      (impTightenedEdgeWeight H bPrime τMin τMax (arrivalTime w p₁ tdep)) x t ≤
      (travelTime w p₂ (arrivalTime w p₁ tdep) : ℕ∞) := by
    refine upDownDist_le_travelTime_of_simple hpPath₂ fun q₁ r q₂ h hq hr ↦ ?_
    obtain ⟨hlo_u, hhi_u⟩ := prefix_subpath_arrival_in_interval hpOpt hcover heq hq
    have hge_x : arrivalTime w p₁ tdep ≤ arrivalTime w q₁ (arrivalTime w p₁ tdep) :=
      le_arrivalTime w q₁ _
    have h1 : impTightenedEdgeWeight H bPrime τMin τMax (arrivalTime w p₁ tdep) h ≤
        bPrime h (arrivalTime w q₁ (arrivalTime w p₁ tdep)) :=
      intervalMinFun_le (bPrime h) (min_le_right _ _)
        (le_trans (min_le_left _ _) (max_le hlo_u hge_x)) hhi_u
    have h2 : (bPrime h (arrivalTime w q₁ (arrivalTime w p₁ tdep)) : ℕ∞) ≤
        (travelTime w r (arrivalTime w q₁ (arrivalTime w p₁ tdep)) : ℕ∞) :=
      le_trans (hb h _) (tdDistLower_le_travelTime w r hr _)
    exact le_trans h1 (ENat.natCast_le_natCast.1 h2)
  have hud' := le_trans hsplit_le hud
  have hfin : splitUpDownDist H
      (impTightenedEdgeWeight H bPrime τMin τMax (arrivalTime w p₁ tdep))
      (impEdgeWeight H bPrime τMin τMax hI) x t ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hud'
  rw [ENat.natCast_toNat hfin, hpOpt'.suffix_travelTime_eq]
  exact hud'

/-- **Sound Bucket-Memo Reuse Condition (`main.tex:1015-1017`, repaired direction)**:
for bucketized edge weights `bPrime = bucketMinWeight bLow β hβ`, whenever a memoized tightened
IMP evaluation used bucket `B[v] = bucketIndex β τ_old ≤ bucketIndex β τ_new`, the memoized
distance is `≤` the freshly tightened distance at `τ_new` and can safely be reused as a lower
bound. -/
theorem impBucketMemo_reuse_sound {V : Type u} {G : Digraph V} (H : CCHTopology G)
    (bLow : TDWeight H.aug) {β : ℕ} (hβ : 0 < β) (τMin τMax : V → ℤ)
    (hI : ∀ u : V, τMin u ≤ τMax u)
    {τOld τNew : ℤ} (hbucket : bucketIndex β τOld ≤ bucketIndex β τNew) (v t : V) :
    splitUpDownDist H (impTightenedEdgeWeight H (bucketMinWeight bLow β hβ) τMin τMax τOld)
        (impEdgeWeight H (bucketMinWeight bLow β hβ) τMin τMax hI) v t ≤
      splitUpDownDist H (impTightenedEdgeWeight H (bucketMinWeight bLow β hβ) τMin τMax τNew)
        (impEdgeWeight H (bucketMinWeight bLow β hβ) τMin τMax hI) v t := by
  refine splitUpDownDist_mono_weight H (fun u w h ↦ ?_) (fun _ _ _ ↦ le_rfl) v t
  rw [impTightenedEdgeWeight, impTightenedEdgeWeight, le_intervalMinFun_iff]
  intro σ hlo hhi
  by_cases hle : min (max (τMin u) τOld) (τMax u) ≤ σ
  · exact intervalMinFun_le _ (min_le_right _ _) hle hhi
  · have hlt : σ < min (max (τMin u) τOld) (τMax u) := lt_of_not_ge hle
    have hlt_max : σ < max (τMin u) τOld := lt_of_lt_of_le hlt (min_le_left _ _)
    have hlo_le : τMin u ≤ σ := by
      have : min (max (τMin u) τNew) (τMax u) ≤ σ := hlo
      by_cases h1 : max (τMin u) τNew ≤ τMax u
      · rw [min_eq_left h1] at this; exact le_trans (le_max_left _ _) this
      · rw [min_eq_right (le_of_not_ge h1)] at this; omega
    have hσ_lt_old : σ < τOld := by omega
    have hnew_le_σ : τNew ≤ σ := by
      have h1 : min (max (τMin u) τNew) (τMax u) ≤ σ := hlo
      have h2 : σ < τMax u := lt_of_lt_of_le hlt (min_le_right _ _)
      have h3 : max (τMin u) τNew ≤ σ := by omega
      exact le_trans (le_max_right _ _) h3
    let ρ : ℤ := min (max (τMin u) τOld) (τMax u)
    have hρ_le_old : ρ ≤ τOld := by
      have hmax_eq : max (τMin u) τOld = τOld := max_eq_right (le_trans hlo_le hσ_lt_old.le)
      dsimp only [ρ]
      rw [hmax_eq]
      exact min_le_left _ _
    have hb_eq : bucketIndex β σ = bucketIndex β ρ :=
      le_antisymm (bucketIndex_mono hβ hlt.le)
        (le_trans (bucketIndex_mono hβ hρ_le_old)
          (le_trans hbucket (bucketIndex_mono hβ hnew_le_σ)))
    have hconst : bucketMinWeight bLow β hβ h σ = bucketMinWeight bLow β hβ h ρ :=
      bucketMinFun_const_on_bucket (bLow h) hβ hb_eq
    rw [hconst]
    exact intervalMinFun_le _ (min_le_right _ _) le_rfl (min_le_right _ _)

/-- **Counterexample to Inverted Bucket-Reuse Prose (`main.tex:1016`, `arXiv:2207.00381`)**:
under the standing AILR arrival-interval enclosure hypotheses (`τNew, τOld ∈ [τMin 0, τMax 0]`
and optimal-arrival coverage for `(0, τNew)`), fresh tightened IMP evaluation at `τNew` is
`≤ tdDist G w 0 1 τNew`, whereas reusing a memoized distance from a strictly larger bucket
`B[v] = bucketIndex β τOld > bucketIndex β τNew` at `τNew` strictly overestimates `tdDist G w 0 1
τNew`. -/
theorem counterexample_impBucketMemo_smaller_bucket_unsound :
    ∃ (G : Digraph (Fin 2)) (H : CCHTopology G) (w : TDWeight G) (bLow : TDWeight H.aug)
      (τMin τMax : Fin 2 → ℤ) (hI : ∀ u, τMin u ≤ τMax u) (τOld τNew : ℤ),
      IsFIFO G w ∧
      IsValidTDLowerCH H w bLow ∧
      (τMin 0 ≤ τNew ∧ τNew ≤ τMax 0) ∧
      (τMin 0 ≤ τOld ∧ τOld ≤ τMax 0) ∧
      (∀ (u : Fin 2) (a : ℤ),
        tdArrival G w 0 u τNew = (a : WithTop ℤ) → τMin u ≤ a ∧ a ≤ τMax u) ∧
      bucketIndex 10 τNew < bucketIndex 10 τOld ∧
      splitUpDownDist H
        (impTightenedEdgeWeight H (bucketMinWeight bLow 10 (by decide)) τMin τMax τNew)
        (impEdgeWeight H (bucketMinWeight bLow 10 (by decide)) τMin τMax hI) 0 1 ≤
        tdDist G w 0 1 τNew ∧
      tdDist G w 0 1 τNew <
        splitUpDownDist H
          (impTightenedEdgeWeight H (bucketMinWeight bLow 10 (by decide)) τMin τMax τOld)
          (impEdgeWeight H (bucketMinWeight bLow 10 (by decide)) τMin τMax hI) 0 1 := by
  let G : Digraph (Fin 2) := { Adj := fun u v ↦ u = 0 ∧ v = 1 }
  let H : CCHTopology G :=
    { aug := G, rank := fun v ↦ v.1, rank_injective := by intro a b h; ext; exact h
      base_le := fun _ _ h ↦ h
      triangle_closed := by
        intro a x b h1 _ hxa _; rcases h1 with ⟨rfl, rfl⟩
        change (1 : Fin 2).1 < (0 : Fin 2).1 at hxa; omega }
  let w : TDWeight G := fun _ _ _ τ ↦ if τ < 10 then 1 else 20
  have hw : IsFIFO G w := by
    rw [isFIFO_iff]; intro _ _ _; rw [isFIFOFun_iff_monotone]; intro τ₁ τ₂ hle
    dsimp only [w]; split_ifs <;> omega
  let bLow : TDWeight H.aug := w
  have hb : IsValidTDLowerCH H w bLow := by
    rw [isValidTDLowerCH_iff]; intro u v h τ; rw [le_tdDistLower_iff]; intro p _
    rcases h with ⟨rfl, rfl⟩
    cases p with
    | @cons x _ p' e =>
      rcases e.down with ⟨rfl, _⟩
      change (w ⟨rfl, rfl⟩ τ : ℕ∞) ≤ (travelTime w (ArrowWalk.cons p' e) τ : ℕ∞)
      rw [travelTime_cons]; dsimp only [w]
      split_ifs <;> exact ENat.natCast_le_natCast.2 (by omega)
  let τMin : Fin 2 → ℤ := fun _ ↦ 0
  let τMax : Fin 2 → ℤ := fun _ ↦ 15
  have hI : ∀ u : Fin 2, τMin u ≤ τMax u := fun _ ↦ by decide
  let bPrime := bucketMinWeight bLow 10 (by decide)
  let wOld := impTightenedEdgeWeight H bPrime τMin τMax 10
  let wNew := impTightenedEdgeWeight H bPrime τMin τMax 0
  let wDown := impEdgeWeight H bPrime τMin τMax hI
  have htd0_eq : tdDist G w 0 1 0 = 1 := by
    apply le_antisymm
    · let p : ArrowWalk G.AdjHom 0 1 :=
        ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) 0) ⟨⟨rfl, rfl⟩⟩
      simpa [p, w] using tdDist_le_travelTime w p 0
    · rw [le_tdDist_iff]; intro p; cases p with
      | @cons x _ p' e =>
        rcases e.down with ⟨rfl, _⟩
        change ((1 : ℕ) : ℕ∞) ≤ (travelTime w (ArrowWalk.cons p' e) 0 : ℕ∞)
        rw [travelTime_cons]; dsimp only [w]
        split_ifs <;> exact ENat.natCast_le_natCast.2 (by omega)
  have hcover : ∀ (u : Fin 2) (a : ℤ),
      tdArrival G w 0 u 0 = (a : WithTop ℤ) → τMin u ≤ a ∧ a ≤ τMax u := by
    intro u a ha
    rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
    · rw [tdArrival_eq, tdDist_self] at ha; change addENat 0 ((0 : ℕ) : ℕ∞) = ↑a at ha
      rw [addENat_coe, WithTop.coe_inj] at ha; dsimp only [τMin, τMax]; omega
    · rw [tdArrival_eq, htd0_eq] at ha; change addENat 0 ((1 : ℕ) : ℕ∞) = ↑a at ha
      rw [addENat_coe, WithTop.coe_inj] at ha; dsimp only [τMin, τMax]; omega
  have hwNew_le : wNew (⟨rfl, rfl⟩ : H.aug.Adj 0 1) ≤ 1 := by
    have h1 : wNew ⟨rfl, rfl⟩ ≤ bPrime ⟨rfl, rfl⟩ 0 :=
      intervalMinFun_le _ (min_le_right _ _) (by decide) (by decide)
    exact le_trans (le_trans h1 (bucketMinFun_le _ (by decide) 0)) (by simp [bLow, w])
  have hudNew : splitUpDownDist H wNew wDown 0 1 ≤ tdDist G w 0 1 0 := by
    rw [htd0_eq]
    let pUp : ArrowWalk H.upGraph.AdjHom 0 1 :=
      ArrowWalk.cons (ArrowWalk.nil (Q := H.upGraph.AdjHom) 0) ⟨⟨⟨rfl, rfl⟩, by decide⟩⟩
    calc splitUpDownDist H wNew wDown 0 1
        ≤ staticDist H.upGraph (H.upWeight wNew) 0 1 +
            staticDist H.downGraph (H.downWeight wDown) 1 1 := iInf_le _ 1
      _ = staticDist H.upGraph (H.upWeight wNew) 0 1 := by rw [staticDist_self, add_zero]
      _ ≤ (staticWalkWeight (H.upWeight wNew) pUp : ℕ∞) := staticDist_le_walkWeight _ pUp
      _ ≤ ((1 : ℕ) : ℕ∞) :=
          ENat.natCast_le_natCast.2 (by simpa [pUp, H.upWeight_apply] using hwNew_le)
  have hwOld_val : wOld (⟨rfl, rfl⟩ : H.aug.Adj 0 1) = 20 := by
    have hbp : ∀ σ : ℤ, 10 ≤ σ → σ ≤ 15 → bPrime ⟨rfl, rfl⟩ σ = 20 := by
      intro σ h1 h2; apply le_antisymm
      · have hle := bucketMinFun_le (bLow ⟨rfl, rfl⟩) (β := 10) (by decide) σ
        have h20 : bLow ⟨rfl, rfl⟩ σ = 20 := by dsimp only [bLow, w]; rw [ite_eq_right (by omega)]
        exact h20 ▸ hle
      · refine le_bucketMinFun_iff.2 fun ρ hlo _ ↦ ?_
        have hbi : 1 ≤ bucketIndex 10 σ :=
          le_trans (by decide) (bucketIndex_mono (by decide) h1)
        have h10 : 10 ≤ ρ := by
          have hst : 10 ≤ bucketStart 10 σ := by unfold bucketStart; omega
          omega
        dsimp only [bLow, w]; rw [ite_eq_right (by omega)]
    apply le_antisymm
    · exact (intervalMinFun_le _ (min_le_right _ _) (by decide) (by decide)).trans_eq
        (hbp 10 le_rfl (by omega))
    · exact le_intervalMinFun_iff.2 fun σ h1 h2 ↦ by
        have h10 : 10 ≤ σ := by
          have : min (max (τMin 0) 10) (τMax 0) = 10 := by decide
          rw [this] at h1; exact h1
        rw [hbp σ h10 h2]
  have hudOld : (20 : ℕ∞) ≤ splitUpDownDist H wOld wDown 0 1 := by
    refine le_iInf fun peak ↦ ?_
    have hpeak : peak = 0 ∨ peak = 1 := by omega
    rcases hpeak with rfl | rfl
    · have hdn : staticDist H.downGraph (H.downWeight wDown) 0 1 = ⊤ := by
        rw [eq_top_iff, le_staticDist_iff]; intro p; cases p with
        | @cons x _ p' e =>
          have hgt : H.rank 1 < H.rank x := e.down.2; fin_cases x <;> simp [H] at hgt
      rw [hdn, add_top]; exact le_top
    · rw [staticDist_self, add_zero, le_staticDist_iff]; intro p; cases p with
      | @cons x _ p' e =>
        rcases e.down.1 with ⟨rfl, _⟩
        change ((20 : ℕ) : ℕ∞) ≤ (staticWalkWeight (H.upWeight wOld) (ArrowWalk.cons p' e) : ℕ∞)
        rw [staticWalkWeight_cons, H.upWeight_apply, hwOld_val]
        exact ENat.natCast_le_natCast.2 (by omega)
  refine ⟨G, H, w, bLow, τMin, τMax, hI, 10, 0, hw, hb, by decide, by decide, hcover,
    by decide, hudNew, ?_⟩
  exact htd0_eq ▸ lt_of_lt_of_le (by decide : (1 : ℕ∞) < 20) hudOld

end

end Papers.arxiv_2207_00381
