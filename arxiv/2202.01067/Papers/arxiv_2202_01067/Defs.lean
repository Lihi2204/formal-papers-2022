module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rivu Bardhan, Cenep Ozel, Liliana Guran, "A
   generalization of Kannan and Fisher fixed point theorems with an application to Volterra type
   integral equations", arXiv:2202.01067 (v1), https://arxiv.org/abs/2202.01067. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.ClassicalContraction
public import PaperLib.Topology.FixedPoint.Geraghty
public import PaperLib.Topology.FixedPoint.PresicSequence

/-!
# Generalized Geraghty Functions and Multi-Tuple Kannan–Fisher Contractions

This module formalizes the foundational definitions of Bardhan, Özel, and Guran
(`arXiv:2202.01067v1`, Sections 1–2) under standard Lean axioms, built on the canonical metric,
Geraghty, Kannan, Chatterjea/Fisher, and Prešić multi-step sequence carriers in `Mathlib` and
`PaperLib`.

## Main declarations

- `etaLast`, `etaExtend`, `restrictEta`, `liftEta`: last coordinate of `Fin η`, infinite
  `η`-stabilized tuple extension `(x_{i,\widehat{η}})_{i=1}^∞`, and exact restriction/lifting
  bridges between `(ℕ → X) → X` and `(Fin η → X) → X`.
- `IsInfFixedPoint`, `infEtaPicardSeq`: constant-tuple fixed points of infinite-arity operators
  and infinite `η`-Picard sequences bridged to `IsPresicFixedPoint` and `presicSeq`.
- `IsGeraghtyGen`: generalized Geraghty class $\mathbb{G}_r$ (`r < 1`) and its rescaling
  equivalence with `IsGeraghtyFunction`.
- `banachFin`, `banachInf`, `kannanFin`, `kannanInf`, `fisherFin`, `fisherInf`: coordinatewise
  Banach, Kannan, and Fisher distance functionals in finite and infinite arity.
- `IsKannanGenContractionFin`, `IsKannanGenContractionInf`, `IsFisherGenContractionFin`,
  `IsFisherGenContractionInf`, `IsBanachGenContractionFin`, `IsBanachGenContractionInf`:
  generalized Kannan, Fisher, and Banach contractions.
- `f1Aggregator`, `f2Aggregator`, `f3Aggregator`, `MemClassF`, `genLFin`, `genLInf`, `genMFin`,
  `genMInf`, `genMPrimeFin`, `genMPrimeInf`: aggregation class $\mathcal{F}$ and composite
  functionals $L^*_{\mathcal{U}_\eta}$, $L_{\mathcal{U}_\eta}$, $\mathcal{M}^*_\eta$,
  $\mathcal{M}_{\mathcal{U}_\eta}$, $\mathcal{M}'^*_{\mathcal{U}_\eta}$, and
  $\mathcal{M}'_{\mathcal{U}_\eta}$.
- `IsLContraction`, `IsGenLContraction`, `IsHContraction`, `IsGenHContraction`,
  `IsCContraction`, `IsGenCContraction`: finite- and infinite-dimensional $L^\alpha_\eta$,
  $H^\alpha_\eta$, and $\mathcal{C}_\eta$ contraction classes.

## Source correspondence

- Source file: `main.tex` (`arXiv:2202.01067v1`)
- `main.tex:103, 307, 313`: `etaExtend`, `IsInfFixedPoint`, `infEtaPicardSeq`
- `main.tex:116-117`: `IsGeraghtyGen`
- `main.tex:120-143`: `kannanFin`, `kannanInf`, `fisherFin`, `fisherInf`, `banachFin`, `banachInf`
- `main.tex:145-188`: `IsKannanGenContractionFin`, `IsKannanGenContractionInf`,
  `IsFisherGenContractionFin`, `IsFisherGenContractionInf`, `IsBanachGenContractionFin`,
  `IsBanachGenContractionInf`
- `main.tex:194-240`: `f1Aggregator`, `f2Aggregator`, `f3Aggregator`, `MemClassF`,
  `genLInf`, `genLFin`, `genMPrimeFin`, `genMInf`, `genMFin`, `genMPrimeInf`
- `main.tex:242-296`:
  `IsLContraction`, `IsGenLContraction`, `IsHContraction`, `IsGenHContraction`,
  `IsCContraction`, `IsGenCContraction`
-/

public section

namespace Papers.arxiv_2202_01067

open Filter Set Function

section TupleExtensions

variable {X : Type*} {η : ℕ}

/-- The final index `η - 1` in `Fin η` for `η ≥ 1`, corresponding to the `η`-th coordinate of a
1-indexed `η`-tuple. -/
def etaLast (η : ℕ) [NeZero η] : Fin η :=
  ⟨η - 1, Nat.sub_lt (NeZero.pos η) Nat.one_pos⟩

lemma etaLast_def (η : ℕ) [NeZero η] :
    etaLast η = ⟨η - 1, Nat.sub_lt (NeZero.pos η) Nat.one_pos⟩ := by rfl

@[simp, grind =]
lemma val_etaLast (η : ℕ) [NeZero η] : (etaLast η).val = η - 1 := by rfl

/-- Infinite `η`-stabilized tuple `(x_0, …, x_{η-1}, x_{η-1}, …)` obtained by repeating the final
entry of `u : Fin η → X` indefinitely (`(x_{i,\widehat{η}})_{i=1}^∞`). -/
def etaExtend [NeZero η] (u : Fin η → X) (i : ℕ) : X :=
  if h : i < η then u ⟨i, h⟩ else u (etaLast η)

lemma etaExtend_def [NeZero η] (u : Fin η → X) :
    etaExtend u = fun i ↦ if h : i < η then u ⟨i, h⟩ else u (etaLast η) := by rfl

lemma etaExtend_apply [NeZero η] (u : Fin η → X) (i : ℕ) :
    etaExtend u i = if h : i < η then u ⟨i, h⟩ else u (etaLast η) := by rfl

@[simp, grind =]
lemma etaExtend_of_lt [NeZero η] (u : Fin η → X) {i : ℕ} (hi : i < η) :
    etaExtend u i = u ⟨i, hi⟩ := by
  simp [etaExtend, hi]

@[grind =]
lemma etaExtend_coe_fin [NeZero η] (u : Fin η → X) (i : Fin η) :
    etaExtend u i.val = u i := by
  simp [etaExtend, i.isLt]

@[simp, grind =]
lemma etaExtend_of_ge [NeZero η] (u : Fin η → X) {i : ℕ} (hi : η ≤ i) :
    etaExtend u i = u (etaLast η) := by
  have hnot : ¬ i < η := not_lt.mpr hi
  simp [etaExtend, hnot]

@[simp, grind =]
lemma etaExtend_sub_one [NeZero η] (u : Fin η → X) :
    etaExtend u (η - 1) = u (etaLast η) := by
  have hlt : η - 1 < η := Nat.sub_lt (NeZero.pos η) Nat.one_pos
  simp [etaExtend, hlt, etaLast]

@[simp]
lemma etaExtend_const [NeZero η] (x : X) :
    etaExtend (fun _ : Fin η ↦ x) = fun _ : ℕ ↦ x := by
  ext i
  by_cases hi : i < η <;> simp [etaExtend, hi]

/-- Restriction of an infinite-arity operator `U : (ℕ → X) → X` to `Fin η → X` along
`η`-stabilized sequences. -/
def restrictEta [NeZero η] (U : (ℕ → X) → X) (u : Fin η → X) : X :=
  U (etaExtend u)

lemma restrictEta_def [NeZero η] (U : (ℕ → X) → X) :
    restrictEta U = fun u : Fin η → X ↦ U (etaExtend u) := by rfl

@[simp, grind =]
lemma restrictEta_apply [NeZero η] (U : (ℕ → X) → X) (u : Fin η → X) :
    restrictEta U u = U (etaExtend u) := by rfl

/-- Lifting of a finite-arity operator `T : (Fin η → X) → X` to `(ℕ → X) → X` by projecting onto
the first `η` coordinates. -/
def liftEta (T : (Fin η → X) → X) (w : ℕ → X) : X :=
  T (fun i : Fin η ↦ w i.val)

lemma liftEta_def (T : (Fin η → X) → X) :
    liftEta T = fun w : ℕ → X ↦ T (fun i : Fin η ↦ w i.val) := by rfl

@[simp, grind =]
lemma liftEta_apply (T : (Fin η → X) → X) (w : ℕ → X) :
    liftEta T w = T (fun i : Fin η ↦ w i.val) := by rfl

@[simp, grind =]
lemma restrictEta_liftEta [NeZero η] (T : (Fin η → X) → X) :
    restrictEta (liftEta T) = T := by
  ext u
  simp [restrictEta, liftEta]

/-- Diagonal self-map `x ↦ U(x, x, …)` associated with `U : (ℕ → X) → X`. -/
def infDiag (U : (ℕ → X) → X) (x : X) : X :=
  U (fun _ ↦ x)

lemma infDiag_def (U : (ℕ → X) → X) : infDiag U = fun x ↦ U (fun _ ↦ x) := by rfl

@[simp, grind =]
lemma infDiag_apply (U : (ℕ → X) → X) (x : X) : infDiag U x = U (fun _ ↦ x) := by rfl

/-- Constant-tuple fixed point `U(w, w, …) = w` of an infinite-arity operator
`U : (ℕ → X) → X`. -/
def IsInfFixedPoint (U : (ℕ → X) → X) (w : X) : Prop :=
  U (fun _ ↦ w) = w

lemma isInfFixedPoint_def (U : (ℕ → X) → X) (w : X) :
    IsInfFixedPoint U w = (U (fun _ ↦ w) = w) := by rfl

@[simp, grind =]
lemma isInfFixedPoint_iff {U : (ℕ → X) → X} {w : X} :
    IsInfFixedPoint U w ↔ U (fun _ ↦ w) = w := by rfl

/-- Equivalence between `IsInfFixedPoint U w` and `IsPresicFixedPoint (restrictEta U) w`. -/
theorem isInfFixedPoint_iff_isPresicFixedPoint [NeZero η] {U : (ℕ → X) → X} {w : X} :
    IsInfFixedPoint U w ↔ IsPresicFixedPoint (restrictEta (η := η) U) w := by
  simp [IsInfFixedPoint, restrictEta]

/-- Fixed-point equivalence for `liftEta T`. -/
@[grind =]
theorem isInfFixedPoint_liftEta_iff {T : (Fin η → X) → X} {w : X} :
    IsInfFixedPoint (liftEta T) w ↔ IsPresicFixedPoint T w := by rfl

/-- Infinite `η`-Picard sequence generated from `init : Fin η → X` by iterating
`x_{n+η} = U(etaExtend (x_n, …, x_{n+η-1}))`. -/
def infEtaPicardSeq [NeZero η] (U : (ℕ → X) → X) (init : Fin η → X) (n : ℕ) : X :=
  presicSeq (restrictEta U) init n

lemma infEtaPicardSeq_def [NeZero η] (U : (ℕ → X) → X) (init : Fin η → X) :
    infEtaPicardSeq U init = presicSeq (restrictEta U) init := by rfl

@[simp, grind =]
lemma infEtaPicardSeq_coe_fin [NeZero η] (U : (ℕ → X) → X) (init : Fin η → X) (i : Fin η) :
    infEtaPicardSeq U init i.val = init i := by
  simp [infEtaPicardSeq]

/-- Multi-step recurrence `x_{n+η} = U(etaExtend (x_n, …, x_{n+η-1}))` of `infEtaPicardSeq`. -/
@[simp, grind =]
theorem infEtaPicardSeq_add_right [NeZero η] (U : (ℕ → X) → X) (init : Fin η → X) (n : ℕ) :
    infEtaPicardSeq U init (n + η) =
      U (etaExtend (fun i : Fin η ↦ infEtaPicardSeq U init (n + i.val))) := by
  simp [infEtaPicardSeq]

/-- Lifting `T : (Fin η → X) → X` via `liftEta` identifies `infEtaPicardSeq` with `presicSeq`. -/
@[simp, grind =]
theorem infEtaPicardSeq_liftEta [NeZero η] (T : (Fin η → X) → X) (init : Fin η → X) :
    infEtaPicardSeq (liftEta T) init = presicSeq T init := by
  simp [infEtaPicardSeq_def]

end TupleExtensions

section GeraghtyClass

/-- Generalized Geraghty function class $\mathbb{G}_r$ (`r < 1`): functions `β : ℝ → ℝ` mapping
`[0, ∞)` into `[0, r)` such that `β(t_n) → r` along a nonnegative sequence implies `t_n → 0`. -/
def IsGeraghtyGen (r : ℝ) (β : ℝ → ℝ) : Prop :=
  r < 1 ∧ (∀ t ≥ 0, 0 ≤ β t ∧ β t < r) ∧
    ∀ u : ℕ → ℝ, (∀ n, 0 ≤ u n) → Tendsto (fun n ↦ β (u n)) atTop (nhds r) →
      Tendsto u atTop (nhds 0)

lemma isGeraghtyGen_def (r : ℝ) (β : ℝ → ℝ) :
    IsGeraghtyGen r β = (r < 1 ∧ (∀ t ≥ 0, 0 ≤ β t ∧ β t < r) ∧
      ∀ u : ℕ → ℝ, (∀ n, 0 ≤ u n) → Tendsto (fun n ↦ β (u n)) atTop (nhds r) →
        Tendsto u atTop (nhds 0)) := by rfl

@[grind =]
lemma isGeraghtyGen_iff {r : ℝ} {β : ℝ → ℝ} :
    IsGeraghtyGen r β ↔
      r < 1 ∧ (∀ t ≥ 0, 0 ≤ β t ∧ β t < r) ∧
        ∀ u : ℕ → ℝ, (∀ n, 0 ≤ u n) → Tendsto (fun n ↦ β (u n)) atTop (nhds r) →
          Tendsto u atTop (nhds 0) := by rfl

/-- Every inhabited generalized Geraghty class $\mathbb{G}_r$ has `0 < r`. -/
lemma IsGeraghtyGen.r_pos {r : ℝ} {β : ℝ → ℝ} (hβ : IsGeraghtyGen r β) : 0 < r :=
  lt_of_le_of_lt (hβ.2.1 0 le_rfl).1 (hβ.2.1 0 le_rfl).2

lemma IsGeraghtyGen.r_lt_one {r : ℝ} {β : ℝ → ℝ} (hβ : IsGeraghtyGen r β) : r < 1 :=
  hβ.1

lemma IsGeraghtyGen.nonneg {r : ℝ} {β : ℝ → ℝ} (hβ : IsGeraghtyGen r β) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ β t :=
  (hβ.2.1 t ht).1

lemma IsGeraghtyGen.lt_bound {r : ℝ} {β : ℝ → ℝ} (hβ : IsGeraghtyGen r β) {t : ℝ} (ht : 0 ≤ t) :
    β t < r :=
  (hβ.2.1 t ht).2

lemma IsGeraghtyGen.tendsto_zero {r : ℝ} {β : ℝ → ℝ} (hβ : IsGeraghtyGen r β) {u : ℕ → ℝ}
    (hu : ∀ n, 0 ≤ u n) (htend : Tendsto (fun n ↦ β (u n)) atTop (nhds r)) :
    Tendsto u atTop (nhds 0) :=
  hβ.2.2 u hu htend

/-- Exact rescaling equivalence between $\mathbb{G}_r$ (`0 < r < 1`) and Geraghty's canonical
class `IsGeraghtyFunction` on `[0, ∞)`. -/
theorem isGeraghtyGen_iff_isGeraghtyFunction_div {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {β : ℝ → ℝ} :
    IsGeraghtyGen r β ↔ IsGeraghtyFunction (fun t ↦ β t / r) := by
  rw [isGeraghtyGen_iff, isGeraghtyFunction_iff]
  refine ⟨fun ⟨_, hrange, hlim⟩ ↦ ⟨fun t ht ↦ ?_, fun u hu htend ↦ ?_⟩,
    fun ⟨hrange, hlim⟩ ↦ ⟨hr1, fun t ht ↦ ?_, fun u hu htend ↦ ?_⟩⟩
  · exact ⟨div_nonneg (hrange t ht).1 hr0.le, (div_lt_one hr0).mpr (hrange t ht).2⟩
  · apply hlim u hu
    have hmul := htend.mul_const r
    simpa [div_mul_cancel₀ _ hr0.ne'] using hmul
  · exact ⟨by
      have h := mul_nonneg (hrange t ht).1 hr0.le
      simpa [div_mul_cancel₀ _ hr0.ne'] using h,
      (div_lt_one hr0).mp (hrange t ht).2⟩
  · apply hlim u hu
    have hdiv := htend.div_const r
    simpa [div_self hr0.ne'] using hdiv

/-- Every constant function `c ∈ [0, r)` with `r < 1` belongs to $\mathbb{G}_r$. -/
theorem isGeraghtyGen_const {r c : ℝ} (hr : r < 1) (hc0 : 0 ≤ c) (hcr : c < r) :
    IsGeraghtyGen r (fun _ ↦ c) := by
  refine ⟨hr, fun _ _ ↦ ⟨hc0, hcr⟩, fun u _ htend ↦ ?_⟩
  exfalso
  exact hcr.ne (tendsto_nhds_unique tendsto_const_nhds htend)

end GeraghtyClass

section DistanceFunctionals

variable {X : Type*} [PseudoMetricSpace X] {η : ℕ}

/-- Finite-arity coordinate distance $B^*_{\mathcal{U}_\eta}(u, v) = d(u_{\eta-1}, v_{\eta-1})$. -/
def banachFin [NeZero η] (u v : Fin η → X) : ℝ :=
  dist (u (etaLast η)) (v (etaLast η))

lemma banachFin_def [NeZero η] :
    banachFin (X := X) (η := η) = fun u v ↦ dist (u (etaLast η)) (v (etaLast η)) := by rfl

@[simp, grind =]
lemma banachFin_apply [NeZero η] (u v : Fin η → X) :
    banachFin u v = dist (u (etaLast η)) (v (etaLast η)) := by rfl

lemma banachFin_nonneg [NeZero η] (u v : Fin η → X) : 0 ≤ banachFin u v := dist_nonneg

/-- Infinite-arity coordinate distance $B_\eta(w, v) = d(w_{\eta-1}, v_{\eta-1})$. -/
def banachInf (η : ℕ) [NeZero η] (w v : ℕ → X) : ℝ :=
  dist (w (etaLast η).val) (v (etaLast η).val)

lemma banachInf_def (η : ℕ) [NeZero η] :
    banachInf (X := X) η = fun w v ↦ dist (w (etaLast η).val) (v (etaLast η).val) := by rfl

@[simp, grind =]
lemma banachInf_apply (η : ℕ) [NeZero η] (w v : ℕ → X) :
    banachInf η w v = dist (w (η - 1)) (v (η - 1)) := by rfl

lemma banachInf_nonneg (η : ℕ) [NeZero η] (w v : ℕ → X) : 0 ≤ banachInf η w v := dist_nonneg

@[grind =]
lemma banachInf_etaExtend [NeZero η] (u v : Fin η → X) :
    banachInf η (etaExtend u) (etaExtend v) = banachFin u v := by
  simp

/-- Kannan's `η`-function on finite tuples:
$K^*_{\mathcal{U}_\eta}(u, v) = d(T u, u_{\eta-1}) + d(T v, v_{\eta-1})$. -/
def kannanFin [NeZero η] (T : (Fin η → X) → X) (u v : Fin η → X) : ℝ :=
  dist (T u) (u (etaLast η)) + dist (T v) (v (etaLast η))

lemma kannanFin_def [NeZero η] (T : (Fin η → X) → X) :
    kannanFin T = fun u v ↦ dist (T u) (u (etaLast η)) + dist (T v) (v (etaLast η)) := by rfl

@[simp, grind =]
lemma kannanFin_apply [NeZero η] (T : (Fin η → X) → X) (u v : Fin η → X) :
    kannanFin T u v = dist (T u) (u (etaLast η)) + dist (T v) (v (etaLast η)) := by rfl

lemma kannanFin_nonneg [NeZero η] (T : (Fin η → X) → X) (u v : Fin η → X) :
    0 ≤ kannanFin T u v :=
  add_nonneg dist_nonneg dist_nonneg

/-- Extended Kannan function on infinite tuples:
$K_\eta(w, v) = d(U w, w_{\eta-1}) + d(U v, v_{\eta-1})$. -/
def kannanInf (η : ℕ) [NeZero η] (U : (ℕ → X) → X) (w v : ℕ → X) : ℝ :=
  dist (U w) (w (etaLast η).val) + dist (U v) (v (etaLast η).val)

lemma kannanInf_def (η : ℕ) [NeZero η] (U : (ℕ → X) → X) :
    kannanInf η U =
      fun w v ↦ dist (U w) (w (etaLast η).val) + dist (U v) (v (etaLast η).val) := by rfl

@[simp, grind =]
lemma kannanInf_apply (η : ℕ) [NeZero η] (U : (ℕ → X) → X) (w v : ℕ → X) :
    kannanInf η U w v = dist (U w) (w (η - 1)) + dist (U v) (v (η - 1)) := by rfl

lemma kannanInf_nonneg (η : ℕ) [NeZero η] (U : (ℕ → X) → X) (w v : ℕ → X) :
    0 ≤ kannanInf η U w v :=
  add_nonneg dist_nonneg dist_nonneg

@[grind =]
lemma kannanInf_etaExtend [NeZero η] (U : (ℕ → X) → X) (u v : Fin η → X) :
    kannanInf η U (etaExtend u) (etaExtend v) = kannanFin (restrictEta U) u v := by
  simp

/-- Fisher's `η`-function on finite tuples:
$F^*_\eta(u, v) = d(T u, v_{\eta-1}) + d(T v, u_{\eta-1})$. -/
def fisherFin [NeZero η] (T : (Fin η → X) → X) (u v : Fin η → X) : ℝ :=
  dist (T u) (v (etaLast η)) + dist (T v) (u (etaLast η))

lemma fisherFin_def [NeZero η] (T : (Fin η → X) → X) :
    fisherFin T = fun u v ↦ dist (T u) (v (etaLast η)) + dist (T v) (u (etaLast η)) := by rfl

@[simp, grind =]
lemma fisherFin_apply [NeZero η] (T : (Fin η → X) → X) (u v : Fin η → X) :
    fisherFin T u v = dist (T u) (v (etaLast η)) + dist (T v) (u (etaLast η)) := by rfl

lemma fisherFin_nonneg [NeZero η] (T : (Fin η → X) → X) (u v : Fin η → X) :
    0 ≤ fisherFin T u v :=
  add_nonneg dist_nonneg dist_nonneg

/-- Extended Fisher function on infinite tuples:
$F_\eta(w, v) = d(U w, v_{\eta-1}) + d(U v, w_{\eta-1})$. -/
def fisherInf (η : ℕ) [NeZero η] (U : (ℕ → X) → X) (w v : ℕ → X) : ℝ :=
  dist (U w) (v (etaLast η).val) + dist (U v) (w (etaLast η).val)

lemma fisherInf_def (η : ℕ) [NeZero η] (U : (ℕ → X) → X) :
    fisherInf η U =
      fun w v ↦ dist (U w) (v (etaLast η).val) + dist (U v) (w (etaLast η).val) := by rfl

@[simp, grind =]
lemma fisherInf_apply (η : ℕ) [NeZero η] (U : (ℕ → X) → X) (w v : ℕ → X) :
    fisherInf η U w v = dist (U w) (v (η - 1)) + dist (U v) (w (η - 1)) := by rfl

lemma fisherInf_nonneg (η : ℕ) [NeZero η] (U : (ℕ → X) → X) (w v : ℕ → X) :
    0 ≤ fisherInf η U w v :=
  add_nonneg dist_nonneg dist_nonneg

@[grind =]
lemma fisherInf_etaExtend [NeZero η] (U : (ℕ → X) → X) (u v : Fin η → X) :
    fisherInf η U (etaExtend u) (etaExtend v) = fisherFin (restrictEta U) u v := by
  simp

/-- Kannan's generalized contraction for finite dimensions (`c ∈ (0, 1/2)`). -/
def IsKannanGenContractionFin [NeZero η] (c : ℝ) (T : (Fin η → X) → X) : Prop :=
  0 < c ∧ c < 1 / 2 ∧ ∀ u v : Fin η → X, dist (T u) (T v) ≤ c * kannanFin T u v

lemma isKannanGenContractionFin_def [NeZero η] (c : ℝ) (T : (Fin η → X) → X) :
    IsKannanGenContractionFin c T =
      (0 < c ∧ c < 1 / 2 ∧ ∀ u v : Fin η → X, dist (T u) (T v) ≤ c * kannanFin T u v) := by rfl

@[simp, grind =]
lemma isKannanGenContractionFin_iff [NeZero η] {c : ℝ} {T : (Fin η → X) → X} :
    IsKannanGenContractionFin c T ↔
      0 < c ∧ c < 1 / 2 ∧ ∀ u v : Fin η → X, dist (T u) (T v) ≤ c * kannanFin T u v := by rfl

/-- Kannan's generalized contraction for infinite dimensions (`c ∈ (0, 1/2)`). -/
def IsKannanGenContractionInf (η : ℕ) [NeZero η] (c : ℝ) (U : (ℕ → X) → X) : Prop :=
  0 < c ∧ c < 1 / 2 ∧
    ∀ u v : Fin η → X,
      dist (U (etaExtend u)) (U (etaExtend v)) ≤ c * kannanInf η U (etaExtend u) (etaExtend v)

lemma isKannanGenContractionInf_def (η : ℕ) [NeZero η] (c : ℝ) (U : (ℕ → X) → X) :
    IsKannanGenContractionInf η c U = (0 < c ∧ c < 1 / 2 ∧
      ∀ u v : Fin η → X,
        dist (U (etaExtend u)) (U (etaExtend v)) ≤
          c * kannanInf η U (etaExtend u) (etaExtend v)) := by rfl

@[simp, grind =]
lemma isKannanGenContractionInf_iff [NeZero η] {c : ℝ} {U : (ℕ → X) → X} :
    IsKannanGenContractionInf η c U ↔
      0 < c ∧ c < 1 / 2 ∧
        ∀ u v : Fin η → X,
          dist (U (etaExtend u)) (U (etaExtend v)) ≤
            c * kannanInf η U (etaExtend u) (etaExtend v) := by rfl

/-- Exact bridge between infinite- and finite-dimensional Kannan generalized contractions. -/
theorem isKannanGenContractionInf_iff_fin [NeZero η] {c : ℝ} {U : (ℕ → X) → X} :
    IsKannanGenContractionInf η c U ↔ IsKannanGenContractionFin c (restrictEta (η := η) U) := by
  simp [IsKannanGenContractionInf, IsKannanGenContractionFin]

/-- Fisher's generalized contraction for finite dimensions (`c ∈ (0, 1/2)`). -/
def IsFisherGenContractionFin [NeZero η] (c : ℝ) (T : (Fin η → X) → X) : Prop :=
  0 < c ∧ c < 1 / 2 ∧ ∀ u v : Fin η → X, dist (T u) (T v) ≤ c * fisherFin T u v

lemma isFisherGenContractionFin_def [NeZero η] (c : ℝ) (T : (Fin η → X) → X) :
    IsFisherGenContractionFin c T =
      (0 < c ∧ c < 1 / 2 ∧ ∀ u v : Fin η → X, dist (T u) (T v) ≤ c * fisherFin T u v) := by rfl

@[simp, grind =]
lemma isFisherGenContractionFin_iff [NeZero η] {c : ℝ} {T : (Fin η → X) → X} :
    IsFisherGenContractionFin c T ↔
      0 < c ∧ c < 1 / 2 ∧ ∀ u v : Fin η → X, dist (T u) (T v) ≤ c * fisherFin T u v := by rfl

/-- Fisher's generalized contraction for infinite dimensions (`c ∈ (0, 1/2)`). -/
def IsFisherGenContractionInf (η : ℕ) [NeZero η] (c : ℝ) (U : (ℕ → X) → X) : Prop :=
  0 < c ∧ c < 1 / 2 ∧
    ∀ u v : Fin η → X,
      dist (U (etaExtend u)) (U (etaExtend v)) ≤ c * fisherInf η U (etaExtend u) (etaExtend v)

lemma isFisherGenContractionInf_def (η : ℕ) [NeZero η] (c : ℝ) (U : (ℕ → X) → X) :
    IsFisherGenContractionInf η c U = (0 < c ∧ c < 1 / 2 ∧
      ∀ u v : Fin η → X,
        dist (U (etaExtend u)) (U (etaExtend v)) ≤
          c * fisherInf η U (etaExtend u) (etaExtend v)) := by rfl

@[simp, grind =]
lemma isFisherGenContractionInf_iff [NeZero η] {c : ℝ} {U : (ℕ → X) → X} :
    IsFisherGenContractionInf η c U ↔
      0 < c ∧ c < 1 / 2 ∧
        ∀ u v : Fin η → X,
          dist (U (etaExtend u)) (U (etaExtend v)) ≤
            c * fisherInf η U (etaExtend u) (etaExtend v) := by rfl

/-- Exact bridge between infinite- and finite-dimensional Fisher generalized contractions. -/
theorem isFisherGenContractionInf_iff_fin [NeZero η] {c : ℝ} {U : (ℕ → X) → X} :
    IsFisherGenContractionInf η c U ↔ IsFisherGenContractionFin c (restrictEta (η := η) U) := by
  simp [IsFisherGenContractionInf, IsFisherGenContractionFin]

/-- Banach's generalized contraction for finite dimensions (`c ∈ (0, 1)`). -/
def IsBanachGenContractionFin [NeZero η] (c : ℝ) (T : (Fin η → X) → X) : Prop :=
  0 < c ∧ c < 1 ∧ ∀ u v : Fin η → X, dist (T u) (T v) ≤ c * banachFin u v

lemma isBanachGenContractionFin_def [NeZero η] (c : ℝ) (T : (Fin η → X) → X) :
    IsBanachGenContractionFin c T =
      (0 < c ∧ c < 1 ∧ ∀ u v : Fin η → X, dist (T u) (T v) ≤ c * banachFin u v) := by rfl

@[simp, grind =]
lemma isBanachGenContractionFin_iff [NeZero η] {c : ℝ} {T : (Fin η → X) → X} :
    IsBanachGenContractionFin c T ↔
      0 < c ∧ c < 1 ∧ ∀ u v : Fin η → X, dist (T u) (T v) ≤ c * banachFin u v := by rfl

/-- Banach's generalized contraction for infinite dimensions (`c ∈ (0, 1)`). -/
def IsBanachGenContractionInf (η : ℕ) [NeZero η] (c : ℝ) (U : (ℕ → X) → X) : Prop :=
  0 < c ∧ c < 1 ∧
    ∀ u v : Fin η → X,
      dist (U (etaExtend u)) (U (etaExtend v)) ≤ c * banachInf η (etaExtend u) (etaExtend v)

lemma isBanachGenContractionInf_def (η : ℕ) [NeZero η] (c : ℝ) (U : (ℕ → X) → X) :
    IsBanachGenContractionInf η c U = (0 < c ∧ c < 1 ∧
      ∀ u v : Fin η → X,
        dist (U (etaExtend u)) (U (etaExtend v)) ≤
          c * banachInf η (etaExtend u) (etaExtend v)) := by rfl

@[simp, grind =]
lemma isBanachGenContractionInf_iff [NeZero η] {c : ℝ} {U : (ℕ → X) → X} :
    IsBanachGenContractionInf η c U ↔
      0 < c ∧ c < 1 ∧
        ∀ u v : Fin η → X,
          dist (U (etaExtend u)) (U (etaExtend v)) ≤
            c * banachInf η (etaExtend u) (etaExtend v) := by rfl

/-- Exact bridge between infinite- and finite-dimensional Banach generalized contractions. -/
theorem isBanachGenContractionInf_iff_fin [NeZero η] {c : ℝ} {U : (ℕ → X) → X} :
    IsBanachGenContractionInf η c U ↔ IsBanachGenContractionFin c (restrictEta (η := η) U) := by
  simp [IsBanachGenContractionInf, IsBanachGenContractionFin]

end DistanceFunctionals

section CompositeContractions

/-- Weighted linear aggregator $f_1(x_1, x_2, x_3) = c_1 x_1 + 2 c_2 x_2 + 2 c_3 x_3$ in
$\mathcal{F}_1$. -/
def f1Aggregator (c₁ c₂ c₃ x₁ x₂ x₃ : ℝ) : ℝ :=
  c₁ * x₁ + 2 * c₂ * x₂ + 2 * c₃ * x₃

lemma f1Aggregator_def (c₁ c₂ c₃ : ℝ) :
    f1Aggregator c₁ c₂ c₃ = fun x₁ x₂ x₃ ↦ c₁ * x₁ + 2 * c₂ * x₂ + 2 * c₃ * x₃ := by rfl

@[simp, grind =]
lemma f1Aggregator_apply (c₁ c₂ c₃ x₁ x₂ x₃ : ℝ) :
    f1Aggregator c₁ c₂ c₃ x₁ x₂ x₃ = c₁ * x₁ + 2 * c₂ * x₂ + 2 * c₃ * x₃ := by rfl

/-- Coordinatewise maximum aggregator $f_2(x_1, x_2, x_3) = \max\{x_1, x_2, x_3\}$ in
$\mathcal{F}_2$. -/
def f2Aggregator (x₁ x₂ x₃ : ℝ) : ℝ :=
  max x₁ (max x₂ x₃)

lemma f2Aggregator_def : f2Aggregator = fun x₁ x₂ x₃ ↦ max x₁ (max x₂ x₃) := by rfl

@[simp, grind =]
lemma f2Aggregator_apply (x₁ x₂ x₃ : ℝ) :
    f2Aggregator x₁ x₂ x₃ = max x₁ (max x₂ x₃) := by rfl

/-- Coordinatewise minimum aggregator $f_3(x_1, x_2, x_3) = \min\{x_1, x_2, x_3\}$ in
$\mathcal{F}_3$. -/
def f3Aggregator (x₁ x₂ x₃ : ℝ) : ℝ :=
  min x₁ (min x₂ x₃)

lemma f3Aggregator_def : f3Aggregator = fun x₁ x₂ x₃ ↦ min x₁ (min x₂ x₃) := by rfl

@[simp, grind =]
lemma f3Aggregator_apply (x₁ x₂ x₃ : ℝ) :
    f3Aggregator x₁ x₂ x₃ = min x₁ (min x₂ x₃) := by rfl

/-- Membership predicate for the three-branch aggregator family $\mathcal{F}$ on $\mathbb{R}_+^3$
consisting of convex combinations $f_1(x_1, x_2, x_3) = c_1 x_1 + 2 c_2 x_2 + 2 c_3 x_3$
($c_1, c_2, c_3 \ge 0$, $c_1 + 2 c_2 + 2 c_3 = 1$), $f_2 = \max$, and $f_3 = \min$. -/
def MemClassF (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∃ c₁ ≥ 0, ∃ c₂ ≥ 0, ∃ c₃ ≥ 0, c₁ + 2 * c₂ + 2 * c₃ = 1 ∧
      ∀ x₁ ≥ 0, ∀ x₂ ≥ 0, ∀ x₃ ≥ 0, f x₁ x₂ x₃ = f1Aggregator c₁ c₂ c₃ x₁ x₂ x₃) ∨
    (∀ x₁ ≥ 0, ∀ x₂ ≥ 0, ∀ x₃ ≥ 0, f x₁ x₂ x₃ = f2Aggregator x₁ x₂ x₃) ∨
    (∀ x₁ ≥ 0, ∀ x₂ ≥ 0, ∀ x₃ ≥ 0, f x₁ x₂ x₃ = f3Aggregator x₁ x₂ x₃)

lemma memClassF_def (f : ℝ → ℝ → ℝ → ℝ) :
    MemClassF f = ((∃ c₁ ≥ 0, ∃ c₂ ≥ 0, ∃ c₃ ≥ 0, c₁ + 2 * c₂ + 2 * c₃ = 1 ∧
        ∀ x₁ ≥ 0, ∀ x₂ ≥ 0, ∀ x₃ ≥ 0, f x₁ x₂ x₃ = f1Aggregator c₁ c₂ c₃ x₁ x₂ x₃) ∨
      (∀ x₁ ≥ 0, ∀ x₂ ≥ 0, ∀ x₃ ≥ 0, f x₁ x₂ x₃ = f2Aggregator x₁ x₂ x₃) ∨
      (∀ x₁ ≥ 0, ∀ x₂ ≥ 0, ∀ x₃ ≥ 0, f x₁ x₂ x₃ = f3Aggregator x₁ x₂ x₃)) := by rfl

@[grind =]
lemma memClassF_iff {f : ℝ → ℝ → ℝ → ℝ} :
    MemClassF f ↔
      (∃ c₁ ≥ 0, ∃ c₂ ≥ 0, ∃ c₃ ≥ 0, c₁ + 2 * c₂ + 2 * c₃ = 1 ∧
          ∀ x₁ ≥ 0, ∀ x₂ ≥ 0, ∀ x₃ ≥ 0, f x₁ x₂ x₃ = f1Aggregator c₁ c₂ c₃ x₁ x₂ x₃) ∨
        (∀ x₁ ≥ 0, ∀ x₂ ≥ 0, ∀ x₃ ≥ 0, f x₁ x₂ x₃ = f2Aggregator x₁ x₂ x₃) ∨
        (∀ x₁ ≥ 0, ∀ x₂ ≥ 0, ∀ x₃ ≥ 0, f x₁ x₂ x₃ = f3Aggregator x₁ x₂ x₃) := by rfl

/-- Every normalized nonnegative linear combination `f1Aggregator c₁ c₂ c₃` belongs to
$\mathcal{F}$. -/
theorem memClassF_f1Aggregator {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hsum : c₁ + 2 * c₂ + 2 * c₃ = 1) : MemClassF (f1Aggregator c₁ c₂ c₃) := by
  exact Or.inl ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, hsum, fun _ _ _ _ _ _ ↦ rfl⟩

/-- The coordinatewise maximum `f2Aggregator` belongs to $\mathcal{F}$. -/
theorem memClassF_f2Aggregator : MemClassF f2Aggregator := by
  exact Or.inr (Or.inl fun _ _ _ _ _ _ ↦ rfl)

/-- The coordinatewise minimum `f3Aggregator` belongs to $\mathcal{F}$. -/
theorem memClassF_f3Aggregator : MemClassF f3Aggregator := by
  exact Or.inr (Or.inr fun _ _ _ _ _ _ ↦ rfl)

lemma MemClassF.nonneg {f : ℝ → ℝ → ℝ → ℝ} (hf : MemClassF f) {x₁ x₂ x₃ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃) : 0 ≤ f x₁ x₂ x₃ := by
  rcases hf with ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, _, heq⟩ | heq | heq
  · rw [heq x₁ hx₁ x₂ hx₂ x₃ hx₃, f1Aggregator_apply]
    positivity
  · rw [heq x₁ hx₁ x₂ hx₂ x₃ hx₃, f2Aggregator_apply]
    exact le_max_of_le_left hx₁
  · rw [heq x₁ hx₁ x₂ hx₂ x₃ hx₃, f3Aggregator_apply]
    exact le_min hx₁ (le_min hx₂ hx₃)

variable {X : Type*} [PseudoMetricSpace X] {η : ℕ}

/-- Generalized $L_{\mathcal{U}_\eta}$ functional on infinite tuples:
$f(B_\eta(w, v), K_\eta(w, v), F_\eta(w, v))$. -/
def genLInf (η : ℕ) [NeZero η] (f : ℝ → ℝ → ℝ → ℝ) (U : (ℕ → X) → X) (w v : ℕ → X) : ℝ :=
  f (banachInf η w v) (kannanInf η U w v) (fisherInf η U w v)

lemma genLInf_def (η : ℕ) [NeZero η] (f : ℝ → ℝ → ℝ → ℝ) (U : (ℕ → X) → X) :
    genLInf η f U =
      fun w v ↦ f (banachInf η w v) (kannanInf η U w v) (fisherInf η U w v) := by rfl

@[simp, grind =]
lemma genLInf_apply (η : ℕ) [NeZero η] (f : ℝ → ℝ → ℝ → ℝ) (U : (ℕ → X) → X) (w v : ℕ → X) :
    genLInf η f U w v =
      f (banachInf η w v) (kannanInf η U w v) (fisherInf η U w v) := by rfl

/-- Generalized $L^*_{\mathcal{U}_\eta}$ functional on finite tuples:
$f(B^*_{\mathcal{U}_\eta}(u, v), K^*_{\mathcal{U}_\eta}(u, v), F^*_{\mathcal{U}_\eta}(u, v))$. -/
def genLFin [NeZero η] (f : ℝ → ℝ → ℝ → ℝ) (T : (Fin η → X) → X) (u v : Fin η → X) : ℝ :=
  f (banachFin u v) (kannanFin T u v) (fisherFin T u v)

lemma genLFin_def [NeZero η] (f : ℝ → ℝ → ℝ → ℝ) (T : (Fin η → X) → X) :
    genLFin f T = fun u v ↦ f (banachFin u v) (kannanFin T u v) (fisherFin T u v) := by rfl

@[simp, grind =]
lemma genLFin_apply [NeZero η] (f : ℝ → ℝ → ℝ → ℝ) (T : (Fin η → X) → X) (u v : Fin η → X) :
    genLFin f T u v = f (banachFin u v) (kannanFin T u v) (fisherFin T u v) := by rfl

@[grind =]
lemma genLInf_etaExtend [NeZero η] (f : ℝ → ℝ → ℝ → ℝ) (U : (ℕ → X) → X) (u v : Fin η → X) :
    genLInf η f U (etaExtend u) (etaExtend v) = genLFin f (restrictEta U) u v := by
  simp

/-- Convex Kannan–Fisher combination $\mathcal{M}^*_\eta(\alpha, u, v) = \alpha K^*_\eta(u, v) +
(1 - \alpha) F^*_\eta(u, v)$ on finite tuples. -/
def genMFin [NeZero η] (α : ℝ) (T : (Fin η → X) → X) (u v : Fin η → X) : ℝ :=
  α * kannanFin T u v + (1 - α) * fisherFin T u v

lemma genMFin_def [NeZero η] (α : ℝ) (T : (Fin η → X) → X) :
    genMFin α T = fun u v ↦ α * kannanFin T u v + (1 - α) * fisherFin T u v := by rfl

@[simp, grind =]
lemma genMFin_apply [NeZero η] (α : ℝ) (T : (Fin η → X) → X) (u v : Fin η → X) :
    genMFin α T u v = α * kannanFin T u v + (1 - α) * fisherFin T u v := by rfl

/-- Convex Kannan–Fisher combination $\mathcal{M}_{\mathcal{U}_\eta}(\alpha, w, v) =
\alpha K_\eta(w, v) + (1 - \alpha) F_\eta(w, v)$ on infinite tuples. -/
def genMInf (η : ℕ) [NeZero η] (α : ℝ) (U : (ℕ → X) → X) (w v : ℕ → X) : ℝ :=
  α * kannanInf η U w v + (1 - α) * fisherInf η U w v

lemma genMInf_def (η : ℕ) [NeZero η] (α : ℝ) (U : (ℕ → X) → X) :
    genMInf η α U = fun w v ↦ α * kannanInf η U w v + (1 - α) * fisherInf η U w v := by rfl

@[simp, grind =]
lemma genMInf_apply (η : ℕ) [NeZero η] (α : ℝ) (U : (ℕ → X) → X) (w v : ℕ → X) :
    genMInf η α U w v = α * kannanInf η U w v + (1 - α) * fisherInf η U w v := by rfl

@[grind =]
lemma genMInf_etaExtend [NeZero η] (α : ℝ) (U : (ℕ → X) → X) (u v : Fin η → X) :
    genMInf η α U (etaExtend u) (etaExtend v) = genMFin α (restrictEta U) u v := by
  simp

/-- Three-term Banach–Kannan–Fisher combination $\mathcal{M}'^*_{\mathcal{U}_\eta}(u, v) =
\alpha B^*_{\mathcal{U}_\eta}(u, v) + 2 \gamma K^*_{\mathcal{U}_\eta}(u, v) +
2 \delta F^*_{\mathcal{U}_\eta}(u, v)$ on finite tuples. -/
def genMPrimeFin [NeZero η] (α γ δ : ℝ) (T : (Fin η → X) → X) (u v : Fin η → X) : ℝ :=
  α * banachFin u v + 2 * γ * kannanFin T u v + 2 * δ * fisherFin T u v

lemma genMPrimeFin_def [NeZero η] (α γ δ : ℝ) (T : (Fin η → X) → X) :
    genMPrimeFin α γ δ T =
      fun u v ↦ α * banachFin u v + 2 * γ * kannanFin T u v + 2 * δ * fisherFin T u v := by rfl

@[simp, grind =]
lemma genMPrimeFin_apply [NeZero η] (α γ δ : ℝ) (T : (Fin η → X) → X) (u v : Fin η → X) :
    genMPrimeFin α γ δ T u v =
      α * banachFin u v + 2 * γ * kannanFin T u v + 2 * δ * fisherFin T u v := by rfl

lemma genMPrimeFin_nonneg [NeZero η] {α γ δ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (T : (Fin η → X) → X) (u v : Fin η → X) : 0 ≤ genMPrimeFin α γ δ T u v := by
  rw [genMPrimeFin_apply]
  have hb := banachFin_nonneg u v
  have hk := kannanFin_nonneg T u v
  have hf := fisherFin_nonneg T u v
  positivity

/-- Three-term Banach–Kannan–Fisher combination $\mathcal{M}'_{\mathcal{U}_\eta}(w, v) =
\alpha B_\eta(w, v) + 2 \gamma K_\eta(w, v) + 2 \delta F_\eta(w, v)$ on infinite tuples. -/
def genMPrimeInf (η : ℕ) [NeZero η] (α γ δ : ℝ) (U : (ℕ → X) → X) (w v : ℕ → X) : ℝ :=
  α * banachInf η w v + 2 * γ * kannanInf η U w v + 2 * δ * fisherInf η U w v

lemma genMPrimeInf_def (η : ℕ) [NeZero η] (α γ δ : ℝ) (U : (ℕ → X) → X) :
    genMPrimeInf η α γ δ U =
      fun w v ↦ α * banachInf η w v + 2 * γ * kannanInf η U w v + 2 * δ * fisherInf η U w v := by
  rfl

@[simp, grind =]
lemma genMPrimeInf_apply (η : ℕ) [NeZero η] (α γ δ : ℝ) (U : (ℕ → X) → X) (w v : ℕ → X) :
    genMPrimeInf η α γ δ U w v =
      α * banachInf η w v + 2 * γ * kannanInf η U w v + 2 * δ * fisherInf η U w v := by rfl

lemma genMPrimeInf_nonneg [NeZero η] {α γ δ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (U : (ℕ → X) → X) (w v : ℕ → X) : 0 ≤ genMPrimeInf η α γ δ U w v := by
  rw [genMPrimeInf_apply]
  have hb := banachInf_nonneg η w v
  have hk := kannanInf_nonneg η U w v
  have hf := fisherInf_nonneg η U w v
  positivity

@[grind =]
lemma genMPrimeInf_etaExtend [NeZero η] (α γ δ : ℝ) (U : (ℕ → X) → X) (u v : Fin η → X) :
    genMPrimeInf η α γ δ U (etaExtend u) (etaExtend v) =
      genMPrimeFin α γ δ (restrictEta U) u v := by
  simp

/-- Finite-dimensional $L^{\alpha^*}_\eta$ contraction (`f ∈ ℱ`, `β ∈ 𝔾_{1/2}`). -/
def IsLContraction [NeZero η] (f : ℝ → ℝ → ℝ → ℝ) (β : ℝ → ℝ) (T : (Fin η → X) → X) : Prop :=
  MemClassF f ∧ IsGeraghtyGen (1 / 2) β ∧
    ∀ u v : Fin η → X, dist (T u) (T v) ≤ β (genLFin f T u v) * genLFin f T u v

lemma isLContraction_def [NeZero η] (f : ℝ → ℝ → ℝ → ℝ) (β : ℝ → ℝ) (T : (Fin η → X) → X) :
    IsLContraction f β T = (MemClassF f ∧ IsGeraghtyGen (1 / 2) β ∧
      ∀ u v : Fin η → X, dist (T u) (T v) ≤ β (genLFin f T u v) * genLFin f T u v) := by rfl

@[simp, grind =]
lemma isLContraction_iff [NeZero η] {f : ℝ → ℝ → ℝ → ℝ} {β : ℝ → ℝ} {T : (Fin η → X) → X} :
    IsLContraction f β T ↔ MemClassF f ∧ IsGeraghtyGen (1 / 2) β ∧
      ∀ u v : Fin η → X, dist (T u) (T v) ≤ β (genLFin f T u v) * genLFin f T u v := by rfl

/-- Generalized infinite-dimensional $L^\alpha_\eta$ contraction (`f ∈ ℱ`, `β ∈ 𝔾_{1/2}`). -/
def IsGenLContraction (η : ℕ) [NeZero η] (f : ℝ → ℝ → ℝ → ℝ) (β : ℝ → ℝ)
    (U : (ℕ → X) → X) : Prop :=
  MemClassF f ∧ IsGeraghtyGen (1 / 2) β ∧
    ∀ u v : Fin η → X,
      dist (U (etaExtend u)) (U (etaExtend v)) ≤
        β (genLInf η f U (etaExtend u) (etaExtend v)) *
          genLInf η f U (etaExtend u) (etaExtend v)

lemma isGenLContraction_def (η : ℕ) [NeZero η] (f : ℝ → ℝ → ℝ → ℝ) (β : ℝ → ℝ)
    (U : (ℕ → X) → X) :
    IsGenLContraction η f β U = (MemClassF f ∧ IsGeraghtyGen (1 / 2) β ∧
      ∀ u v : Fin η → X,
        dist (U (etaExtend u)) (U (etaExtend v)) ≤
          β (genLInf η f U (etaExtend u) (etaExtend v)) *
            genLInf η f U (etaExtend u) (etaExtend v)) := by rfl

@[simp, grind =]
lemma isGenLContraction_iff [NeZero η] {f : ℝ → ℝ → ℝ → ℝ} {β : ℝ → ℝ} {U : (ℕ → X) → X} :
    IsGenLContraction η f β U ↔ MemClassF f ∧ IsGeraghtyGen (1 / 2) β ∧
      ∀ u v : Fin η → X,
        dist (U (etaExtend u)) (U (etaExtend v)) ≤
          β (genLInf η f U (etaExtend u) (etaExtend v)) *
            genLInf η f U (etaExtend u) (etaExtend v) := by rfl

/-- Exact bridge between infinite- and finite-dimensional $L^\alpha_\eta$ contractions. -/
theorem isGenLContraction_iff_fin [NeZero η] {f : ℝ → ℝ → ℝ → ℝ} {β : ℝ → ℝ} {U : (ℕ → X) → X} :
    IsGenLContraction η f β U ↔ IsLContraction f β (restrictEta (η := η) U) := by
  simp [IsGenLContraction, IsLContraction]

/-- Finite-dimensional $H^{\alpha^*}_\eta$ contraction (`α ∈ [0, 1]`, `β ∈ 𝔾_{1/2}`). -/
def IsHContraction [NeZero η] (α : ℝ) (β : ℝ → ℝ) (T : (Fin η → X) → X) : Prop :=
  0 ≤ α ∧ α ≤ 1 ∧ IsGeraghtyGen (1 / 2) β ∧
    ∀ u v : Fin η → X, dist (T u) (T v) ≤ β (genMFin α T u v) * genMFin α T u v

lemma isHContraction_def [NeZero η] (α : ℝ) (β : ℝ → ℝ) (T : (Fin η → X) → X) :
    IsHContraction α β T = (0 ≤ α ∧ α ≤ 1 ∧ IsGeraghtyGen (1 / 2) β ∧
      ∀ u v : Fin η → X, dist (T u) (T v) ≤ β (genMFin α T u v) * genMFin α T u v) := by rfl

@[simp, grind =]
lemma isHContraction_iff [NeZero η] {α : ℝ} {β : ℝ → ℝ} {T : (Fin η → X) → X} :
    IsHContraction α β T ↔ 0 ≤ α ∧ α ≤ 1 ∧ IsGeraghtyGen (1 / 2) β ∧
      ∀ u v : Fin η → X, dist (T u) (T v) ≤ β (genMFin α T u v) * genMFin α T u v := by rfl

/-- Generalized infinite-dimensional $H^\alpha_\eta$ contraction (`α ∈ [0, 1]`, `β ∈ 𝔾_{1/2}`). -/
def IsGenHContraction (η : ℕ) [NeZero η] (α : ℝ) (β : ℝ → ℝ) (U : (ℕ → X) → X) : Prop :=
  0 ≤ α ∧ α ≤ 1 ∧ IsGeraghtyGen (1 / 2) β ∧
    ∀ u v : Fin η → X,
      dist (U (etaExtend u)) (U (etaExtend v)) ≤
        β (genMInf η α U (etaExtend u) (etaExtend v)) *
          genMInf η α U (etaExtend u) (etaExtend v)

lemma isGenHContraction_def (η : ℕ) [NeZero η] (α : ℝ) (β : ℝ → ℝ) (U : (ℕ → X) → X) :
    IsGenHContraction η α β U = (0 ≤ α ∧ α ≤ 1 ∧ IsGeraghtyGen (1 / 2) β ∧
      ∀ u v : Fin η → X,
        dist (U (etaExtend u)) (U (etaExtend v)) ≤
          β (genMInf η α U (etaExtend u) (etaExtend v)) *
            genMInf η α U (etaExtend u) (etaExtend v)) := by rfl

@[simp, grind =]
lemma isGenHContraction_iff [NeZero η] {α : ℝ} {β : ℝ → ℝ} {U : (ℕ → X) → X} :
    IsGenHContraction η α β U ↔ 0 ≤ α ∧ α ≤ 1 ∧ IsGeraghtyGen (1 / 2) β ∧
      ∀ u v : Fin η → X,
        dist (U (etaExtend u)) (U (etaExtend v)) ≤
          β (genMInf η α U (etaExtend u) (etaExtend v)) *
            genMInf η α U (etaExtend u) (etaExtend v) := by rfl

/-- Exact bridge between infinite- and finite-dimensional $H^\alpha_\eta$ contractions. -/
theorem isGenHContraction_iff_fin [NeZero η] {α : ℝ} {β : ℝ → ℝ} {U : (ℕ → X) → X} :
    IsGenHContraction η α β U ↔ IsHContraction α β (restrictEta (η := η) U) := by
  simp [IsGenHContraction, IsHContraction]

/-- Finite-dimensional $\mathcal{C}_\eta$ contraction (`α, γ, δ ≥ 0`, `α + 2γ + 2δ = 1`,
`β ∈ 𝔾_{1/2}`). -/
def IsCContraction [NeZero η] (α γ δ : ℝ) (β : ℝ → ℝ) (T : (Fin η → X) → X) : Prop :=
  0 ≤ α ∧ 0 ≤ γ ∧ 0 ≤ δ ∧ α + 2 * γ + 2 * δ = 1 ∧ IsGeraghtyGen (1 / 2) β ∧
    ∀ u v : Fin η → X,
      dist (T u) (T v) ≤ β (genMPrimeFin α γ δ T u v) * genMPrimeFin α γ δ T u v

lemma isCContraction_def [NeZero η] (α γ δ : ℝ) (β : ℝ → ℝ) (T : (Fin η → X) → X) :
    IsCContraction α γ δ β T =
      (0 ≤ α ∧ 0 ≤ γ ∧ 0 ≤ δ ∧ α + 2 * γ + 2 * δ = 1 ∧ IsGeraghtyGen (1 / 2) β ∧
        ∀ u v : Fin η → X,
          dist (T u) (T v) ≤ β (genMPrimeFin α γ δ T u v) * genMPrimeFin α γ δ T u v) := by rfl

@[simp, grind =]
lemma isCContraction_iff [NeZero η] {α γ δ : ℝ} {β : ℝ → ℝ} {T : (Fin η → X) → X} :
    IsCContraction α γ δ β T ↔
      0 ≤ α ∧ 0 ≤ γ ∧ 0 ≤ δ ∧ α + 2 * γ + 2 * δ = 1 ∧ IsGeraghtyGen (1 / 2) β ∧
        ∀ u v : Fin η → X,
          dist (T u) (T v) ≤ β (genMPrimeFin α γ δ T u v) * genMPrimeFin α γ δ T u v := by rfl

/-- Generalized infinite-dimensional $\mathcal{C}_\eta$ contraction (`α, γ, δ ≥ 0`,
`α + 2γ + 2δ = 1`, `β ∈ 𝔾_{1/2}`). -/
def IsGenCContraction (η : ℕ) [NeZero η] (α γ δ : ℝ) (β : ℝ → ℝ) (U : (ℕ → X) → X) : Prop :=
  0 ≤ α ∧ 0 ≤ γ ∧ 0 ≤ δ ∧ α + 2 * γ + 2 * δ = 1 ∧ IsGeraghtyGen (1 / 2) β ∧
    ∀ u v : Fin η → X,
      dist (U (etaExtend u)) (U (etaExtend v)) ≤
        β (genMPrimeInf η α γ δ U (etaExtend u) (etaExtend v)) *
          genMPrimeInf η α γ δ U (etaExtend u) (etaExtend v)

lemma isGenCContraction_def (η : ℕ) [NeZero η] (α γ δ : ℝ) (β : ℝ → ℝ) (U : (ℕ → X) → X) :
    IsGenCContraction η α γ δ β U =
      (0 ≤ α ∧ 0 ≤ γ ∧ 0 ≤ δ ∧ α + 2 * γ + 2 * δ = 1 ∧ IsGeraghtyGen (1 / 2) β ∧
        ∀ u v : Fin η → X,
          dist (U (etaExtend u)) (U (etaExtend v)) ≤
            β (genMPrimeInf η α γ δ U (etaExtend u) (etaExtend v)) *
              genMPrimeInf η α γ δ U (etaExtend u) (etaExtend v)) := by rfl

@[simp, grind =]
lemma isGenCContraction_iff [NeZero η] {α γ δ : ℝ} {β : ℝ → ℝ} {U : (ℕ → X) → X} :
    IsGenCContraction η α γ δ β U ↔
      0 ≤ α ∧ 0 ≤ γ ∧ 0 ≤ δ ∧ α + 2 * γ + 2 * δ = 1 ∧ IsGeraghtyGen (1 / 2) β ∧
        ∀ u v : Fin η → X,
          dist (U (etaExtend u)) (U (etaExtend v)) ≤
            β (genMPrimeInf η α γ δ U (etaExtend u) (etaExtend v)) *
              genMPrimeInf η α γ δ U (etaExtend u) (etaExtend v) := by rfl

/-- Exact bridge between infinite- and finite-dimensional $\mathcal{C}_\eta$ contractions. -/
theorem isGenCContraction_iff_fin [NeZero η] {α γ δ : ℝ} {β : ℝ → ℝ} {U : (ℕ → X) → X} :
    IsGenCContraction η α γ δ β U ↔ IsCContraction α γ δ β (restrictEta (η := η) U) := by
  simp [IsGenCContraction, IsCContraction]

end CompositeContractions

end Papers.arxiv_2202_01067
