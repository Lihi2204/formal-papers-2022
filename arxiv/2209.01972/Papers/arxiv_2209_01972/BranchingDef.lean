module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Hillairet, Anthony Reveillac, "On
   the chaotic expansion for counting processes", arXiv:2209.01972,
   https://arxiv.org/abs/2209.01972, DOI: https://doi.org/10.1214/24-ejp1193. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01972.HawkesKernel
public import Papers.arxiv_2209_01972.FactorialIntegrals
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Predictable

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor

/-!
# Branching Representation Definitions, Measurability, and Filtrations

Formalizes the Section 5.1 branching definitions, window properties, measurability, and
adaptedness results of Hillairet and Réveillac, *On the chaotic expansion for counting processes*
(`arXiv:2209.01972`) under standard Lean axioms:

- Branching chain indicator kernel `branchingChainKernel`, generation counting processes
  $X_t^{(n)}$ (`branchingGenENN`, `branchingGen`), and total branching population process
  $X_t = \sum_{n=1}^\infty X_t^{(n)}$ (`branchingSumENN`, `branchingSum`).
- Self-exciting candidate intensity $\ell_t$ (`branchingIntensityENN`, `branchingIntensity`) and
  generation Stieltjes convolutions $\int_{(0, u]} \Phi(u - r)\,dX_r^{(m)}$
  (`branchingStieltjesGenENN`, `branchingStieltjesGen`).
- Generated filtration $\mathbb{F}^X$ (`branchingFiltration`), adaptedness of generation and total
  processes to `natFiltration` and `branchingFiltration`, and the inclusion
  `branchingFiltration_le_natFiltration`.

## Main declarations

- `Papers.«arxiv-2209.01972».branchingChainKernel`, `Papers.«arxiv-2209.01972».branchingGenENN`,
  `Papers.«arxiv-2209.01972».branchingGen`, `Papers.«arxiv-2209.01972».branchingSumENN`,
  `Papers.«arxiv-2209.01972».branchingSum`, `Papers.«arxiv-2209.01972».branchingIntensityENN`,
  `Papers.«arxiv-2209.01972».branchingIntensity`, `Papers.«arxiv-2209.01972».branchingFiltration`,
  `Papers.«arxiv-2209.01972».branchingStieltjesGenENN`,
  `Papers.«arxiv-2209.01972».branchingStieltjesGen`.

## Source correspondence

- `main.tex`:
  - `\label{defintion:definitinHawkes}`, `\label{eq:X1}`, `\label{eq:Xn}`, `\label{eq:X}`,
    `\label{eq:lambda}`: `branchingChainKernel`, `branchingGen`, `branchingSum`,
    `branchingIntensity`, `branchingFiltration`, `branchingStieltjesGen`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2209_01972

/-! ### 1. Parameterized Configuration Sums and Window Measurability -/

/-- Joint measurability of `a ↦ Fin.snoc (u a) (v a)` on `SpaceX` tuples. -/
theorem measurable_snoc_fn {α : Type*} [MeasurableSpace α] {m : ℕ}
    {u : α → Fin m → SpaceX} {v : α → SpaceX} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a : α ↦ Fin.snoc (α := fun _ ↦ SpaceX) (u a) (v a) := by
  refine Measurable.of_eval fun j ↦ ?_
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
  · convert (measurable_pi_apply i).comp hu using 1; funext a; simp
  · convert hv using 1; funext a; simp

private lemma measurable_init_fn {α : Type*} [MeasurableSpace α] {k : ℕ}
    {u : α → Fin (k + 1) → SpaceX} (hu : Measurable u) :
    Measurable fun a : α ↦ Fin.init (u a) :=
  Measurable.of_eval fun i ↦ (measurable_pi_apply i.castSucc).comp hu

private lemma measurable_tsum_pts_prod {X : Type*} [MeasurableSpace X]
    {g : X × SpaceX → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun p : X × ConfigX ↦ ∑' y : p.2.pts, g (p.1, y.1) := by
  let R : ℕ → Set SpaceX := fun k ↦ rectTM (k : ℝ≥0) (k : ℝ≥0)
  let A : ℕ → Set SpaceX := disjointed R
  have hAm (k : ℕ) : MeasurableSet (A k) :=
    MeasurableSet.disjointed (fun j ↦ measurableSet_rectTM (j : ℝ≥0) (j : ℝ≥0)) k
  have hAb (k : ℕ) : Bornology.IsBounded (A k) :=
    (isBounded_rectTM (k : ℝ≥0) (k : ℝ≥0)).subset (disjointed_subset R k)
  have hcov : (⋃ k : ℕ, A k) = Set.univ := by
    rw [iUnion_disjointed]; ext ⟨t, θ⟩
    simp only [mem_iUnion, mem_univ, iff_true, R, mem_rectTM_iff]
    obtain ⟨n₁, hn₁⟩ := exists_nat_ge t; obtain ⟨n₂, hn₂⟩ := exists_nat_ge θ
    exact ⟨max n₁ n₂, hn₁.trans (Nat.cast_le.mpr (le_max_left _ _)),
      hn₂.trans (Nat.cast_le.mpr (le_max_right _ _))⟩
  have heq : (fun p : X × ConfigX ↦ ∑' y : p.2.pts, g (p.1, y.1)) =
      fun p ↦ ∑' k : ℕ, ∑' y : ↑(p.2.pts ∩ A k), g (p.1, y.1) := funext fun ⟨a, ω⟩ ↦ by
    have hga : Measurable fun y : SpaceX ↦ g (a, y) :=
      hg.comp (measurable_const.prodMk measurable_id)
    rw [← ω.lintegral_toMeasure hga, ← Measure.restrict_univ (μ := ω.toMeasure), ← hcov,
      lintegral_iUnion hAm (disjoint_disjointed R)]
    refine tsum_congr fun k ↦ ?_
    rw [← ω.toMeasure_window (hAm k), PointConfig.lintegral_toMeasure _ hga]
    exact (Equiv.subtypeEquivRight (p := (· ∈ (ω.window (A k)).pts))
      (q := (· ∈ ω.pts ∩ A k)) fun y ↦ by rw [PointConfig.pts_window]).tsum_eq
      fun y ↦ g (a, y.1)
  rw [heq]; exact Measurable.tsum fun k ↦ measurable_tsum_window_prod (hAb k) (hAm k) hg

private lemma measurable_tsum_distinctTuples_aux {α : Type*} [MeasurableSpace α] (m : ℕ) :
    ∀ {k : ℕ} {F : α × (Fin k → SpaceX) × (Fin m → SpaceX) × ConfigX → ℝ≥0∞},
      Measurable F → Measurable fun p : (α × (Fin k → SpaceX)) × ConfigX ↦
        ∑' x : distinctTuples m p.2.pts, F (p.1.1, p.1.2, x.1, p.2.eraseSet (Set.range x.1)) := by
  induction m with
  | zero =>
    intro k F hF
    convert hF.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_const (a := (Fin.elim0 : Fin 0 → SpaceX))).prodMk measurable_snd))) using 1
    funext ⟨⟨a, u⟩, ω⟩
    rw [tsum_eq_single ⟨Fin.elim0, by simp [distinctTuples_zero]⟩
      fun v hv ↦ False.elim (hv (Subtype.ext (funext fun i ↦ Fin.elim0 i)))]
    simp [Set.range_eq_empty]
  | succ m ih =>
    intro k F hF
    let F' : α × (Fin (k + 1) → SpaceX) × (Fin m → SpaceX) × ConfigX → ℝ≥0∞ :=
      fun q ↦ F (q.1, Fin.init q.2.1, Fin.snoc q.2.2.1 (q.2.1 (Fin.last k)), q.2.2.2)
    have hF' : Measurable F' := hF.comp (measurable_fst.prodMk
      ((measurable_init_fn (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snoc_fn (measurable_fst.comp (measurable_snd.comp measurable_snd))
          ((measurable_pi_apply (Fin.last k)).comp (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
    let mapG : ((α × (Fin k → SpaceX)) × ConfigX) × SpaceX →
        (α × (Fin (k + 1) → SpaceX)) × ConfigX :=
      fun q ↦ ((q.1.1.1, Fin.snoc q.1.1.2 q.2), q.1.2.erasePt q.2)
    have hmapG : Measurable mapG :=
      ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snoc_fn (measurable_snd.comp (measurable_fst.comp measurable_fst))
          measurable_snd)).prodMk
        (measurable_erasePt_pair.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    have hg : Measurable fun q : ((α × (Fin k → SpaceX)) × ConfigX) × SpaceX ↦
        ∑' x : distinctTuples m (q.1.2.erasePt q.2).pts,
          F (q.1.1.1, q.1.1.2, Fin.snoc x.1 q.2,
            (q.1.2.erasePt q.2).eraseSet (Set.range x.1)) := by
      convert (ih hF').comp hmapG using 1
      funext ⟨⟨⟨a, u⟩, ω⟩, y⟩; refine tsum_congr fun x ↦ ?_
      dsimp only [F', mapG, Function.comp_apply]; rw [Fin.init_snoc, Fin.snoc_last]
    convert (measurable_tsum_pts_prod hg).comp (measurable_id.prodMk measurable_snd) using 1
    funext ⟨⟨a, u⟩, ω⟩
    exact tsum_distinctTuples_succ_eq ω (fun z η ↦ F (a, u, z, η))

/-- Joint measurability of `(a, ω) ↦ ∑' x : distinctTuples m ω.pts, F (a, x.1)` for
measurable `F`. -/
theorem measurable_tsum_distinctTuples_param {α : Type*} [MeasurableSpace α] (m : ℕ)
    {F : α × (Fin m → SpaceX) → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun p : α × ConfigX ↦ ∑' x : distinctTuples m p.2.pts, F (p.1, x.1) :=
  (measurable_tsum_distinctTuples_aux m (k := 0)
    (F := fun q : α × (Fin 0 → SpaceX) × (Fin m → SpaceX) × ConfigX ↦ F (q.1, q.2.2.1))
    (hF.comp (measurable_fst.prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd))))).comp
    ((measurable_fst.prodMk (measurable_const (a := (Fin.elim0 : Fin 0 → SpaceX)))).prodMk
      measurable_snd)

/-- Restricting `ω` to a window `W` leaves a `distinctTuples m` sum unchanged when every tuple on
which `G` is nonzero takes values in `W`. -/
theorem tsum_distinctTuples_window_eq (m : ℕ) (W : Set SpaceX) (ω : ConfigX)
    (G : (Fin m → SpaceX) → ℝ≥0∞) (hG : ∀ x : Fin m → SpaceX, G x ≠ 0 → Set.range x ⊆ W) :
    (∑' x : distinctTuples m (ω.window W).pts, G x.1) =
      ∑' x : distinctTuples m ω.pts, G x.1 := by
  let ι : distinctTuples m (ω.window W).pts → distinctTuples m ω.pts :=
    fun x ↦ ⟨x.1, distinctTuples_mono m (by simp [PointConfig.pts_window]) x.2⟩
  have hι : Function.Injective ι := by
    rintro ⟨x₁, _⟩ ⟨x₂, _⟩ h
    exact Subtype.ext (congrArg (Subtype.val : distinctTuples m ω.pts → _) h)
  refine hι.tsum_eq (f := fun x : distinctTuples m ω.pts ↦ G x.1) fun x hx ↦ ?_
  exact ⟨⟨x.1, mem_distinctTuples_iff.mpr ⟨(mem_distinctTuples_iff.mp x.2).1, by
    rw [PointConfig.pts_window]
    exact Set.subset_inter (mem_distinctTuples_iff.mp x.2).2 (hG x.1 hx)⟩⟩, Subtype.ext rfl⟩

/-- Restriction `PointConfig.window (Icc 0 t ×ˢ univ)` is measurable with respect to
`natFiltration t`. -/
theorem measurable_window_natFiltration (t : ℝ≥0) :
    Measurable[natFiltration t] (PointConfig.window (Icc 0 t ×ˢ (Set.univ : Set ℝ≥0))) := by
  rw [@measurable_pointConfig_iff ConfigX SpaceX (natFiltration t)]
  intro Λ hΛb hΛm
  let A : Set SpaceX := (Icc 0 t ×ˢ Set.univ) ∩ Λ
  have hAm : MeasurableSet A := (measurableSet_Icc.prod MeasurableSet.univ).inter hΛm
  have hm : Measurable[natFiltration t] (fun ω : ConfigX ↦ Nat.floor (canonN ω A).toReal) :=
    @Measurable.comp ConfigX ℝ≥0∞ ℕ (natFiltration t) inferInstance inferInstance _ _
      (Nat.measurable_floor.comp ENNReal.measurable_toReal)
      (measurable_canonN_apply_natFiltration hAm inter_subset_left)
  have heq : (fun ω : ConfigX ↦ ((ω.window (Icc 0 t ×ˢ Set.univ)).pts ∩ Λ).ncard) =
      fun ω : ConfigX ↦ Nat.floor (canonN ω A).toReal := funext fun ω ↦ by
    have hfin : (ω.pts ∩ A).Finite := ω.finite_inter (hΛb.subset inter_subset_right)
    have hpts : (ω.window (Icc 0 t ×ˢ Set.univ)).pts ∩ Λ = ω.pts ∩ A := by
      rw [PointConfig.pts_window, Set.inter_assoc]
    have hcard : canonN ω A = (((ω.pts ∩ A).ncard : ℕ) : ℝ≥0∞) := by
      rw [canonN_def, ω.toMeasure_apply hAm, hfin.encard_eq_coe]; rfl
    rw [hpts, hcard]; simp
  rwa [heq]

/-- Lebesgue integral of `fun v : ℝ≥0 ↦ if 0 < v then g v else 0` against `nnvolume` equals the
set integral of `r ↦ g r.toNNReal` over `(0, ∞) ⊆ ℝ`. -/
theorem lintegral_nnvolume_eq_lintegral_Ioi {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ v : ℝ≥0, (if 0 < v then g v else 0) ∂nnvolume =
      ∫⁻ r in Ioi (0 : ℝ), g r.toNNReal := by
  let G : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator (fun r ↦ g r.toNNReal)
  have hGm : Measurable G := (hg.comp measurable_real_toNNReal).indicator measurableSet_Ioi
  have hcomp : (fun v : ℝ≥0 ↦ if 0 < v then g v else 0) = fun v : ℝ≥0 ↦ G (v : ℝ) :=
    funext fun v ↦ by
      by_cases hv : 0 < v
      · have hvr : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr hv
        simp [G, hv, hvr]
      · have hvr : ¬ (0 : ℝ) < (v : ℝ) := fun h ↦ hv (NNReal.coe_pos.mp h)
        simp [G, hv, hvr]
  rw [hcomp, ← lintegral_map hGm NNReal.continuous_coe.measurable, map_coe_nnvolume,
    lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ici_self : Ioi (0 : ℝ) ⊆ Ici 0)]

/-! ### 2. Branching Chain Kernels, Generations, Intensity, and Filtrations -/

/-- Indicator kernel of an ordered $n$-th generation Hawkes branching chain
$0 < v_1 \le v_2 \le \dots \le v_n$ with $\theta_1 \le \mu$ and
$\theta_{i+1} \le \Phi(v_{i+1} - v_i)$. -/
def branchingChainKernel (μ : ℝ) (Φ : ℝ → ℝ) : ∀ n : ℕ, (Fin n → SpaceX) → ℝ≥0∞
  | 0, _ => 0
  | m + 1, x => by
      classical
      exact if (0 : ℝ≥0) < (x 0).1 ∧ ((x 0).2 : ℝ) ≤ μ ∧
          ∀ i : Fin m, (x i.castSucc).1 ≤ (x i.succ).1 ∧
            ((x i.succ).2 : ℝ) ≤ Φ (((x i.succ).1 : ℝ) - ((x i.castSucc).1 : ℝ))
        then 1 else 0

@[simp, grind =] theorem branchingChainKernel_zero (μ : ℝ) (Φ : ℝ → ℝ) (x : Fin 0 → SpaceX) :
    branchingChainKernel μ Φ 0 x = 0 := (rfl)

theorem branchingChainKernel_succ (μ : ℝ) (Φ : ℝ → ℝ) (m : ℕ) (x : Fin (m + 1) → SpaceX) :
    branchingChainKernel μ Φ (m + 1) x = by
      classical
      exact if (0 : ℝ≥0) < (x 0).1 ∧ ((x 0).2 : ℝ) ≤ μ ∧
          ∀ i : Fin m, (x i.castSucc).1 ≤ (x i.succ).1 ∧
            ((x i.succ).2 : ℝ) ≤ Φ (((x i.succ).1 : ℝ) - ((x i.castSucc).1 : ℝ))
        then 1 else 0 := (rfl)

theorem branchingChainKernel_one (μ : ℝ) (Φ : ℝ → ℝ) (x : Fin 1 → SpaceX) :
    branchingChainKernel μ Φ 1 x = by
      classical
      exact if (0 : ℝ≥0) < (x 0).1 ∧ ((x 0).2 : ℝ) ≤ μ then 1 else 0 := by
  classical simp [branchingChainKernel_succ]

/-- Every `branchingChainKernel` takes values in `{0, 1}`. -/
theorem branchingChainKernel_eq_zero_or_one (μ : ℝ) (Φ : ℝ → ℝ) :
    ∀ (n : ℕ) (x : Fin n → SpaceX),
      branchingChainKernel μ Φ n x = 0 ∨ branchingChainKernel μ Φ n x = 1
  | 0, _ => Or.inl rfl
  | m + 1, x => by classical rw [branchingChainKernel_succ]; split_ifs <;> simp

/-- Last-step multiplicative factorization of `branchingChainKernel` along `Fin.snoc`. -/
theorem branchingChainKernel_snoc (μ : ℝ) (Φ : ℝ → ℝ) (k : ℕ)
    (z : Fin (k + 1) → SpaceX) (y : SpaceX) :
    branchingChainKernel μ Φ (k + 2) (Fin.snoc z y) =
      branchingChainKernel μ Φ (k + 1) z * by
        classical
        exact if (z (Fin.last k)).1 ≤ y.1 ∧
            (y.2 : ℝ) ≤ Φ ((y.1 : ℝ) - ((z (Fin.last k)).1 : ℝ))
          then 1 else 0 := by
  classical
  let w : Fin (k + 2) → SpaceX := Fin.snoc (α := fun _ ↦ SpaceX) z y
  change branchingChainKernel μ Φ (k + 2) w = _
  rw [branchingChainKernel_succ, branchingChainKernel_succ]
  have h0 : w 0 = z 0 := Fin.snoc_castSucc (α := fun _ ↦ SpaceX) y z 0
  have hall : (∀ i : Fin (k + 1),
      (w i.castSucc).1 ≤ (w i.succ).1 ∧
        ((w i.succ).2 : ℝ) ≤ Φ (((w i.succ).1 : ℝ) - ((w i.castSucc).1 : ℝ))) ↔
      (∀ j : Fin k, (z j.castSucc).1 ≤ (z j.succ).1 ∧
        ((z j.succ).2 : ℝ) ≤ Φ (((z j.succ).1 : ℝ) - ((z j.castSucc).1 : ℝ))) ∧
      ((z (Fin.last k)).1 ≤ y.1 ∧
        (y.2 : ℝ) ≤ Φ ((y.1 : ℝ) - ((z (Fin.last k)).1 : ℝ))) := by
    rw [Fin.forall_fin_succ']
    refine and_congr (forall_congr' fun j ↦ ?_) ?_
    · have hc : w (j.castSucc : Fin (k + 1)).castSucc = z j.castSucc :=
        Fin.snoc_castSucc (α := fun _ ↦ SpaceX) y z j.castSucc
      have hs : w (j.castSucc : Fin (k + 1)).succ = z j.succ :=
        Fin.snoc_castSucc (α := fun _ ↦ SpaceX) y z j.succ
      rw [hc, hs]
    · have hc : w (Fin.last k).castSucc = z (Fin.last k) :=
        Fin.snoc_castSucc (α := fun _ ↦ SpaceX) y z (Fin.last k)
      have hs : w (Fin.last k).succ = y := Fin.snoc_last (α := fun _ ↦ SpaceX) y z
      rw [hc, hs]
  rw [h0]
  by_cases h1 : (0 : ℝ≥0) < (z 0).1 ∧ ((z 0).2 : ℝ) ≤ μ
  · by_cases h2 : ∀ j : Fin k, (z j.castSucc).1 ≤ (z j.succ).1 ∧
        ((z j.succ).2 : ℝ) ≤ Φ (((z j.succ).1 : ℝ) - ((z j.castSucc).1 : ℝ)) <;>
      by_cases h3 : (z (Fin.last k)).1 ≤ y.1 ∧
        (y.2 : ℝ) ≤ Φ ((y.1 : ℝ) - ((z (Fin.last k)).1 : ℝ))
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1.1, h1.2, hall.mpr ⟨h2, h3⟩⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1.1, h1.2, h2⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd h3 h, mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h3 (hall.mp h.2.2).2),
        ite_eq_right_iff.mpr fun h ↦ False.elim (h3 h), mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h2 (hall.mp h.2.2).1),
        ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h.2.2), zero_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h2 (hall.mp h.2.2).1),
        ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h.2.2), zero_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h1 ⟨h.1, h.2.1⟩),
      ite_eq_right_iff.mpr fun h ↦ False.elim (h1 ⟨h.1, h.2.1⟩), zero_mul]

/-- Any tuple on which `branchingChainKernel μ Φ (m + 1)` is nonzero has positive initial time
and non-decreasing event times. -/
theorem monotone_fst_of_branchingChainKernel_ne_zero {μ : ℝ} {Φ : ℝ → ℝ} {m : ℕ}
    {x : Fin (m + 1) → SpaceX} (h : branchingChainKernel μ Φ (m + 1) x ≠ 0) :
    (0 : ℝ≥0) < (x 0).1 ∧ Monotone fun i : Fin (m + 1) ↦ (x i).1 := by
  classical
  rw [branchingChainKernel_succ] at h
  split_ifs at h with hc
  · exact ⟨hc.1, Fin.monotone_iff_le_succ.mpr fun i ↦ (hc.2.2 i).1⟩
  · exact absurd rfl h

/-- Measurability of `branchingChainKernel μ Φ n` for measurable `Φ`. -/
@[fun_prop] theorem measurable_branchingChainKernel (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    ∀ n : ℕ, Measurable (branchingChainKernel μ Φ n)
  | 0 => measurable_const
  | m + 1 => by
      classical
      have hm_coe : Measurable ((↑) : ℝ≥0 → ℝ) := NNReal.continuous_coe.measurable
      let E : Set (Fin (m + 1) → SpaceX) :=
        {x | (0 : ℝ≥0) < (x 0).1} ∩ ({x | ((x 0).2 : ℝ) ≤ μ} ∩
          ⋂ i : Fin m, {x | (x i.castSucc).1 ≤ (x i.succ).1} ∩
            {x | ((x i.succ).2 : ℝ) ≤ Φ (((x i.succ).1 : ℝ) - ((x i.castSucc).1 : ℝ))})
      have hEm : MeasurableSet E :=
        (measurableSet_lt measurable_const (measurable_fst.comp (measurable_pi_apply 0))).inter
          ((measurableSet_le (hm_coe.comp (measurable_snd.comp (measurable_pi_apply 0)))
            measurable_const).inter
            (MeasurableSet.iInter fun i ↦ (measurableSet_le
              (measurable_fst.comp (measurable_pi_apply i.castSucc))
              (measurable_fst.comp (measurable_pi_apply i.succ))).inter
              (measurableSet_le (hm_coe.comp (measurable_snd.comp (measurable_pi_apply i.succ)))
                (hΦ.comp ((hm_coe.comp (measurable_fst.comp (measurable_pi_apply i.succ))).sub
                  (hm_coe.comp (measurable_fst.comp (measurable_pi_apply i.castSucc))))))))
      have heq : branchingChainKernel μ Φ (m + 1) = E.indicator 1 := funext fun x ↦ by
        rw [branchingChainKernel_succ]
        have hmem : x ∈ E ↔ (0 : ℝ≥0) < (x 0).1 ∧ ((x 0).2 : ℝ) ≤ μ ∧
            ∀ i : Fin m, (x i.castSucc).1 ≤ (x i.succ).1 ∧
              ((x i.succ).2 : ℝ) ≤ Φ (((x i.succ).1 : ℝ) - ((x i.castSucc).1 : ℝ)) := by simp [E]
        split_ifs with hc
        · rw [indicator_of_mem (hmem.mpr hc), Pi.one_apply]
        · rw [indicator_of_notMem (fun hx ↦ hc (hmem.mp hx))]
      rw [heq]; exact measurable_const.indicator hEm

/-- Extended-nonnegative $n$-th generation counting process $X_t^{(n)}(\omega) \in [0, \infty]$. -/
def branchingGenENN (μ : ℝ) (Φ : ℝ → ℝ) : ℕ → ℝ≥0 → ConfigX → ℝ≥0∞
  | 0, _, _ => 0
  | m + 1, t, ω =>
      ∑' x : distinctTuples (m + 1) ω.pts,
        if (x.1 (Fin.last m)).1 ≤ t then branchingChainKernel μ Φ (m + 1) x.1 else 0

@[simp, grind =] theorem branchingGenENN_zero (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    branchingGenENN μ Φ 0 t ω = 0 := (rfl)

theorem branchingGenENN_succ (μ : ℝ) (Φ : ℝ → ℝ) (m : ℕ) (t : ℝ≥0) (ω : ConfigX) :
    branchingGenENN μ Φ (m + 1) t ω =
      ∑' x : distinctTuples (m + 1) ω.pts,
        if (x.1 (Fin.last m)).1 ≤ t then branchingChainKernel μ Φ (m + 1) x.1 else 0 := (rfl)

/-- Real-valued $n$-th generation counting process $X_t^{(n)}(\omega)$. -/
def branchingGen (μ : ℝ) (Φ : ℝ → ℝ) (n : ℕ) (t : ℝ≥0) (ω : ConfigX) : ℝ :=
  (branchingGenENN μ Φ n t ω).toReal

theorem branchingGen_def (μ : ℝ) (Φ : ℝ → ℝ) (n : ℕ) (t : ℝ≥0) (ω : ConfigX) :
    branchingGen μ Φ n t ω = (branchingGenENN μ Φ n t ω).toReal := (rfl)

@[simp, grind =] theorem branchingGen_zero (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    branchingGen μ Φ 0 t ω = 0 := by simp [branchingGen_def]

@[simp, grind =] theorem branchingGenENN_at_zero (μ : ℝ) (Φ : ℝ → ℝ) :
    ∀ (n : ℕ) (ω : ConfigX), branchingGenENN μ Φ n 0 ω = 0
  | 0, _ => rfl
  | m + 1, ω => by
      rw [branchingGenENN_succ]
      refine tsum_eq_zero_iff.mpr fun x ↦ ?_
      split_ifs with hle
      · by_contra hne
        obtain ⟨hpos, hmono⟩ := monotone_fst_of_branchingChainKernel_ne_zero hne
        exact (not_lt_of_ge (le_trans (hmono (Fin.zero_le (Fin.last m))) hle)) hpos
      · rfl

@[simp, grind =] theorem branchingGen_at_zero (μ : ℝ) (Φ : ℝ → ℝ) (n : ℕ) (ω : ConfigX) :
    branchingGen μ Φ n 0 ω = 0 := by simp [branchingGen_def]

theorem branchingGen_nonneg (μ : ℝ) (Φ : ℝ → ℝ) (n : ℕ) (t : ℝ≥0) (ω : ConfigX) :
    0 ≤ branchingGen μ Φ n t ω := ENNReal.toReal_nonneg

theorem branchingGenENN_mono (μ : ℝ) (Φ : ℝ → ℝ) (n : ℕ) (ω : ConfigX) :
    Monotone fun t : ℝ≥0 ↦ branchingGenENN μ Φ n t ω := by
  intro s t hst; dsimp only; rcases n with _ | m
  · exact le_rfl
  · rw [branchingGenENN_succ, branchingGenENN_succ]
    refine tsum_le_tsum fun x ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hst) h2
    · exact bot_le
    · exact le_rfl

theorem branchingGenENN_window (μ : ℝ) (Φ : ℝ → ℝ) (n : ℕ) {t s : ℝ≥0} (hts : t ≤ s)
    (ω : ConfigX) :
    branchingGenENN μ Φ n t (ω.window (Icc 0 s ×ˢ Set.univ)) = branchingGenENN μ Φ n t ω := by
  rcases n with _ | m
  · rfl
  · rw [branchingGenENN_succ, branchingGenENN_succ]
    refine tsum_distinctTuples_window_eq (m + 1) (Icc 0 s ×ˢ Set.univ) ω
      (fun x ↦ if (x (Fin.last m)).1 ≤ t then branchingChainKernel μ Φ (m + 1) x else 0)
      fun x hx ↦ ?_
    split_ifs at hx with hlast
    · obtain ⟨_, hmono⟩ := monotone_fst_of_branchingChainKernel_ne_zero hx
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨zero_le, (hmono (Fin.le_last i)).trans (hlast.trans hts)⟩, trivial⟩
    · exact absurd rfl hx

theorem branchingGen_window (μ : ℝ) (Φ : ℝ → ℝ) (n : ℕ) {t s : ℝ≥0} (hts : t ≤ s)
    (ω : ConfigX) :
    branchingGen μ Φ n t (ω.window (Icc 0 s ×ˢ Set.univ)) = branchingGen μ Φ n t ω := by
  rw [branchingGen_def, branchingGen_def, branchingGenENN_window μ Φ n hts ω]

/-- Extended-nonnegative total branching population process
$X_t(\omega) = \sum_{n=1}^\infty X_t^{(n)}(\omega) \in [0, \infty]$. -/
def branchingSumENN (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) : ℝ≥0∞ :=
  ∑' m : ℕ, branchingGenENN μ Φ (m + 1) t ω

theorem branchingSumENN_def (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    branchingSumENN μ Φ t ω = ∑' m : ℕ, branchingGenENN μ Φ (m + 1) t ω := (rfl)

/-- Real-valued total branching population process
$X_t(\omega) = \sum_{n=1}^\infty X_t^{(n)}(\omega)$. -/
def branchingSum (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) : ℝ :=
  (branchingSumENN μ Φ t ω).toReal

theorem branchingSum_def (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    branchingSum μ Φ t ω = (branchingSumENN μ Φ t ω).toReal := (rfl)

@[simp, grind =] theorem branchingSumENN_zero_time (μ : ℝ) (Φ : ℝ → ℝ) (ω : ConfigX) :
    branchingSumENN μ Φ 0 ω = 0 := by simp [branchingSumENN_def]

@[simp, grind =] theorem branchingSum_zero_time (μ : ℝ) (Φ : ℝ → ℝ) (ω : ConfigX) :
    branchingSum μ Φ 0 ω = 0 := by simp [branchingSum_def]

theorem branchingSum_nonneg (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    0 ≤ branchingSum μ Φ t ω := ENNReal.toReal_nonneg

theorem branchingSumENN_mono (μ : ℝ) (Φ : ℝ → ℝ) (ω : ConfigX) :
    Monotone fun t : ℝ≥0 ↦ branchingSumENN μ Φ t ω :=
  fun _ _ hst ↦ tsum_le_tsum fun m ↦ branchingGenENN_mono μ Φ (m + 1) ω hst

theorem branchingSumENN_window (μ : ℝ) (Φ : ℝ → ℝ) {t s : ℝ≥0} (hts : t ≤ s) (ω : ConfigX) :
    branchingSumENN μ Φ t (ω.window (Icc 0 s ×ˢ Set.univ)) = branchingSumENN μ Φ t ω := by
  simp_rw [branchingSumENN_def, branchingGenENN_window μ Φ _ hts ω]

theorem branchingSum_window (μ : ℝ) (Φ : ℝ → ℝ) {t s : ℝ≥0} (hts : t ≤ s) (ω : ConfigX) :
    branchingSum μ Φ t (ω.window (Icc 0 s ×ˢ Set.univ)) = branchingSum μ Φ t ω := by
  rw [branchingSum_def, branchingSum_def, branchingSumENN_window μ Φ hts ω]

/-- Extended-nonnegative self-exciting candidate intensity $\ell_t(\omega) \in [0, \infty]$. -/
def branchingIntensityENN (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) : ℝ≥0∞ :=
  ENNReal.ofReal μ + ∑' m : ℕ, ∑' x : distinctTuples (m + 1) ω.pts,
    if (x.1 (Fin.last m)).1 < t then
      ENNReal.ofReal (Φ ((t : ℝ) - ((x.1 (Fin.last m)).1 : ℝ))) *
        branchingChainKernel μ Φ (m + 1) x.1
    else 0

theorem branchingIntensityENN_def (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    branchingIntensityENN μ Φ t ω =
      ENNReal.ofReal μ + ∑' m : ℕ, ∑' x : distinctTuples (m + 1) ω.pts,
        if (x.1 (Fin.last m)).1 < t then
          ENNReal.ofReal (Φ ((t : ℝ) - ((x.1 (Fin.last m)).1 : ℝ))) *
            branchingChainKernel μ Φ (m + 1) x.1
        else 0 := (rfl)

/-- Real-valued self-exciting candidate intensity $\ell_t(\omega)$. -/
def branchingIntensity (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) : ℝ :=
  (branchingIntensityENN μ Φ t ω).toReal

theorem branchingIntensity_def (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    branchingIntensity μ Φ t ω = (branchingIntensityENN μ Φ t ω).toReal := (rfl)

theorem branchingIntensity_nonneg (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) (ω : ConfigX) :
    0 ≤ branchingIntensity μ Φ t ω := ENNReal.toReal_nonneg

theorem branchingIntensityENN_window (μ : ℝ) (Φ : ℝ → ℝ) {t s : ℝ≥0} (hts : t ≤ s)
    (ω : ConfigX) :
    branchingIntensityENN μ Φ t (ω.window (Icc 0 s ×ˢ Set.univ)) =
      branchingIntensityENN μ Φ t ω := by
  rw [branchingIntensityENN_def, branchingIntensityENN_def]; congr 1
  refine tsum_congr fun m ↦ tsum_distinctTuples_window_eq (m + 1) (Icc 0 s ×ˢ Set.univ) ω
    (fun x ↦ if (x (Fin.last m)).1 < t then
      ENNReal.ofReal (Φ ((t : ℝ) - ((x (Fin.last m)).1 : ℝ))) *
        branchingChainKernel μ Φ (m + 1) x
    else 0) fun x hx ↦ ?_
  split_ifs at hx with hlt
  · obtain ⟨_, hmono⟩ := monotone_fst_of_branchingChainKernel_ne_zero (right_ne_zero_of_mul hx)
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨zero_le, (hmono (Fin.le_last i)).trans (hlt.le.trans hts)⟩, trivial⟩
  · exact absurd rfl hx

@[fun_prop] theorem measurable_branchingGenENN_uncurry (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    ∀ n : ℕ, Measurable fun p : ℝ≥0 × ConfigX ↦ branchingGenENN μ Φ n p.1 p.2
  | 0 => measurable_const
  | m + 1 => by
      change Measurable fun p : ℝ≥0 × ConfigX ↦ ∑' x : distinctTuples (m + 1) p.2.pts,
        if (x.1 (Fin.last m)).1 ≤ p.1 then branchingChainKernel μ Φ (m + 1) x.1 else 0
      refine measurable_tsum_distinctTuples_param (α := ℝ≥0) (m + 1)
        (F := fun q ↦ if (q.2 (Fin.last m)).1 ≤ q.1 then
          branchingChainKernel μ Φ (m + 1) q.2 else 0) ?_
      have hlast : Measurable fun q : ℝ≥0 × (Fin (m + 1) → SpaceX) ↦ (q.2 (Fin.last m)).1 :=
        measurable_fst.comp ((measurable_pi_apply (Fin.last m)).comp measurable_snd)
      have hm_le : MeasurableSet {q : ℝ≥0 × (Fin (m + 1) → SpaceX) |
          (q.2 (Fin.last m)).1 ≤ q.1} := measurableSet_le hlast measurable_fst
      have h_ind : (fun q : ℝ≥0 × (Fin (m + 1) → SpaceX) ↦
          if (q.2 (Fin.last m)).1 ≤ q.1 then branchingChainKernel μ Φ (m + 1) q.2 else 0) =
          {q : ℝ≥0 × (Fin (m + 1) → SpaceX) | (q.2 (Fin.last m)).1 ≤ q.1}.indicator
            (fun q ↦ branchingChainKernel μ Φ (m + 1) q.2) := by
        funext ⟨t, x⟩; by_cases h : (x (Fin.last m)).1 ≤ t <;> simp [h]
      rw [h_ind]
      exact ((measurable_branchingChainKernel μ hΦ (m + 1)).comp measurable_snd).indicator hm_le

@[fun_prop] theorem measurable_branchingGenENN (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (n : ℕ) (t : ℝ≥0) : Measurable (branchingGenENN μ Φ n t) :=
  (measurable_branchingGenENN_uncurry μ hΦ n).comp (measurable_const.prodMk measurable_id)

@[fun_prop] theorem measurable_branchingGen (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (n : ℕ) (t : ℝ≥0) : Measurable (branchingGen μ Φ n t) :=
  ENNReal.measurable_toReal.comp (measurable_branchingGenENN μ hΦ n t)

@[fun_prop] theorem measurable_branchingSumENN_uncurry (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    Measurable fun p : ℝ≥0 × ConfigX ↦ branchingSumENN μ Φ p.1 p.2 :=
  Measurable.tsum fun m ↦ measurable_branchingGenENN_uncurry μ hΦ (m + 1)

@[fun_prop] theorem measurable_branchingSumENN (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (t : ℝ≥0) : Measurable (branchingSumENN μ Φ t) :=
  (measurable_branchingSumENN_uncurry μ hΦ).comp (measurable_const.prodMk measurable_id)

@[fun_prop] theorem measurable_branchingSum (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (t : ℝ≥0) : Measurable (branchingSum μ Φ t) :=
  ENNReal.measurable_toReal.comp (measurable_branchingSumENN μ hΦ t)

@[fun_prop] theorem measurable_branchingIntensityENN_uncurry (μ : ℝ) {Φ : ℝ → ℝ}
    (hΦ : Measurable Φ) :
    Measurable fun p : ℝ≥0 × ConfigX ↦ branchingIntensityENN μ Φ p.1 p.2 := by
  have hm_coe : Measurable ((↑) : ℝ≥0 → ℝ) := NNReal.continuous_coe.measurable
  have hts : Measurable fun p : ℝ≥0 × ConfigX ↦
      ∑' m : ℕ, ∑' x : distinctTuples (m + 1) p.2.pts,
        if (x.1 (Fin.last m)).1 < p.1 then
          ENNReal.ofReal (Φ ((p.1 : ℝ) - ((x.1 (Fin.last m)).1 : ℝ))) *
            branchingChainKernel μ Φ (m + 1) x.1
        else 0 := by
    refine Measurable.tsum fun m ↦ measurable_tsum_distinctTuples_param (α := ℝ≥0) (m + 1)
      (F := fun q ↦ if (q.2 (Fin.last m)).1 < q.1 then
        ENNReal.ofReal (Φ ((q.1 : ℝ) - ((q.2 (Fin.last m)).1 : ℝ))) *
          branchingChainKernel μ Φ (m + 1) q.2
      else 0) ?_
    have hlast : Measurable fun q : ℝ≥0 × (Fin (m + 1) → SpaceX) ↦ (q.2 (Fin.last m)).1 :=
      measurable_fst.comp ((measurable_pi_apply (Fin.last m)).comp measurable_snd)
    have hm_lt : MeasurableSet {q : ℝ≥0 × (Fin (m + 1) → SpaceX) | (q.2 (Fin.last m)).1 < q.1} :=
      measurableSet_lt hlast measurable_fst
    have hm_val : Measurable fun q : ℝ≥0 × (Fin (m + 1) → SpaceX) ↦
        ENNReal.ofReal (Φ ((q.1 : ℝ) - ((q.2 (Fin.last m)).1 : ℝ))) *
          branchingChainKernel μ Φ (m + 1) q.2 :=
      (ENNReal.measurable_ofReal.comp (hΦ.comp ((hm_coe.comp measurable_fst).sub
        (hm_coe.comp hlast)))).mul
        ((measurable_branchingChainKernel μ hΦ (m + 1)).comp measurable_snd)
    have h_ind : (fun q : ℝ≥0 × (Fin (m + 1) → SpaceX) ↦
        if (q.2 (Fin.last m)).1 < q.1 then
          ENNReal.ofReal (Φ ((q.1 : ℝ) - ((q.2 (Fin.last m)).1 : ℝ))) *
            branchingChainKernel μ Φ (m + 1) q.2
        else 0) =
        {q : ℝ≥0 × (Fin (m + 1) → SpaceX) | (q.2 (Fin.last m)).1 < q.1}.indicator
          (fun q ↦ ENNReal.ofReal (Φ ((q.1 : ℝ) - ((q.2 (Fin.last m)).1 : ℝ))) *
            branchingChainKernel μ Φ (m + 1) q.2) := by
      funext ⟨t, x⟩; by_cases h : (x (Fin.last m)).1 < t <;> simp [h]
    rw [h_ind]; exact hm_val.indicator hm_lt
  exact measurable_const.add hts

@[fun_prop] theorem measurable_branchingIntensityENN (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (t : ℝ≥0) : Measurable (branchingIntensityENN μ Φ t) :=
  (measurable_branchingIntensityENN_uncurry μ hΦ).comp (measurable_const.prodMk measurable_id)

@[fun_prop] theorem measurable_branchingIntensity (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (t : ℝ≥0) : Measurable (branchingIntensity μ Φ t) :=
  ENNReal.measurable_toReal.comp (measurable_branchingIntensityENN μ hΦ t)

/-- Natural `σ`-algebra $\mathcal{F}_t^X := \sigma(X_s, s \le t)$ generated by
`branchingSum μ Φ`. -/
@[instance_reducible]
def branchingFiltrationSigma (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) : MeasurableSpace ConfigX :=
  ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (branchingSum μ Φ s) inferInstance

/-- Generated filtration $\mathbb{F}^X = (\mathcal{F}_t^X)_{t \ge 0}$ of `branchingSum μ Φ` when
`Φ` is measurable (using `⊥` as totalized fallback otherwise). -/
def branchingFiltration (μ : ℝ) (Φ : ℝ → ℝ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace ConfigX) where
  seq t := by classical exact if Measurable Φ then branchingFiltrationSigma μ Φ t else ⊥
  mono' s t hst := by
    classical split_ifs
    · exact iSup₂_le fun u hu ↦ le_iSup₂_of_le u (hu.trans hst) le_rfl
    · exact le_rfl
  le' t := by
    classical split_ifs with hΦ
    · exact iSup₂_le fun s _ ↦ (measurable_branchingSum μ hΦ s).comap_le
    · exact bot_le

theorem branchingFiltration_apply (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) (t : ℝ≥0) :
    branchingFiltration μ Φ t = branchingFiltrationSigma μ Φ t := by
  change (by classical exact if Measurable Φ then branchingFiltrationSigma μ Φ t else ⊥) = _
  simp [hΦ]

/-- Every `branchingGen μ Φ n` is adapted to `natFiltration`. -/
theorem stronglyAdapted_branchingGen_natFiltration (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (n : ℕ) : StronglyAdapted natFiltration (branchingGen μ Φ n) := fun t ↦ by
  rw [show branchingGen μ Φ n t = branchingGen μ Φ n t ∘ PointConfig.window (Icc 0 t ×ˢ Set.univ)
    from funext fun ω ↦ (branchingGen_window μ Φ n le_rfl ω).symm]
  exact (measurable_branchingGen μ hΦ n t).stronglyMeasurable.comp_measurable
    (measurable_window_natFiltration t)

/-- `branchingSum μ Φ` is adapted to `natFiltration`. -/
theorem stronglyAdapted_branchingSum_natFiltration (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    StronglyAdapted natFiltration (branchingSum μ Φ) := fun t ↦ by
  rw [show branchingSum μ Φ t = branchingSum μ Φ t ∘ PointConfig.window (Icc 0 t ×ˢ Set.univ)
    from funext fun ω ↦ (branchingSum_window μ Φ le_rfl ω).symm]
  exact (measurable_branchingSum μ hΦ t).stronglyMeasurable.comp_measurable
    (measurable_window_natFiltration t)

theorem adapted_branchingSum_natFiltration (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    Adapted natFiltration (branchingSum μ Φ) :=
  (stronglyAdapted_branchingSum_natFiltration μ hΦ).adapted

/-- Inclusion $\mathcal{F}_t^X \subseteq \mathcal{F}_t^N$
(`branchingFiltration μ Φ t ≤ natFiltration t`). -/
theorem branchingFiltration_le_natFiltration (μ : ℝ) (Φ : ℝ → ℝ) (t : ℝ≥0) :
    branchingFiltration μ Φ t ≤ natFiltration t := by
  classical
  by_cases hΦ : Measurable Φ
  · rw [branchingFiltration_apply μ hΦ t]
    refine iSup₂_le fun s hst ↦ ?_
    have hm : Measurable[natFiltration t] (branchingSum μ Φ s) := by
      rw [show branchingSum μ Φ s = branchingSum μ Φ s ∘ PointConfig.window (Icc 0 t ×ˢ Set.univ)
        from funext fun ω ↦ (branchingSum_window μ Φ hst ω).symm]
      exact @Measurable.comp ConfigX ConfigX ℝ (natFiltration t) inferInstance inferInstance _ _
        (measurable_branchingSum μ hΦ s) (measurable_window_natFiltration t)
    exact hm.comap_le
  · change (if Measurable Φ then branchingFiltrationSigma μ Φ t else ⊥) ≤ natFiltration t
    simp [hΦ]

/-- `branchingSum μ Φ t` is measurable with respect to `branchingFiltration μ Φ t`. -/
theorem measurable_branchingSum_branchingFiltration (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (t : ℝ≥0) : Measurable[branchingFiltration μ Φ t] (branchingSum μ Φ t) := by
  rw [branchingFiltration_apply μ hΦ t, measurable_iff_comap_le]
  exact le_iSup₂_of_le t le_rfl le_rfl

/-- `branchingSum μ Φ` is adapted to its own filtration `branchingFiltration μ Φ`. -/
theorem stronglyAdapted_branchingSum (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    StronglyAdapted (branchingFiltration μ Φ) (branchingSum μ Φ) := fun t ↦
  (measurable_branchingSum_branchingFiltration μ hΦ t).stronglyMeasurable

theorem adapted_branchingSum (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    Adapted (branchingFiltration μ Φ) (branchingSum μ Φ) :=
  (stronglyAdapted_branchingSum μ hΦ).adapted

/-! ### 3. Generation Stieltjes Convolutions -/

/-- Extended-nonnegative generation Stieltjes convolution
$\int_{(0, u]} \Phi(u - r)\,dX_r^{(m)}(\omega) \in [0, \infty]$. -/
def branchingStieltjesGenENN (μ : ℝ) (Φ : ℝ → ℝ) : ℕ → ℝ≥0 → ConfigX → ℝ≥0∞
  | 0, _, _ => 0
  | k + 1, u, ω =>
      ∑' x : distinctTuples (k + 1) ω.pts,
        if (x.1 (Fin.last k)).1 ≤ u then
          ENNReal.ofReal (Φ ((u : ℝ) - ((x.1 (Fin.last k)).1 : ℝ))) *
            branchingChainKernel μ Φ (k + 1) x.1
        else 0

@[simp, grind =] theorem branchingStieltjesGenENN_zero (μ : ℝ) (Φ : ℝ → ℝ) (u : ℝ≥0)
    (ω : ConfigX) : branchingStieltjesGenENN μ Φ 0 u ω = 0 := (rfl)

theorem branchingStieltjesGenENN_succ (μ : ℝ) (Φ : ℝ → ℝ) (k : ℕ) (u : ℝ≥0) (ω : ConfigX) :
    branchingStieltjesGenENN μ Φ (k + 1) u ω =
      ∑' x : distinctTuples (k + 1) ω.pts,
        if (x.1 (Fin.last k)).1 ≤ u then
          ENNReal.ofReal (Φ ((u : ℝ) - ((x.1 (Fin.last k)).1 : ℝ))) *
            branchingChainKernel μ Φ (k + 1) x.1
        else 0 := (rfl)

/-- Real-valued generation Stieltjes convolution
$\int_{(0, u]} \Phi(u - r)\,dX_r^{(m)}(\omega)$. -/
def branchingStieltjesGen (μ : ℝ) (Φ : ℝ → ℝ) (m : ℕ) (u : ℝ≥0) (ω : ConfigX) : ℝ :=
  (branchingStieltjesGenENN μ Φ m u ω).toReal

theorem branchingStieltjesGen_def (μ : ℝ) (Φ : ℝ → ℝ) (m : ℕ) (u : ℝ≥0) (ω : ConfigX) :
    branchingStieltjesGen μ Φ m u ω = (branchingStieltjesGenENN μ Φ m u ω).toReal := (rfl)

@[simp, grind =] theorem branchingStieltjesGen_zero (μ : ℝ) (Φ : ℝ → ℝ) (u : ℝ≥0) (ω : ConfigX) :
    branchingStieltjesGen μ Φ 0 u ω = 0 := by simp [branchingStieltjesGen_def]

theorem branchingStieltjesGen_nonneg (μ : ℝ) (Φ : ℝ → ℝ) (m : ℕ) (u : ℝ≥0) (ω : ConfigX) :
    0 ≤ branchingStieltjesGen μ Φ m u ω := ENNReal.toReal_nonneg

@[fun_prop] theorem measurable_branchingStieltjesGenENN_uncurry (μ : ℝ) {Φ : ℝ → ℝ}
    (hΦ : Measurable Φ) :
    ∀ m : ℕ, Measurable fun p : ℝ≥0 × ConfigX ↦ branchingStieltjesGenENN μ Φ m p.1 p.2
  | 0 => measurable_const
  | k + 1 => by
      have hm_coe : Measurable ((↑) : ℝ≥0 → ℝ) := NNReal.continuous_coe.measurable
      refine measurable_tsum_distinctTuples_param (α := ℝ≥0) (k + 1)
        (F := fun q ↦ if (q.2 (Fin.last k)).1 ≤ q.1 then
          ENNReal.ofReal (Φ ((q.1 : ℝ) - ((q.2 (Fin.last k)).1 : ℝ))) *
            branchingChainKernel μ Φ (k + 1) q.2 else 0) ?_
      have hlast : Measurable fun q : ℝ≥0 × (Fin (k + 1) → SpaceX) ↦ (q.2 (Fin.last k)).1 :=
        measurable_fst.comp ((measurable_pi_apply (Fin.last k)).comp measurable_snd)
      have hm_le : MeasurableSet {q : ℝ≥0 × (Fin (k + 1) → SpaceX) |
          (q.2 (Fin.last k)).1 ≤ q.1} := measurableSet_le hlast measurable_fst
      have hm_val : Measurable fun q : ℝ≥0 × (Fin (k + 1) → SpaceX) ↦
          ENNReal.ofReal (Φ ((q.1 : ℝ) - ((q.2 (Fin.last k)).1 : ℝ))) *
            branchingChainKernel μ Φ (k + 1) q.2 :=
        (ENNReal.measurable_ofReal.comp (hΦ.comp ((hm_coe.comp measurable_fst).sub
          (hm_coe.comp hlast)))).mul
          ((measurable_branchingChainKernel μ hΦ (k + 1)).comp measurable_snd)
      have h_ind : (fun q : ℝ≥0 × (Fin (k + 1) → SpaceX) ↦
          if (q.2 (Fin.last k)).1 ≤ q.1 then
            ENNReal.ofReal (Φ ((q.1 : ℝ) - ((q.2 (Fin.last k)).1 : ℝ))) *
              branchingChainKernel μ Φ (k + 1) q.2 else 0) =
          {q : ℝ≥0 × (Fin (k + 1) → SpaceX) | (q.2 (Fin.last k)).1 ≤ q.1}.indicator
            (fun q ↦ ENNReal.ofReal (Φ ((q.1 : ℝ) - ((q.2 (Fin.last k)).1 : ℝ))) *
              branchingChainKernel μ Φ (k + 1) q.2) := by
        funext ⟨u, x⟩; by_cases h : (x (Fin.last k)).1 ≤ u <;> simp [h]
      rw [h_ind]; exact hm_val.indicator hm_le

@[fun_prop] theorem measurable_branchingStieltjesGenENN (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (m : ℕ) (u : ℝ≥0) : Measurable (branchingStieltjesGenENN μ Φ m u) :=
  (measurable_branchingStieltjesGenENN_uncurry μ hΦ m).comp (measurable_const.prodMk measurable_id)

@[fun_prop] theorem measurable_branchingStieltjesGen (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (m : ℕ) (u : ℝ≥0) : Measurable (branchingStieltjesGen μ Φ m u) :=
  ENNReal.measurable_toReal.comp (measurable_branchingStieltjesGenENN μ hΦ m u)

end Papers.arxiv_2209_01972
