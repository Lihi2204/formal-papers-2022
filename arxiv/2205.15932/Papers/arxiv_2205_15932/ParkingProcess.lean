module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Aldous, Alice Contat, Nicolas Curien,
   Olivier Hénard, "Parking on the infinite binary tree", arXiv:2205.15932,
   https://arxiv.org/abs/2205.15932, DOI: https://doi.org/10.1007/s00440-023-01189-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2205_15932.TutteSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.InfinitePi
/-!
# Parking Process on the Infinite Binary Tree, Phase Dichotomy, and Finite Parked Clusters

Lowest-cars-first parking on `𝔹 = List Bool` under i.i.d. arrivals `μ : Measure ℕ`: `binTreeGraph`,
`binShift`, `parkingMeasure`, visit counts/fluxes, phase dichotomy, expectations, & black clusters.

## Main declarations
* `Papers.arxiv_2205_15932.binTreeGraph`, `isTree_binTreeGraph`, `binShift`, `parkingMeasure`,
  `parkingVisits`, `parkingFlux`, `parkingVisits_eq`, `visitProb`, `voidProb`,
  `voidProb_eq_mu0_mul_sq`, `IsSubcritical`, `IsSupercritical`,
  `dichotomy_subcritical_supercritical`, `expectedVisits`, `expectedVisits_add_expectedArrival`,
  `voidProb_pos_of_isSubcritical`, `perturbMeasure`,
  `isSubcritical_of_isSubcritical_perturbMeasure`, `blackCluster`, `no_infinite_black_cluster`.

## Source correspondence
`ParkingBinary.tex` (arXiv:2205.15932): `\label{eq:recursive}`, `\label{eq:funda2}`.

## Formalization Notes
None.
-/
public section
open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal PowerSeries Sym2 Topology
namespace Papers.arxiv_2205_15932
private abbrev Cfg := List Bool → ℕ
/-- Simple graph on `List Bool` representing the infinite binary tree `𝔹`. -/
def binTreeGraph : SimpleGraph (List Bool) where
  Adj u v := (∃ b : Bool, v = u ++ [b]) ∨ (∃ b : Bool, u = v ++ [b])
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> simpa using congrArg List.length hb⟩
theorem binTreeGraph_adj {u v : List Bool} :
    binTreeGraph.Adj u v ↔ (∃ b : Bool, v = u ++ [b]) ∨ (∃ b : Bool, u = v ++ [b]) := by rfl
private lemma prefix_snoc_iff {w u : List Bool} {b} : w <+: u ++ [b] ↔ w <+: u ∨ w = u ++ [b] := by
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun h ↦ h.elim (·.trans (List.prefix_append _ _)) (· ▸ List.prefix_rfl)⟩
  induction t using List.reverseRecOn with
  | nil => rw [List.append_nil] at ht; exact Or.inr ht
  | append_singleton t' _ _ =>
    rw [← List.append_assoc] at ht; exact Or.inl ⟨t', by simpa using congrArg List.dropLast ht⟩
private def walkFromNil (u : List Bool) : binTreeGraph.Walk [] u :=
  List.reverseRecOn u .nil fun _ b p ↦ p.concat (binTreeGraph_adj.mpr (Or.inl ⟨b, rfl⟩))
private lemma support_walkFromNil {u w} (hw : w ∈ (walkFromNil u).support) : w <+: u := by
  induction u using List.reverseRecOn with
  | nil => exact (by simpa [walkFromNil] using hw : w = []) ▸ List.prefix_rfl
  | append_singleton _ _ ih =>
    simp only [walkFromNil, List.reverseRecOn_concat, SimpleGraph.Walk.support_concat,
      List.mem_append, List.mem_singleton] at hw; exact prefix_snoc_iff.mpr (hw.imp ih id)
private lemma crossing_mem {u x y b} (p : binTreeGraph.Walk x y) (hx : ¬(u ++ [b] <+: x))
    (hy : u ++ [b] <+: y) : s(u, u ++ [b]) ∈ p.edges ∧ u ∈ p.support ∧ u ++ [b] ∈ p.support := by
  induction p with
  | nil => exact (hx hy).elim
  | @cons x z _ hadj q ih =>
    by_cases hz : u ++ [b] <+: z
    · rcases binTreeGraph_adj.mp hadj with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · refine (prefix_snoc_iff.mp hz).elim (fun h ↦ (hx h).elim) fun heq ↦ ?_
        obtain rfl : x = u := by simpa using congrArg List.dropLast heq.symm
        obtain rfl : c = b := by simpa using heq.symm
        exact ⟨List.mem_cons_self, List.mem_cons_self, List.mem_cons_of_mem _ q.start_mem_support⟩
      · exact (hx (hz.trans (List.prefix_append z [c]))).elim
    · obtain ⟨h1, h2, h3⟩ := ih hz hy
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3⟩
/-- The infinite binary tree graph `binTreeGraph` is a connected acyclic tree. -/
theorem isTree_binTreeGraph : binTreeGraph.IsTree where
  connected := .mk fun u v ↦ (walkFromNil u).reachable.symm.trans (walkFromNil v).reachable
  isAcyclic := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr fun u v hadj ↦ by
    have hbr (x : List Bool) (b : Bool) : binTreeGraph.IsBridge s(x, x ++ [b]) :=
      SimpleGraph.isBridge_iff_forall_walk_mem_edges.mpr fun p ↦ (crossing_mem p
        (fun ⟨_, ht⟩ ↦ by simpa using congrArg List.length ht) List.prefix_rfl).1
    exact (binTreeGraph_adj.mp hadj).elim (fun ⟨b, h⟩ ↦ h ▸ hbr u b)
      fun ⟨b, h⟩ ↦ h ▸ Sym2.eq_swap ▸ hbr v b
/-- Subtree configuration shift `θ_v ω (u) = ω (v ++ u)` rerooting `𝔹` at vertex `v`. -/
def binShift (v : List Bool) (ω : List Bool → ℕ) : List Bool → ℕ := fun u ↦ ω (v ++ u)
@[simp] theorem binShift_apply (v u : List Bool) (ω : List Bool → ℕ) :
    binShift v ω u = ω (v ++ u) := by rfl
@[simp] theorem binShift_nil (ω : List Bool → ℕ) : binShift [] ω = ω := by rfl
theorem binShift_append (v w : List Bool) (ω : List Bool → ℕ) :
    binShift (v ++ w) ω = binShift w (binShift v ω) := by ext; simp [List.append_assoc]
theorem measurable_binShift (v : List Bool) : Measurable (binShift v) :=
  measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (v ++ u)
/-- Canonical i.i.d. car-arrival product measure `⨂_{u ∈ 𝔹} μ` on `List Bool → ℕ`. -/
noncomputable def parkingMeasure (μ : Measure ℕ) : Measure (List Bool → ℕ) :=
  Measure.infinitePi fun _ : List Bool ↦ μ
theorem parkingMeasure_def (μ : Measure ℕ) :
    parkingMeasure μ = Measure.infinitePi fun _ : List Bool ↦ μ := by rfl
instance instIsProbabilityMeasureParkingMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (parkingMeasure μ) := by rw [parkingMeasure_def]; infer_instance
theorem measurePreserving_eval_parkingMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (u : List Bool) : MeasurePreserving (fun ω : List Bool → ℕ ↦ ω u) (parkingMeasure μ) μ :=
  measurePreserving_eval_infinitePi (fun _ : List Bool ↦ μ) u
theorem iIndepFun_eval_parkingMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ProbabilityTheory.iIndepFun (fun u (ω : List Bool → ℕ) ↦ ω u) (parkingMeasure μ) :=
  ProbabilityTheory.iIndepFun_infinitePi (P := fun _ ↦ μ) (X := fun _ k ↦ k) fun _ ↦ measurable_id
theorem measurePreserving_binShift_parkingMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (v : List Bool) : MeasurePreserving (binShift v) (parkingMeasure μ) (parkingMeasure μ) :=
  ⟨measurable_binShift v, Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List Bool ↦ μ)
    (f := fun u ↦ v ++ u) fun _ _ h ↦ List.append_cancel_left h⟩
private lemma map_sum_shifts (μ : Measure ℕ) [IsProbabilityMeasure μ] {ι₁ ι₂ : Type*} [Fintype ι₁]
    [Fintype ι₂] (u : ι₁ → List Bool) (b : ι₂ → List Bool)
    (hinj : Function.Injective (Sum.elim u fun p : ι₂ × List Bool ↦ b p.1 ++ p.2)) :
    (parkingMeasure μ).map (fun ω ↦ (fun i ↦ ω (u i), fun j ↦ binShift (b j) ω)) =
      (Measure.pi fun _ : ι₁ ↦ μ).prod (Measure.pi fun _ : ι₂ ↦ parkingMeasure μ) := by
  let g : ι₂ × List Bool → List Bool := fun p ↦ b p.1 ++ p.2
  have hmΦ : Measurable fun ω : Cfg ↦ (fun i ↦ ω (u i), fun p ↦ ω (g p)) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (u i)).prodMk
      (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (g p))
  have hg : Function.Injective g := fun p₁ p₂ h ↦
    Sum.inr_injective (hinj (show Sum.elim u g (.inr p₁) = Sum.elim u g (.inr p₂) from h))
  have hu : Function.Injective u := fun i₁ i₂ h ↦
    Sum.inl_injective (hinj (show Sum.elim u g (.inl i₁) = Sum.elim u g (.inl i₂) from h))
  have hdisj : Disjoint (Set.range u) (Set.range g) := Set.disjoint_left.mpr fun _ ⟨i, hi⟩ ⟨p, hp⟩ ↦
    Sum.inl_ne_inr (hinj (show Sum.elim u g (.inl i) = Sum.elim u g (.inr p) from hi.trans hp.symm))
  rw [show (fun ω : Cfg ↦ (fun i ↦ ω (u i), fun j ↦ binShift (b j) ω)) = Prod.map id
      (MeasurableEquiv.curry ι₂ (List Bool) ℕ) ∘ fun ω ↦ (fun i ↦ ω (u i), fun p ↦ ω (g p))
      from rfl, ← Measure.map_map (measurable_id.prodMap (MeasurableEquiv.measurable _)) hmΦ,
    parkingMeasure_def, TauCeti.Probability.infinitePi_map_pair_comp _ hg hdisj,
    Measure.map_infinitePi_infinitePi_of_inj hu,
    ← Measure.map_prod_map _ _ measurable_id (MeasurableEquiv.measurable _), Measure.map_id,
    show (fun _ : ι₂ × List Bool ↦ μ) = fun p ↦ (fun _ : ι₂ ↦ fun _ : List Bool ↦ μ) p.1 p.2
      from rfl, Measure.infinitePi_map_curry (fun _ : ι₂ ↦ fun _ : List Bool ↦ μ),
    Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi]
theorem parkingMeasure_map_vertices_and_boundary (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {V B : Finset (List Bool)} (hpre : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ <+: b₂ → b₁ = b₂)
    (hdisj : ∀ b ∈ B, ∀ u ∈ V, ¬(b <+: u)) :
    (parkingMeasure μ).map (fun ω ↦ (fun u : V ↦ ω u.1, fun b : B ↦ binShift b.1 ω)) =
      (Measure.pi fun _ : V ↦ μ).prod (Measure.pi fun _ : B ↦ parkingMeasure μ) :=
  map_sum_shifts μ Subtype.val Subtype.val <| by
    rintro (u₁ | ⟨b₁, w₁⟩) (u₂ | ⟨b₂, w₂⟩) h; · exact congrArg Sum.inl (Subtype.ext h)
    · exact (hdisj b₂.1 b₂.2 u₁.1 u₁.2 ⟨w₂, h.symm⟩).elim
    · exact (hdisj b₁.1 b₁.2 u₂.1 u₂.2 ⟨w₁, h⟩).elim
    · obtain rfl : b₁ = b₂ := Subtype.ext <| (List.append_eq_append_iff.mp h).elim
        (fun ⟨t, hb, _⟩ ↦ hpre b₁.1 b₁.2 b₂.1 b₂.2 ⟨t, hb.symm⟩)
        fun ⟨t, hb, _⟩ ↦ (hpre b₂.1 b₂.2 b₁.1 b₁.2 ⟨t, hb.symm⟩).symm
      exact congrArg (fun w ↦ Sum.inr (b₁, w)) (List.append_cancel_left h)
theorem parkingMeasure_map_root_left_right (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (parkingMeasure μ).map (fun ω ↦ (ω [], binShift [false] ω, binShift [true] ω)) =
      μ.prod ((parkingMeasure μ).prod (parkingMeasure μ)) := by
  let b : Fin 2 → List Bool | 0 => [false] | 1 => [true]
  have hsum := map_sum_shifts μ (fun _ : Unit ↦ []) b <| by
    rintro (⟨⟩ | ⟨i₁, _⟩) (⟨⟩ | ⟨i₂, _⟩) h
    exacts [rfl, by fin_cases i₂ <;> simp [b] at h, by fin_cases i₁ <;> simp [b] at h,
      by fin_cases i₁ <;> fin_cases i₂ <;> cases h <;> rfl]
  rw [show (fun ω : Cfg ↦ (ω [], binShift [false] ω, binShift [true] ω)) = Prod.map
      (MeasurableEquiv.piUnique fun _ : Unit ↦ ℕ) (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ Cfg) ∘
      fun ω ↦ (fun _ : Unit ↦ ω [], fun j : Fin 2 ↦ binShift (b j) ω) from by
        funext ω; refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (ext; rfl),
    ← Measure.map_map ((MeasurableEquiv.measurable _).prodMap (MeasurableEquiv.measurable _))
      ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply []).prodMk
        (measurable_pi_iff.mpr fun j ↦ measurable_binShift (b j))), hsum,
    ← Measure.map_prod_map _ _ (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _),
    (measurePreserving_piUnique fun _ : Unit ↦ μ).map_eq,
    (measurePreserving_piFinTwo fun _ : Fin 2 ↦ parkingMeasure μ).map_eq]
/-- Number of cars visiting the root when parking is restricted to the first `k` generations. -/
def parkingRootTrunc : ℕ → (List Bool → ℕ) → ℕ
  | 0, ω => ω []
  | k + 1, ω => ω [] + (parkingRootTrunc k (binShift [false] ω) - 1) +
      (parkingRootTrunc k (binShift [true] ω) - 1)
@[simp] theorem parkingRootTrunc_zero (ω : List Bool → ℕ) : parkingRootTrunc 0 ω = ω [] := by rfl
theorem parkingRootTrunc_succ (k : ℕ) (ω : List Bool → ℕ) : parkingRootTrunc (k + 1) ω = ω [] +
    (parkingRootTrunc k (binShift [false] ω) - 1) +
    (parkingRootTrunc k (binShift [true] ω) - 1) := by rfl
private lemma rootTrunc_mono (ω : Cfg) : Monotone fun k ↦ parkingRootTrunc k ω :=
  monotone_nat_of_le_succ fun k ↦ by
    induction k generalizing ω with
    | zero => dsimp only [parkingRootTrunc]; omega
    | succ _ ih => exact add_le_add (add_le_add le_rfl (Nat.sub_le_sub_right
        (ih (binShift [false] ω)) 1)) (Nat.sub_le_sub_right (ih (binShift [true] ω)) 1)
private lemma rootTrunc_mono_cfg {ω₁ ω₂ : Cfg} (h : ω₁ ≤ ω₂) (k : ℕ) :
    parkingRootTrunc k ω₁ ≤ parkingRootTrunc k ω₂ := by
  induction k generalizing ω₁ ω₂ with
  | zero => exact h []
  | succ _ ih => exact add_le_add (add_le_add (h []) (Nat.sub_le_sub_right
      (ih fun u ↦ h ([false] ++ u)) 1)) (Nat.sub_le_sub_right (ih fun u ↦ h ([true] ++ u)) 1)
private lemma rootTrunc_congr {k} {ω₁ ω₂ : Cfg} (h : ∀ w : List Bool, w.length ≤ k → ω₁ w = ω₂ w) :
    parkingRootTrunc k ω₁ = parkingRootTrunc k ω₂ := by
  induction k generalizing ω₁ ω₂ with
  | zero => exact h [] (by simp)
  | succ _ ih =>
    rw [parkingRootTrunc, parkingRootTrunc, h [] (by simp),
      ih (ω₁ := binShift [false] ω₁) (ω₂ := binShift [false] ω₂) fun w hw ↦
        h (false :: w) (by simpa using Nat.succ_le_succ hw),
      ih (ω₁ := binShift [true] ω₁) (ω₂ := binShift [true] ω₂) fun w hw ↦
        h (true :: w) (by simpa using Nat.succ_le_succ hw)]
private lemma measurable_rootTrunc (k : ℕ) : Measurable (parkingRootTrunc k) := by
  induction k with
  | zero => exact measurable_pi_apply []
  | succ _ ih => exact (Measurable.of_discrete (f := fun p : ℕ × ℕ × ℕ ↦ p.1 + (p.2.1 - 1) +
      (p.2.2 - 1))).comp ((measurable_pi_apply []).prodMk ((ih.comp
        (measurable_binShift [false])).prodMk (ih.comp (measurable_binShift [true]))))
/-- Number of cars visiting vertex `u` when parking is restricted to generations `≤ n`. -/
def parkingVisitsTrunc (n : ℕ) (ω : List Bool → ℕ) (u : List Bool) : ℕ :=
  if u.length ≤ n then parkingRootTrunc (n - u.length) (binShift u ω) else 0
theorem parkingVisitsTrunc_def (n : ℕ) (ω : List Bool → ℕ) (u : List Bool) :
    parkingVisitsTrunc n ω u =
      if u.length ≤ n then parkingRootTrunc (n - u.length) (binShift u ω) else 0 := by rfl
@[simp] theorem parkingVisitsTrunc_nil_zero (ω : List Bool → ℕ) :
    parkingVisitsTrunc 0 ω [] = ω [] := by rfl
theorem parkingVisitsTrunc_of_length_eq {n : ℕ} (ω : List Bool → ℕ) {u : List Bool}
    (hu : u.length = n) : parkingVisitsTrunc n ω u = ω u := by simp [parkingVisitsTrunc_def, hu]
theorem parkingVisitsTrunc_of_length_lt {n : ℕ} (ω : List Bool → ℕ) {u : List Bool}
    (hu : u.length < n) : parkingVisitsTrunc n ω u = ω u +
      (parkingVisitsTrunc n ω (u ++ [false]) - 1) + (parkingVisitsTrunc n ω (u ++ [true]) - 1) := by
  simp only [parkingVisitsTrunc_def, hu.le, List.length_append, List.length_singleton,
    show u.length + 1 ≤ n from hu, ↓reduceIte, show n - u.length = (n - (u.length + 1)) + 1 by
    omega, parkingRootTrunc_succ, binShift_apply, List.append_nil, ← binShift_append]
private lemma visitsTrunc_of_le {n} (ω : Cfg) {u} (hu : u.length ≤ n) : parkingVisitsTrunc n ω u =
    ω u + (parkingVisitsTrunc n ω (u ++ [false]) - 1) +
      (parkingVisitsTrunc n ω (u ++ [true]) - 1) := by
  rcases eq_or_lt_of_le hu with rfl | hlt; exacts [by simp [parkingVisitsTrunc_def],
    parkingVisitsTrunc_of_length_lt ω hlt]
theorem parkingVisitsTrunc_binShift (n : ℕ) (v u : List Bool) (ω : List Bool → ℕ) :
    parkingVisitsTrunc n (binShift v ω) u = parkingVisitsTrunc (n + v.length) ω (v ++ u) := by
  simp only [parkingVisitsTrunc_def, List.length_append, ← binShift_append]
  by_cases h : u.length ≤ n <;> [simp [h, show v.length + u.length ≤ n + v.length by omega,
    show n + v.length - (v.length + u.length) = n - u.length by omega];
    simp [h, show ¬(v.length + u.length ≤ n + v.length) by omega]]
theorem monotone_parkingVisitsTrunc (ω : List Bool → ℕ) (u : List Bool) :
    Monotone fun n ↦ parkingVisitsTrunc n ω u := fun m n hmn ↦ by
  simp only [parkingVisitsTrunc_def]; split_ifs with hm hn
  exacts [rootTrunc_mono (binShift u ω) (Nat.sub_le_sub_right hmn u.length),
    (hn (hm.trans hmn)).elim, Nat.zero_le _, le_rfl]
theorem parkingVisitsTrunc_mono_config {ω₁ ω₂ : List Bool → ℕ} (h : ω₁ ≤ ω₂) (n : ℕ)
    (u : List Bool) : parkingVisitsTrunc n ω₁ u ≤ parkingVisitsTrunc n ω₂ u := by
  simp only [parkingVisitsTrunc_def]; split_ifs
  exacts [rootTrunc_mono_cfg (fun w ↦ h (u ++ w)) (n - u.length), le_rfl]
theorem parkingVisitsTrunc_congr_of_length_le {n : ℕ} {ω₁ ω₂ : List Bool → ℕ}
    (h : ∀ w : List Bool, w.length ≤ n → ω₁ w = ω₂ w) (u : List Bool) :
    parkingVisitsTrunc n ω₁ u = parkingVisitsTrunc n ω₂ u := by
  simp only [parkingVisitsTrunc_def]; split_ifs
  exacts [rootTrunc_congr fun w hw ↦ h (u ++ w) (by simp only [List.length_append]; omega), rfl]
theorem measurable_parkingVisitsTrunc (n : ℕ) (u : List Bool) :
    Measurable fun ω ↦ parkingVisitsTrunc n ω u := by
  simp only [parkingVisitsTrunc_def]; split_ifs
  exacts [(measurable_rootTrunc (n - u.length)).comp (measurable_binShift u), measurable_const]
/-- Total number of cars visiting vertex `u` in the lowest-cars-first parking process on `𝔹`. -/
noncomputable def parkingVisits (ω : List Bool → ℕ) (u : List Bool) : ℕ∞ :=
  ⨆ n : ℕ, (parkingVisitsTrunc n ω u : ℕ∞)
theorem parkingVisits_def (ω : List Bool → ℕ) (u : List Bool) :
    parkingVisits ω u = ⨆ n : ℕ, (parkingVisitsTrunc n ω u : ℕ∞) := by rfl
/-- Outgoing car flux `(X(u) - 1)_+` leaving vertex `u` downwards. -/
noncomputable def parkingFlux (ω : List Bool → ℕ) (u : List Bool) : ℕ∞ := parkingVisits ω u - 1
theorem parkingFlux_def (ω : List Bool → ℕ) (u : List Bool) :
    parkingFlux ω u = parkingVisits ω u - 1 := by rfl
/-- Predicate that vertex `u` remains empty after parking. -/
def IsVoid (ω : List Bool → ℕ) (u : List Bool) : Prop := parkingVisits ω u = 0
theorem isVoid_def (ω : List Bool → ℕ) (u : List Bool) : IsVoid ω u ↔ parkingVisits ω u = 0 := .rfl
/-- Predicate that vertex `u` is occupied by a parked car after parking. -/
def IsOccupied (ω : List Bool → ℕ) (u : List Bool) : Prop := 1 ≤ parkingVisits ω u
theorem isOccupied_def (ω : List Bool → ℕ) (u : List Bool) :
    IsOccupied ω u ↔ 1 ≤ parkingVisits ω u := .rfl
theorem parkingVisits_binShift (v u : List Bool) (ω : List Bool → ℕ) :
    parkingVisits (binShift v ω) u = parkingVisits ω (v ++ u) :=
  le_antisymm (iSup_le fun n ↦ parkingVisitsTrunc_binShift n v u ω ▸
      le_iSup (fun k ↦ (parkingVisitsTrunc k ω (v ++ u) : ℕ∞)) (n + v.length))
    (iSup_le fun m ↦ (Nat.cast_le.mpr (monotone_parkingVisitsTrunc ω (v ++ u)
      (Nat.le_add_right m v.length))).trans <| by
      dsimp only; rw [← parkingVisitsTrunc_binShift]
      exact le_iSup (fun k ↦ (parkingVisitsTrunc k (binShift v ω) u : ℕ∞)) m)
theorem parkingVisits_mono_config {ω₁ ω₂ : List Bool → ℕ} (h : ω₁ ≤ ω₂) (u : List Bool) :
    parkingVisits ω₁ u ≤ parkingVisits ω₂ u :=
  iSup_mono fun n ↦ Nat.cast_le.mpr (parkingVisitsTrunc_mono_config h n u)
private lemma natCast_le_iSup {a : ℕ → ℕ} {k : ℕ} :
    (k : ℕ∞) ≤ (⨆ n : ℕ, (a n : ℕ∞)) ↔ k = 0 ∨ ∃ n : ℕ, k ≤ a n := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | ⟨n, hn⟩); exacts [by simp,
    (Nat.cast_le.mpr hn).trans (le_iSup (fun m ↦ (a m : ℕ∞)) n)]⟩
  rcases eq_or_ne k 0 with rfl | hk; · exact Or.inl rfl
  refine Or.inr (Classical.not_forall_not.mp fun hlt ↦ ?_)
  have := Nat.cast_le.mp (h.trans (iSup_le fun n ↦
    Nat.cast_le.mpr (Nat.le_sub_one_of_lt (not_le.mp (hlt n))))); omega
theorem measurable_parkingVisits (u : List Bool) : Measurable fun ω ↦ parkingVisits ω u := by
  have hle (x : ℕ∞) : MeasurableSet {ω | parkingVisits ω u ≤ x} := by
    simp only [parkingVisits_def, iSup_le_iff, Set.ofPred_forall]
    exact .iInter fun n ↦ measurable_parkingVisitsTrunc n u
      (MeasurableSet.of_discrete (s := {k : ℕ | (k : ℕ∞) ≤ x}))
  refine measurable_to_countable' fun x ↦ ?_
  rw [show (fun ω ↦ parkingVisits ω u) ⁻¹' {x} = {ω | parkingVisits ω u ≤ x} ∩
      ⋂ y : {y : ℕ∞ // y < x}, {ω | parkingVisits ω u ≤ y.1}ᶜ by
    ext; simp only [mem_preimage, mem_singleton_iff, Set.mem_ofPred_eq, mem_inter_iff, mem_iInter,
      mem_compl_iff, not_le, Subtype.forall]; exact ⟨fun h ↦ ⟨h.le, fun _ hy ↦ h ▸ hy⟩,
        fun ⟨h1, h2⟩ ↦ le_antisymm h1 (not_lt.mp fun h ↦ (h2 _ h).ne rfl)⟩]
  exact (hle x).inter (.iInter fun y ↦ (hle y.1).compl)
theorem measurable_parkingFlux (u : List Bool) : Measurable fun ω ↦ parkingFlux ω u :=
  (Measurable.of_discrete (f := fun x : ℕ∞ ↦ x - 1)).comp (measurable_parkingVisits u)
private lemma iSup_sub_one (a : ℕ → ℕ) :
    (⨆ n : ℕ, ((a n - 1 : ℕ) : ℕ∞)) = (⨆ n : ℕ, (a n : ℕ∞)) - 1 := by
  simp only [ENat.natCast_sub, Nat.cast_one]; exact le_antisymm
    (iSup_le fun n ↦ tsub_le_tsub_right (le_iSup (fun k ↦ (a k : ℕ∞)) n) 1)
    (tsub_le_iff_right.mpr <| iSup_le fun n ↦
      le_tsub_add.trans (add_le_add (le_iSup (fun k ↦ (a k : ℕ∞) - 1) n) le_rfl))
private lemma iSup_shift {a : ℕ → ℕ} (ha : Monotone a) (d : ℕ) :
    (⨆ m : ℕ, (a (d + m) : ℕ∞)) = ⨆ n : ℕ, (a n : ℕ∞) :=
  le_antisymm (iSup_le fun m ↦ le_iSup (fun n ↦ (a n : ℕ∞)) (d + m))
    (iSup_le fun n ↦ (Nat.cast_le.mpr (ha (Nat.le_add_left n d))).trans
      (le_iSup (fun m ↦ (a (d + m) : ℕ∞)) n))
theorem parkingVisits_eq (ω : List Bool → ℕ) (u : List Bool) : parkingVisits ω u =
    (ω u : ℕ∞) + parkingFlux ω (u ++ [false]) + parkingFlux ω (u ++ [true]) := by
  let d := u.length + 1
  have hm (b : Bool) : Monotone fun m ↦ ((parkingVisitsTrunc (d + m) ω (u ++ [b]) - 1 : ℕ) : ℕ∞) :=
    fun _ _ h ↦ Nat.cast_le.mpr (Nat.sub_le_sub_right
      (monotone_parkingVisitsTrunc ω (u ++ [b]) (Nat.add_le_add_left h d)) 1)
  rw [parkingVisits_def, ← iSup_shift (monotone_parkingVisitsTrunc ω u) d,
    show (fun m : ℕ ↦ (parkingVisitsTrunc (d + m) ω u : ℕ∞)) = fun m ↦ (ω u : ℕ∞) +
      (((parkingVisitsTrunc (d + m) ω (u ++ [false]) - 1 : ℕ) : ℕ∞) +
        ((parkingVisitsTrunc (d + m) ω (u ++ [true]) - 1 : ℕ) : ℕ∞)) from funext fun _ ↦ by
      rw [parkingVisitsTrunc_of_length_lt ω (by omega)]; push_cast; rw [add_assoc],
    ← ENat.add_iSup, ← ENat.iSup_add_iSup_of_monotone (hm false) (hm true), iSup_sub_one,
    iSup_sub_one, iSup_shift (monotone_parkingVisitsTrunc ω (u ++ [false])) d,
    iSup_shift (monotone_parkingVisitsTrunc ω (u ++ [true])) d, add_assoc]; rfl
/-- Probability `p_k = P(X(∅) = k)` that exactly `k` cars visit the root. -/
noncomputable def visitProb (μ : Measure ℕ) (k : ℕ) : ℝ :=
  (parkingMeasure μ).real {ω | parkingVisits ω [] = (k : ℕ∞)}
theorem visitProb_def (μ : Measure ℕ) (k : ℕ) :
    visitProb μ k = (parkingMeasure μ).real {ω | parkingVisits ω [] = (k : ℕ∞)} := by rfl
/-- Void probability `p_∘ = p_0 = P(X(∅) = 0)` that the root remains empty. -/
noncomputable def voidProb (μ : Measure ℕ) : ℝ := visitProb μ 0
theorem voidProb_def (μ : Measure ℕ) : voidProb μ = visitProb μ 0 := by rfl
/-- Probability `p_• = p_1 = P(X(∅) = 1)` that the root is parked with zero outgoing flux. -/
noncomputable def zeroFluxClusterProb (μ : Measure ℕ) : ℝ := visitProb μ 1
theorem zeroFluxClusterProb_def (μ : Measure ℕ) : zeroFluxClusterProb μ = visitProb μ 1 := by rfl
theorem voidProb_eq_mu0_mul_sq (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    voidProb μ = μ.real {0} * (voidProb μ + zeroFluxClusterProb μ) ^ 2 := by
  let S : Set Cfg := {ω | parkingVisits ω [] ≤ 1}
  have hSm : MeasurableSet S := measurable_parkingVisits [] (MeasurableSet.of_discrete (s := Iic 1))
  have hS_real : (parkingMeasure μ).real S = voidProb μ + zeroFluxClusterProb μ := by
    rw [show S = {ω | parkingVisits ω [] = ((0 : ℕ) : ℕ∞)} ∪
        {ω | parkingVisits ω [] = ((1 : ℕ) : ℕ∞)} by
      ext ω; simp only [S, Set.mem_ofPred_eq, mem_union, Nat.cast_zero, Nat.cast_one]
      cases parkingVisits ω [] with | top => simp | coe _ => norm_cast; omega,
      measureReal_union (s₁ := {ω | parkingVisits ω [] = ((0 : ℕ) : ℕ∞)})
        (s₂ := {ω | parkingVisits ω [] = ((1 : ℕ) : ℕ∞)}) (Set.disjoint_left.mpr fun _ h0 h1 ↦ by
          rw [Set.mem_ofPred_eq] at h0 h1; rw [h0] at h1; norm_cast at h1)
        (measurable_parkingVisits [] (MeasurableSet.of_discrete (s := {(1 : ℕ∞)})))
        (measure_ne_top _ _) (measure_ne_top _ _)]; rfl
  have hprod : (parkingMeasure μ) {ω | parkingVisits ω [] = ((0 : ℕ) : ℕ∞)} =
      μ {0} * ((parkingMeasure μ) S * (parkingMeasure μ) S) := by
    rw [show {ω | parkingVisits ω [] = ((0 : ℕ) : ℕ∞)} =
        (fun ω : Cfg ↦ (ω [], binShift [false] ω, binShift [true] ω)) ⁻¹' ({0} ×ˢ (S ×ˢ S)) by
      ext ω; simp only [Set.mem_ofPred_eq, mem_preimage, mem_prod, mem_singleton_iff, S,
        Nat.cast_zero, parkingVisits_eq ω [], List.nil_append, parkingFlux_def,
        parkingVisits_binShift, List.append_nil, add_eq_zero, Nat.cast_eq_zero,
        tsub_eq_zero_iff_le]; tauto,
      ← Measure.map_apply ((measurable_pi_apply []).prodMk ((measurable_binShift [false]).prodMk
        (measurable_binShift [true]))) ((measurableSet_singleton 0).prod (hSm.prod hSm)),
      parkingMeasure_map_root_left_right, Measure.prod_prod, Measure.prod_prod]
  conv_lhs => rw [voidProb_def, visitProb_def, measureReal_def, hprod, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hS_real, ← sq]
/-- The arrival law `μ` is subcritical if `(2^n P(X(∅) > n))_{n ≥ 0}` is bounded above. -/
def IsSubcritical (μ : Measure ℕ) : Prop := BddAbove (Set.range fun n : ℕ ↦
  (2 : ℝ) ^ n * (parkingMeasure μ).real {ω | (n : ℕ∞) < parkingVisits ω []})
theorem isSubcritical_def (μ : Measure ℕ) : IsSubcritical μ ↔ BddAbove (Set.range fun n : ℕ ↦
    (2 : ℝ) ^ n * (parkingMeasure μ).real {ω | (n : ℕ∞) < parkingVisits ω []}) := Iff.rfl
/-- The arrival law `μ` is supercritical if a.s. every vertex of `𝔹` has infinitely many visits. -/
def IsSupercritical (μ : Measure ℕ) : Prop :=
  ∀ᵐ ω ∂parkingMeasure μ, ∀ u : List Bool, parkingVisits ω u = ⊤
theorem isSupercritical_def (μ : Measure ℕ) :
    IsSupercritical μ ↔ ∀ᵐ ω ∂parkingMeasure μ, ∀ u : List Bool, parkingVisits ω u = ⊤ := Iff.rfl
private lemma zero_of_real {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {s : Set α} (h : ν.real s = 0) : ν s = 0 := by rw [← ofReal_measureReal, h, ENNReal.ofReal_zero]
private lemma visits_append_sub_le (ω : Cfg) (v u : List Bool) :
    parkingVisits ω (v ++ u) - (u.length : ℕ∞) ≤ parkingVisits ω v := by
  induction u generalizing v with
  | nil => simp
  | cons b _ ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, ← tsub_tsub, ← List.singleton_append,
      ← List.append_assoc]
    refine (tsub_le_tsub_right (ih (v ++ [b])) 1).trans ?_
    rw [parkingVisits_eq ω v, parkingFlux_def, parkingFlux_def]; cases b
    exacts [(le_add_of_nonneg_left bot_le).trans (le_add_right le_rfl),
      le_add_of_nonneg_left bot_le]
/-- Dichotomy between subcritical exponential tail bounds and supercritical a.s. infinite visits. -/
theorem dichotomy_subcritical_supercritical (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsSubcritical μ ∨ IsSupercritical μ := by
  by_cases hsub : IsSubcritical μ; · exact Or.inl hsub
  let P := parkingMeasure μ; refine Or.inr ?_
  have hunb (k : ℕ) : ¬BddAbove (Set.range fun n : ℕ ↦
      (2 : ℝ) ^ n * P.real {ω | ((n + k : ℕ) : ℕ∞) < parkingVisits ω []}) := fun ⟨C, hC⟩ ↦ hsub
    ⟨max ((2 : ℝ) ^ k) ((2 : ℝ) ^ k * max C 0), by
      rintro _ ⟨m, rfl⟩; dsimp only; by_cases hmk : k ≤ m
      · rw [show m = m - k + k by omega, pow_add, mul_comm ((2 : ℝ) ^ (m - k)), mul_assoc]
        exact (mul_le_mul_of_nonneg_left ((hC ⟨m - k, rfl⟩).trans (le_max_left _ _))
          (by positivity)).trans (le_max_right _ _)
      · exact ((mul_le_of_le_one_right (by positivity) measureReal_le_one).trans
          (pow_le_pow_right₀ (by norm_num) (by omega))).trans (le_max_left _ _)⟩
  have hzero_le (k : ℕ) : P {ω | parkingVisits ω [] ≤ (k : ℕ∞)} = 0 := by
    have hreal_le (n : ℕ) : P.real {ω | parkingVisits ω [] ≤ (k : ℕ∞)} ≤
        Real.exp (-((2 : ℝ) ^ n * P.real {ω | ((n + k : ℕ) : ℕ∞) < parkingVisits ω []})) := by
      let S : Set Cfg := {ω | parkingVisits ω [] ≤ ((n + k : ℕ) : ℕ∞)}
      have hSm : MeasurableSet S :=
        measurable_parkingVisits [] (MeasurableSet.of_discrete (s := Iic ((n + k : ℕ) : ℕ∞)))
      let Ψ := fun ω : Cfg ↦ fun f : Fin n → Bool ↦ binShift (List.ofFn f) ω
      have hmΨ : Measurable Ψ := measurable_pi_iff.mpr fun f ↦ measurable_binShift (List.ofFn f)
      have hmapΨ : P.map Ψ = Measure.pi fun _ : Fin n → Bool ↦ P := by
        rw [show Ψ = Prod.snd ∘ fun ω ↦ (fun i : Empty ↦ ω i.elim, Ψ ω) from rfl,
          ← Measure.map_map measurable_snd ((measurable_pi_iff.mpr fun i ↦ i.elim).prodMk hmΨ),
          map_sum_shifts (ι₂ := Fin n → Bool) μ Empty.elim List.ofFn fun x y h ↦ by
            rcases x with i | p₁; · exact i.elim
            rcases y with j | p₂; · exact j.elim
            exact congrArg Sum.inr (Prod.ext (List.ofFn_injective (List.append_inj h (by simp)).1)
              (List.append_inj h (by simp)).2), measurePreserving_snd.map_eq]
      have hle1 : P.real {ω | parkingVisits ω [] ≤ (k : ℕ∞)} ≤ (P.real S) ^ (2 ^ n) :=
        (measureReal_mono (s₂ := Ψ ⁻¹' Set.pi Set.univ fun _ ↦ S) fun ω hω f _ ↦ by
          change parkingVisits (binShift (List.ofFn f) ω) [] ≤ ((n + k : ℕ) : ℕ∞)
          rw [parkingVisits_binShift, List.append_nil, Nat.cast_add, add_comm]
          exact tsub_le_iff_right.mp
            (by simpa using (visits_append_sub_le ω [] (List.ofFn f)).trans hω)).trans
          (by rw [measureReal_def, ← Measure.map_apply hmΨ (.pi (Set.to_countable _) fun _ _ ↦ hSm),
                hmapΨ, Measure.pi_pi, Finset.prod_const]; simp [measureReal_def])
      have hc := probReal_compl_eq_one_sub (μ := P) hSm
      rw [show Sᶜ = {ω | ((n + k : ℕ) : ℕ∞) < parkingVisits ω []} by ext ω; simp [S]] at hc
      refine hle1.trans ((pow_le_pow_left₀
        (b := Real.exp (-P.real {ω | ((n + k : ℕ) : ℕ∞) < parkingVisits ω []})) measureReal_nonneg
        (by linarith [Real.add_one_le_exp (-P.real {ω | ((n + k : ℕ) : ℕ∞) < parkingVisits ω []})])
        _).trans (le_of_eq ?_))
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    refine zero_of_real (le_antisymm (ge_of_tendsto' (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)) fun m ↦ ?_) measureReal_nonneg)
    obtain ⟨_, ⟨n, rfl⟩, hxn⟩ := not_bddAbove_iff.mp (hunb k) m
    exact (hreal_le n).trans (Real.exp_le_exp.mpr
      (by dsimp only [Function.comp_apply] at hxn ⊢; linarith))
  refine ae_all_iff.mpr fun u ↦ by simpa only [parkingVisits_binShift, List.append_nil] using
    (measurePreserving_binShift_parkingMeasure μ u).quasiMeasurePreserving.ae (show ∀ᵐ ω ∂P,
      parkingVisits ω [] = ⊤ by
      rw [ae_iff, show {ω | ¬parkingVisits ω [] = ⊤} = ⋃ k : ℕ, {ω | parkingVisits ω [] ≤ k} by
        ext ω; simp only [Set.mem_ofPred_eq, mem_iUnion]; cases parkingVisits ω [] with
        | top => simp | coe k => exact ⟨fun _ ↦ ⟨k, le_rfl⟩, fun _ ↦ ENat.natCast_ne_top k⟩]
      exact measure_iUnion_null hzero_le)
private lemma tail_le_of_isSubcritical {μ} (h : IsSubcritical μ) : ∃ C : ℝ, ∀ n : ℕ,
    (parkingMeasure μ).real {ω | (n : ℕ∞) < parkingVisits ω []} ≤ C * (1 / 2 : ℝ) ^ n := by
  obtain ⟨C, hC⟩ := h; refine ⟨max C 0, fun n ↦ ?_⟩
  rw [show (parkingMeasure μ).real {ω | (n : ℕ∞) < parkingVisits ω []} =
    (2 : ℝ) ^ n * (parkingMeasure μ).real {ω | (n : ℕ∞) < parkingVisits ω []} * (1 / 2 : ℝ) ^ n by
    rw [mul_comm ((2 : ℝ) ^ n), mul_assoc, ← mul_pow]; norm_num]
  exact mul_le_mul_of_nonneg_right ((hC ⟨n, rfl⟩).trans (le_max_left C 0)) (by positivity)
theorem ae_parkingVisits_lt_top_of_isSubcritical {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h : IsSubcritical μ) : ∀ᵐ ω ∂parkingMeasure μ, ∀ u : List Bool, parkingVisits ω u < ⊤ := by
  obtain ⟨C, hC⟩ := tail_le_of_isSubcritical h
  have hlim : Tendsto (fun n : ℕ ↦ C * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul C
  refine ae_all_iff.mpr fun u ↦ by simpa only [parkingVisits_binShift, List.append_nil] using
    (measurePreserving_binShift_parkingMeasure μ u).quasiMeasurePreserving.ae (show ∀ᵐ ω ∂_,
      parkingVisits ω [] < ⊤ by
      rw [ae_iff]; exact zero_of_real <| le_antisymm (ge_of_tendsto' hlim fun n ↦
        (measureReal_mono (s₁ := {ω | ¬parkingVisits ω [] < ⊤})
          (s₂ := {ω | (n : ℕ∞) < parkingVisits ω []}) fun _ hω ↦
            (lt_top_iff_ne_top.mpr (ENat.natCast_ne_top n)).trans_le (not_lt.mp hω)).trans (hC n))
        measureReal_nonneg)
theorem isSubcritical_iff_not_isSupercritical (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsSubcritical μ ↔ ¬IsSupercritical μ := by
  refine ⟨fun hsub hsup ↦ ?_, (dichotomy_subcritical_supercritical μ).resolve_right⟩
  have hf : ∀ᵐ _ : Cfg ∂parkingMeasure μ, False := by
    filter_upwards [ae_parkingVisits_lt_top_of_isSubcritical hsub, hsup] with _ h1 h2
    exact (h1 []).ne (h2 [])
  simp [ae_iff] at hf
theorem isSubcritical_of_prob_lt_top {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h : 0 < (parkingMeasure μ).real {ω | parkingVisits ω [] < ⊤}) : IsSubcritical μ :=
  (isSubcritical_iff_not_isSupercritical μ).mpr fun hsup ↦ by
    simp [measureReal_def, measure_mono_null (s := {ω | parkingVisits ω [] < ⊤})
      (t := {ω | ¬∀ u, parkingVisits ω u = ⊤}) (fun _ hω hall ↦ hω.ne (hall []))
      (ae_iff.mp hsup)] at h
private lemma hasSum_real_natCast {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {X : α → ℕ∞} (hX : Measurable X) (htop : P (X ⁻¹' {⊤}) = 0) :
    HasSum (fun k : ℕ ↦ P.real (X ⁻¹' {(k : ℕ∞)})) 1 := by
  let E : ℕ → Set α := fun k ↦ X ⁻¹' {(k : ℕ∞)}
  have htsum : ∑' k : ℕ, P (E k) = 1 := by
    rw [← measure_iUnion (f := E) (fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦ hij <|
      Nat.cast_injective (R := ℕ∞) (hi.symm.trans hj)) fun _ ↦ hX .of_discrete]
    have h1 := measure_union (μ := P) (s₁ := ⋃ k : ℕ, E k) (s₂ := X ⁻¹' {⊤})
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        rcases mem_iUnion.mp h1 with ⟨k, hk⟩; exact ENat.natCast_ne_top k (hk.symm.trans h2))
      (hX (MeasurableSet.of_discrete (s := {⊤})))
    rw [show (⋃ k : ℕ, E k) ∪ X ⁻¹' {⊤} = Set.univ by
      ext ω; simp only [E, mem_union, mem_iUnion, mem_preimage, mem_singleton_iff, mem_univ]
      cases X ω with | top => simp | coe k => exact iff_of_true (Or.inl ⟨k, rfl⟩) trivial,
      measure_univ, htop, add_zero] at h1; exact h1.symm
  have hs := ENNReal.hasSum_toReal (htsum ▸ ENNReal.one_ne_top)
  rwa [← ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _, htsum, ENNReal.toReal_one] at hs
theorem hasSum_visitProb_of_isSubcritical {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h : IsSubcritical μ) : HasSum (visitProb μ) 1 :=
  hasSum_real_natCast (parkingMeasure μ) (measurable_parkingVisits []) <|
    measure_mono_null (t := {ω | ¬∀ u, parkingVisits ω u < ⊤})
      (fun _ hω hall ↦ (hall []).ne hω) (ae_iff.mp (ae_parkingVisits_lt_top_of_isSubcritical h))
private lemma arrival_le_visit_tail (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    μ.real {n + 1} ≤ (parkingMeasure μ).real {ω | (n : ℕ∞) < parkingVisits ω []} := by
  conv_lhs => rw [← (measurePreserving_eval_parkingMeasure μ []).map_eq, measureReal_def,
    Measure.map_apply (measurable_pi_apply []) .of_discrete, ← measureReal_def]
  exact measureReal_mono fun ω (hω : ω [] = n + 1) ↦ (Nat.cast_lt.mpr
    (by omega : n < ω [])).trans_le (le_iSup (fun m ↦ (parkingVisitsTrunc m ω [] : ℕ∞)) 0)
theorem two_le_radius_pgfSeries_of_isSubcritical {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h : IsSubcritical μ) : (2 : ℝ≥0∞) ≤ (pgfSeries μ).radius := by
  obtain ⟨C, hC⟩ := h
  refine PowerSeries.le_radius_of_bound (f := pgfSeries μ) (max 1 (2 * max C 0)) (r := 2) fun k ↦ ?_
  rw [coeff_pgfSeries, Real.norm_of_nonneg measureReal_nonneg, NNReal.coe_ofNat]
  rcases k with _ | n; · simp [measureReal_le_one]
  exact ((mul_le_mul_of_nonneg_right (arrival_le_visit_tail μ n) (by positivity)).trans
    (le_of_eq (by rw [pow_succ]; ring))).trans
    ((mul_le_mul_of_nonneg_left ((hC ⟨n, rfl⟩).trans (le_max_left C 0)) (by positivity)).trans
      (le_max_right _ _))
/-- Expected number of visits `E[X(∅)] = ∑_{k ≥ 0} k p_k` at the root. -/
noncomputable def expectedVisits (μ : Measure ℕ) : ℝ := ∑' k : ℕ, (k : ℝ) * visitProb μ k
theorem expectedVisits_def (μ : Measure ℕ) :
    expectedVisits μ = ∑' k : ℕ, (k : ℝ) * visitProb μ k := by rfl
/-- Expected outgoing root flux `E[(X(∅) - 1)_+] = ∑_{k ≥ 0} (k - 1)_+ p_k`. -/
noncomputable def expectedFlux (μ : Measure ℕ) : ℝ := ∑' k : ℕ, ((k - 1 : ℕ) : ℝ) * visitProb μ k
theorem expectedFlux_def (μ : Measure ℕ) :
    expectedFlux μ = ∑' k : ℕ, ((k - 1 : ℕ) : ℝ) * visitProb μ k := by rfl
/-- Expected number of arriving cars `E[A] = ∑_{k ≥ 0} k μ({k})` at a vertex. -/
noncomputable def expectedArrival (μ : Measure ℕ) : ℝ := ∑' k : ℕ, (k : ℝ) * μ.real {k}
theorem expectedArrival_def (μ : Measure ℕ) :
    expectedArrival μ = ∑' k : ℕ, (k : ℝ) * μ.real {k} := by rfl
private lemma summable_mul_of_tail {a : ℕ → ℝ} (ha₀ : ∀ k, 0 ≤ a k) {C : ℝ}
    (ha : ∀ n : ℕ, a (n + 1) ≤ C * (1 / 2 : ℝ) ^ n) : Summable fun k : ℕ ↦ (k : ℝ) * a k :=
  ((hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).summable.mul_left
    (2 * C)).of_nonneg_of_le (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (ha₀ k)) fun
    | 0 => by simp
    | n + 1 => (mul_le_mul_of_nonneg_left ((ha n).trans (le_of_eq
        (show C * (1 / 2 : ℝ) ^ n = (2 * C) * (1 / 2 : ℝ) ^ (n + 1) by rw [pow_succ]; ring)))
        (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
theorem summable_expectedVisits_of_isSubcritical {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h : IsSubcritical μ) : Summable fun k : ℕ ↦ (k : ℝ) * visitProb μ k :=
  (tail_le_of_isSubcritical h).elim fun _ hC ↦ summable_mul_of_tail (fun _ ↦ measureReal_nonneg)
    fun n ↦ (measureReal_mono (s₁ := {ω | parkingVisits ω [] = ((n + 1 : ℕ) : ℕ∞)}) fun _ hω ↦ by
      rw [Set.mem_ofPred_eq] at hω ⊢; rw [hω]; norm_cast; omega).trans (hC n)
theorem summable_expectedArrival_of_isSubcritical {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h : IsSubcritical μ) : Summable fun k : ℕ ↦ (k : ℝ) * μ.real {k} :=
  (tail_le_of_isSubcritical h).elim fun _ hC ↦ summable_mul_of_tail (fun _ ↦ measureReal_nonneg)
    fun n ↦ (arrival_le_visit_tail μ n).trans (hC n)
private lemma summable_flux {μ} [IsProbabilityMeasure μ] (h : IsSubcritical μ) :
    Summable fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ) * visitProb μ k :=
  (summable_expectedVisits_of_isSubcritical h).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) fun k ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k 1)) measureReal_nonneg
private lemma expectedFlux_eq_sub {μ} [IsProbabilityMeasure μ] (h : IsSubcritical μ) :
    expectedFlux μ = expectedVisits μ - (1 - voidProb μ) := by
  have h1 := (summable_flux h).hasSum.add (hasSum_visitProb_of_isSubcritical h)
  have h2 := (summable_expectedVisits_of_isSubcritical h).hasSum.add (hasSum_ite_eq 0 (voidProb μ))
  linarith [h1.unique (h2.congr_fun fun | 0 => by simp [voidProb_def] | _ + 1 => by simp; ring),
    expectedFlux_def μ, expectedVisits_def μ]
private lemma lintegral_nat_toReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : Measurable X) (f : ℕ → ℕ)
    (hs : Summable fun k : ℕ ↦ (f k : ℝ) * P.real (X ⁻¹' {k})) :
    ∫⁻ ω, (f (X ω) : ℝ≥0∞) ∂P ≠ ⊤ ∧
      (∫⁻ ω, (f (X ω) : ℝ≥0∞) ∂P).toReal = ∑' k : ℕ, (f k : ℝ) * P.real (X ⁻¹' {k}) := by
  have heq : ∫⁻ ω, (f (X ω) : ℝ≥0∞) ∂P =
      ENNReal.ofReal (∑' k : ℕ, (f k : ℝ) * P.real (X ⁻¹' {k})) := by
    rw [← lintegral_map (Measurable.of_discrete (f := fun k ↦ (f k : ℝ≥0∞))) hX,
      lintegral_countable', ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) hs]
    exact tsum_congr fun k ↦ by rw [Measure.map_apply hX .of_discrete,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ofReal_measureReal]
  exact ⟨heq ▸ ENNReal.ofReal_ne_top, heq ▸ ENNReal.toReal_ofReal
    (tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)⟩
private lemma expectedVisits_eq_rde {μ} [IsProbabilityMeasure μ] (h : IsSubcritical μ) :
    expectedVisits μ = expectedArrival μ + 2 * expectedFlux μ := by
  let P := parkingMeasure μ; let vNat : Cfg → ℕ := fun ω ↦ (parkingVisits ω []).toNat
  have hmv : Measurable vNat := Measurable.of_discrete.comp (measurable_parkingVisits [])
  have hae : ∀ᵐ ω ∂P, (vNat ω : ℝ≥0∞) = (ω [] : ℝ≥0∞) + (((vNat (binShift [false] ω) - 1 : ℕ) :
      ℝ≥0∞) + ((vNat (binShift [true] ω) - 1 : ℕ) : ℝ≥0∞)) := by
    filter_upwards [ae_parkingVisits_lt_top_of_isSubcritical h] with ω hall
    have heq := parkingVisits_eq ω []; simp only [List.nil_append, parkingFlux_def] at heq
    rw [← ENat.natCast_toNat (hall []).ne, ← ENat.natCast_toNat (hall [false]).ne,
      ← ENat.natCast_toNat (hall [true]).ne] at heq
    have hnat : vNat ω = ω [] + (vNat (binShift [false] ω) - 1) + (vNat (binShift [true] ω) - 1) :=
      Nat.cast_injective (R := ℕ∞)
        (by simpa [vNat, parkingVisits_binShift, ENat.natCast_sub] using heq)
    simp [hnat, add_assoc]
  have hterm (f : ℕ → ℕ) (hf0 : f 0 = 0) :
      (fun k : ℕ ↦ (f k : ℝ) * P.real (vNat ⁻¹' {k})) = fun k : ℕ ↦ (f k : ℝ) * visitProb μ k := by
    ext (_ | m); exacts [by simp [hf0], congrArg (_ * P.real ·) (Set.ext fun _ ↦
      ENat.toNat_eq_iff (Nat.succ_ne_zero m))]
  have hsh (b : Bool) : ∫⁻ ω, ((vNat (binShift [b] ω) - 1 : ℕ) : ℝ≥0∞) ∂P =
      ∫⁻ ω, ((vNat ω - 1 : ℕ) : ℝ≥0∞) ∂P := (measurePreserving_binShift_parkingMeasure μ [b])
    |>.lintegral_comp ((Measurable.of_discrete (f := fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ≥0∞))).comp hmv)
  have hint : ∫⁻ ω, (vNat ω : ℝ≥0∞) ∂P = (∫⁻ k, (k : ℝ≥0∞) ∂μ) +
      ((∫⁻ ω, ((vNat ω - 1 : ℕ) : ℝ≥0∞) ∂P) + ∫⁻ ω, ((vNat ω - 1 : ℕ) : ℝ≥0∞) ∂P) := by
    rw [lintegral_congr_ae hae, lintegral_add_left (show Measurable fun a : Cfg ↦ (a [] : ℝ≥0∞)
        from Measurable.of_discrete.comp (measurable_pi_apply [])),
      lintegral_add_left (show Measurable fun a : Cfg ↦ ((vNat (binShift [false] a) - 1 : ℕ) : ℝ≥0∞)
        from (Measurable.of_discrete (f := fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ≥0∞))).comp
          (hmv.comp (measurable_binShift [false]))),
      hsh false, hsh true, (measurePreserving_eval_parkingMeasure μ []).lintegral_comp
        (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ≥0∞)))]
  have hIV := lintegral_nat_toReal P hmv (fun k ↦ k)
    ((hterm (fun k ↦ k) rfl).symm ▸ summable_expectedVisits_of_isSubcritical h)
  have hIA := lintegral_nat_toReal μ (X := fun k ↦ k) measurable_id (fun k ↦ k)
    (by simpa only [preimage_id'] using summable_expectedArrival_of_isSubcritical h)
  have hIF := lintegral_nat_toReal P hmv (· - 1) ((hterm (· - 1) rfl).symm ▸ summable_flux h)
  have hr := congrArg ENNReal.toReal hint; simp only [preimage_id'] at hIA
  rw [ENNReal.toReal_add hIA.1 (ENNReal.add_ne_top.mpr ⟨hIF.1, hIF.1⟩),
    ENNReal.toReal_add hIF.1 hIF.1, hIV.2, hIA.2, hIF.2, hterm (fun k ↦ k) rfl,
    hterm (· - 1) rfl, ← expectedVisits_def, ← expectedArrival_def, ← expectedFlux_def] at hr
  linarith
/-- Subcritical expectation identity `E[X(∅)] + E[A] = 2(1 - p_∘)`. -/
theorem expectedVisits_add_expectedArrival {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h : IsSubcritical μ) : expectedVisits μ + expectedArrival μ = 2 * (1 - voidProb μ) := by
  linarith [expectedVisits_eq_rde h, expectedFlux_eq_sub h]
theorem expectedFlux_add_expectedArrival {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h : IsSubcritical μ) : expectedFlux μ + expectedArrival μ = 1 - voidProb μ := by
  linarith [expectedVisits_add_expectedArrival h, expectedFlux_eq_sub h]
private lemma two_sub_le_tsum {p : ℕ → ℝ} (hp₀ : ∀ k, 0 ≤ p k) (hs1 : HasSum p 1)
    (hsm : Summable fun k : ℕ ↦ (k : ℝ) * p k) : 2 - 2 * p 0 - p 1 ≤ ∑' k : ℕ, (k : ℝ) * p k := by
  have hs := ((hsm.hasSum.add (hasSum_ite_eq 0 (2 * p 0))).add (hasSum_ite_eq 1 (p 1))).sub
    (hs1.mul_left 2)
  have hnn : 0 ≤ ∑' k : ℕ, (((k : ℝ) * p k + if k = 0 then 2 * p 0 else 0) +
      (if k = 1 then p 1 else 0) - 2 * p k) := tsum_nonneg fun
    | 0 => by simp
    | 1 => by simp; linarith
    | j + 2 => by have := hp₀ (j + 2); have := Nat.cast_nonneg (α := ℝ) j
                  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.reduceEqDiff, add_zero,
                    Nat.cast_add, Nat.cast_ofNat]; nlinarith
  linarith [hs.tsum_eq]
theorem voidProb_pos_of_isSubcritical {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : μ.real {0} + μ.real {1} < 1) (h : IsSubcritical μ) : 0 < voidProb μ := by
  refine lt_of_le_of_ne measureReal_nonneg fun hp0_eq ↦ ?_; have hp0 : voidProb μ = 0 := hp0_eq.symm
  have hsum_eq := expectedVisits_add_expectedArrival h; rw [hp0, sub_zero, mul_one] at hsum_eq
  have hX_lb := two_sub_le_tsum (p := visitProb μ) (fun _ ↦ measureReal_nonneg)
    (hasSum_visitProb_of_isSubcritical h) (summable_expectedVisits_of_isSubcritical h)
  have hA_lb := two_sub_le_tsum (fun _ ↦ measureReal_nonneg)
    ((hasSum_real_natCast μ (X := fun k : ℕ ↦ (k : ℕ∞)) .of_discrete
      (measure_mono_null (fun k (hk : (k : ℕ∞) = ⊤) ↦ ENat.natCast_ne_top k hk)
        measure_empty)).congr_fun fun k ↦ by congr 1; ext; simp)
    (summable_expectedArrival_of_isSubcritical h)
  rw [← voidProb_def, hp0, ← zeroFluxClusterProb_def, ← expectedVisits_def] at hX_lb
  rw [← expectedArrival_def] at hA_lb; have hsq := voidProb_eq_mu0_mul_sq μ
  rw [hp0, zero_add] at hsq; rcases mul_eq_zero.mp hsq.symm with hμ0 | hp1
  · linarith [show zeroFluxClusterProb μ ≤ 1 from measureReal_le_one]
  · linarith [sq_eq_zero_iff.mp hp1, show 0 ≤ μ.real {1} from measureReal_nonneg]
/-- Perturbed car-arrival measure shifting mass `ε` from `0` to `1`. -/
noncomputable def perturbMeasure (μ : Measure ℕ) (ε : ℝ) : Measure ℕ :=
  ENNReal.ofReal (μ.real {0} - ε) • Measure.dirac 0 +
    ENNReal.ofReal (μ.real {1} + ε) • Measure.dirac 1 + μ.restrict (Set.Ici 2)
theorem perturbMeasure_def (μ : Measure ℕ) (ε : ℝ) : perturbMeasure μ ε =
    ENNReal.ofReal (μ.real {0} - ε) • Measure.dirac 0 +
      ENNReal.ofReal (μ.real {1} + ε) • Measure.dirac 1 + μ.restrict (Set.Ici 2) := by rfl
theorem perturbMeasure_real_zero {μ : Measure ℕ} {ε : ℝ} (hε : ε ≤ μ.real {0}) :
    (perturbMeasure μ ε).real {0} = μ.real {0} - ε := by
  rw [measureReal_def, show (perturbMeasure μ ε) {0} = ENNReal.ofReal (μ.real {0} - ε) by
    simp [perturbMeasure_def, Measure.restrict_apply (measurableSet_singleton 0)],
    ENNReal.toReal_ofReal (sub_nonneg.mpr hε)]
theorem perturbMeasure_real_one {μ : Measure ℕ} {ε : ℝ} (hε₀ : 0 ≤ ε) :
    (perturbMeasure μ ε).real {1} = μ.real {1} + ε := by
  rw [measureReal_def, show (perturbMeasure μ ε) {1} = ENNReal.ofReal (μ.real {1} + ε) by
    simp [perturbMeasure_def, Measure.restrict_apply (measurableSet_singleton 1)],
    ENNReal.toReal_ofReal (add_nonneg measureReal_nonneg hε₀)]
theorem perturbMeasure_real_of_two_le (μ : Measure ℕ) (ε : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    (perturbMeasure μ ε).real {k} = μ.real {k} := by
  simp [measureReal_def, perturbMeasure_def, show k ≠ 0 by omega, show k ≠ 1 by omega,
    Measure.restrict_apply (measurableSet_singleton k), hk]
private lemma restrict_Ici_split (μ : Measure ℕ) (m : ℕ) :
    μ.restrict (Set.Ici m) = μ {m} • Measure.dirac m + μ.restrict (Set.Ici (m + 1)) := by
  rw [show Set.Ici m = {m} ∪ Set.Ici (m + 1) by ext; simp; omega,
    Measure.restrict_union (by simp) .of_discrete, Measure.restrict_singleton]
private noncomputable def perturbCoupling (μ : Measure ℕ) (ε : ℝ) : Measure (ℕ × ℕ) :=
  ENNReal.ofReal (μ.real {0} - ε) • Measure.dirac (0, 0) +
    ENNReal.ofReal ε • Measure.dirac (0, 1) + (μ.restrict (Set.Ici 1)).map fun k ↦ (k, k)
private lemma perturbCoupling_maps (μ : Measure ℕ) [IsProbabilityMeasure μ] {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ μ.real {0}) : IsProbabilityMeasure (perturbCoupling μ ε) ∧
      (perturbCoupling μ ε).map Prod.fst = μ ∧
      (perturbCoupling μ ε).map (fun p ↦ max p.1 p.2) = perturbMeasure μ ε := by
  have hν (f : ℕ × ℕ → ℕ) (hfd : (f ∘ fun k ↦ (k, k)) = id) :
      (perturbCoupling μ ε).map f = ENNReal.ofReal (μ.real {0} - ε) • Measure.dirac (f (0, 0)) +
        ENNReal.ofReal ε • Measure.dirac (f (0, 1)) + μ.restrict (Set.Ici 1) :=
    Measure.ext fun s _ ↦ by
      simp only [Measure.map_apply Measurable.of_discrete .of_discrete, perturbCoupling, add_apply,
        smul_apply, Measure.dirac_apply' _ .of_discrete, ← preimage_comp, hfd, preimage_id]; rfl
  have h1 : (perturbCoupling μ ε).map Prod.fst = μ := by
    have h0 := restrict_Ici_split μ 0
    rw [show Set.Ici 0 = Set.univ by ext; simp, Measure.restrict_univ] at h0
    rw [hν Prod.fst rfl, ← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr hε) hε₀, sub_add_cancel,
      ofReal_measureReal]; exact h0.symm
  refine ⟨(Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mp
    (by rwa [h1]), h1, ?_⟩
  rw [hν (fun p ↦ max p.1 p.2) (funext max_self), show max 0 0 = 0 from rfl,
    show max 0 1 = 1 from rfl, restrict_Ici_split μ 1, ← add_assoc,
    add_assoc (ENNReal.ofReal (μ.real {0} - ε) • _), ← add_smul, ← ofReal_measureReal (s := {1}),
    ← ENNReal.ofReal_add hε₀ measureReal_nonneg, add_comm ε, perturbMeasure_def]
theorem isProbabilityMeasure_perturbMeasure {μ : Measure ℕ} [IsProbabilityMeasure μ] {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ μ.real {0}) : IsProbabilityMeasure (perturbMeasure μ ε) :=
  (perturbCoupling_maps μ hε₀ hε).2.2 ▸ (Measure.isProbabilityMeasure_map_iff
    Measurable.of_discrete.aemeasurable).mpr (perturbCoupling_maps μ hε₀ hε).1
theorem perturbMeasure_standing {μ : Measure ℕ} {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ μ.real {0})
    (hμ : μ.real {0} + μ.real {1} < 1) :
    (perturbMeasure μ ε).real {0} + (perturbMeasure μ ε).real {1} < 1 := by
  rw [perturbMeasure_real_zero hε, perturbMeasure_real_one hε₀]; linarith
/-- Monotonicity of subcriticality under shifting mass `ε` from `0` to `1`. -/
theorem isSubcritical_of_isSubcritical_perturbMeasure {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ μ.real {0}) (hsub : IsSubcritical (perturbMeasure μ ε)) :
    IsSubcritical μ := by
  obtain ⟨hP, hmap₁, hmap₂⟩ := perturbCoupling_maps μ hε₀ hε
  let Q := Measure.infinitePi fun _ : List Bool ↦ perturbCoupling μ ε
  have hQ (g : ℕ × ℕ → ℕ) : Measurable (fun η : List Bool → ℕ × ℕ ↦ fun u ↦ g (η u)) ∧
      Q.map (fun η u ↦ g (η u)) = parkingMeasure ((perturbCoupling μ ε).map g) :=
    ⟨measurable_pi_iff.mpr fun u ↦ Measurable.of_discrete.comp (measurable_pi_apply u),
      Measure.infinitePi_map_pi _ (f := fun _ ↦ g) fun _ ↦ .of_discrete⟩
  obtain ⟨C, hC⟩ := hsub; refine ⟨C, fun _ ⟨n, hx⟩ ↦ hx ▸ (mul_le_mul_of_nonneg_left ?_
    (by positivity)).trans (hC ⟨n, rfl⟩)⟩
  have hmS : MeasurableSet {ω | (n : ℕ∞) < parkingVisits ω []} :=
    measurable_parkingVisits [] (MeasurableSet.of_discrete (s := Ioi (n : ℕ∞)))
  rw [← hmap₂, ← (hQ fun p ↦ max p.1 p.2).2, ← hmap₁, ← (hQ Prod.fst).2, measureReal_def,
    Measure.map_apply (hQ Prod.fst).1 hmS, measureReal_def,
    Measure.map_apply (hQ fun p ↦ max p.1 p.2).1 hmS, ← measureReal_def, ← measureReal_def]
  exact measureReal_mono fun _ hη ↦ lt_of_lt_of_le hη
    (parkingVisits_mono_config (fun _ ↦ le_max_left _ _) [])
/-- Connected component (black cluster) of occupied vertices containing `u` in `binTreeGraph`. -/
def blackCluster (ω : List Bool → ℕ) (u : List Bool) : Set (List Bool) :=
  {v | IsOccupied ω u ∧ IsOccupied ω v ∧
    ∃ p : binTreeGraph.Walk u v, ∀ w ∈ p.support, IsOccupied ω w}
theorem blackCluster_def (ω : List Bool → ℕ) (u : List Bool) : blackCluster ω u =
    {v | IsOccupied ω u ∧ IsOccupied ω v ∧
      ∃ p : binTreeGraph.Walk u v, ∀ w ∈ p.support, IsOccupied ω w} := by rfl
theorem mem_blackCluster_nil_iff {ω : List Bool → ℕ} {v : List Bool} :
    v ∈ blackCluster ω [] ↔ ∀ w : List Bool, w <+: v → IsOccupied ω w := by
  refine ⟨fun ⟨h0, _, p, hp⟩ w hw ↦ ?_, fun h ↦ ⟨h [] List.nil_prefix, h v List.prefix_rfl,
    walkFromNil v, fun w hw ↦ h w (support_walkFromNil hw)⟩⟩
  induction w using List.reverseRecOn with
  | nil => exact h0
  | append_singleton u b _ => exact hp _ (crossing_mem p (by simp) hw).2.2
private lemma blackCluster_subset_inits (ω : Cfg) (u : List Bool) : blackCluster ω u ⊆
    ⋃ r ∈ u.inits.toFinset, (r ++ ·) '' blackCluster (binShift r ω) [] := by
  induction u using List.reverseRecOn with
  | nil => intro v hv; exact mem_iUnion₂.mpr ⟨[], by simp, v, by simpa using hv, rfl⟩
  | append_singleton u₀ b ih =>
    intro v ⟨hu_occ, hv_occ, p, hp⟩; by_cases h0 : IsOccupied ω u₀
    · rcases mem_iUnion₂.mp (ih ⟨h0, hv_occ, .cons (binTreeGraph_adj.mpr (Or.inl ⟨b, rfl⟩)) p,
        fun w hw ↦ (List.mem_cons.mp hw).elim (· ▸ h0) (hp w)⟩) with ⟨r, hr, v', hv', rfl⟩
      exact mem_iUnion₂.mpr ⟨r, by simp only [List.mem_toFinset, List.mem_inits] at hr ⊢
                                   exact hr.trans (List.prefix_append u₀ [b]), v', hv', rfl⟩
    · rcases (show u₀ ++ [b] <+: v by
        by_contra hnv; exact h0 (hp u₀ (List.mem_reverse.mp (SimpleGraph.Walk.support_reverse p ▸
          (crossing_mem p.reverse hnv List.prefix_rfl).2.1)))) with ⟨v', rfl⟩
      refine mem_iUnion₂.mpr ⟨u₀ ++ [b], by simp, v', mem_blackCluster_nil_iff.mpr fun w hw ↦ ?_,
        rfl⟩
      induction w using List.reverseRecOn with
      | nil => simpa [IsOccupied, parkingVisits_binShift] using hu_occ
      | append_singleton w₀ c _ =>
        rcases hw with ⟨t, rfl⟩
        have h1 : ¬((u₀ ++ [b] ++ w₀) ++ [c] <+: u₀ ++ [b]) := fun h ↦ by simpa using h.length_le
        have h2 : (u₀ ++ [b] ++ w₀) ++ [c] <+: (u₀ ++ [b]) ++ (w₀ ++ [c] ++ t) :=
          ⟨t, by simp [List.append_assoc]⟩
        simpa [IsOccupied, parkingVisits_binShift, List.append_assoc] using
          hp _ (crossing_mem p h1 h2).2.2
private def allWords : ℕ → List (List Bool)
  | 0 => [[]] | m + 1 => (allWords m).flatMap fun w ↦ [false :: w, true :: w]
private lemma mem_allWords_iff {n u} : u ∈ allWords n ↔ u.length = n := by
  induction n generalizing u with
  | zero => simp [allWords]
  | succ _ ih => cases u with | nil => simp [allWords] | cons b _ => cases b <;> simp [allWords, ih]
private def wordsLe (n : ℕ) : Finset (List Bool) := ((List.range (n + 1)).flatMap allWords).toFinset
private lemma mem_wordsLe_iff {n u} : u ∈ wordsLe n ↔ u.length ≤ n := by
  simp only [wordsLe, List.mem_toFinset, List.mem_flatMap, List.mem_range, mem_allWords_iff]
  exact ⟨fun ⟨_, _, hl⟩ ↦ by omega, fun h ↦ ⟨u.length, by omega, rfl⟩⟩
private def truncCluster (n : ℕ) (ω : Cfg) : Finset (List Bool) :=
  (wordsLe n).filter fun u ↦ ∀ w ∈ u.inits, 1 ≤ parkingVisitsTrunc n ω w
private lemma mem_truncCluster {n ω u} : u ∈ truncCluster n ω ↔
    u.length ≤ n ∧ ∀ w : List Bool, w <+: u → 1 ≤ parkingVisitsTrunc n ω w := by
  simp [truncCluster, mem_wordsLe_iff, List.mem_inits]
private lemma truncCluster_congr {n ω₁ ω₂} (h : ∀ w : List Bool, w.length ≤ n → ω₁ w = ω₂ w) :
    truncCluster n ω₁ = truncCluster n ω₂ := by
  ext u; simp only [mem_truncCluster]; exact and_congr_right fun _ ↦ forall₂_congr fun w _ ↦ by
    rw [parkingVisitsTrunc_congr_of_length_le h w]
private lemma exists_truncCluster_of_mem {ω v} (h : v ∈ blackCluster ω []) :
    ∃ n : ℕ, v ∈ truncCluster n ω := by
  classical
  have hex (w : {w // w <+: v}) : ∃ n, 1 ≤ parkingVisitsTrunc n ω w.1 :=
    (natCast_le_iSup.mp (parkingVisits_def ω w.1 ▸ mem_blackCluster_nil_iff.mp h w.1 w.2))
      |>.resolve_left (by norm_num)
  let g (z : {z // z ∈ v.inits.toFinset}) :=
    (hex ⟨z.1, (List.mem_inits _ _).mp (List.mem_toFinset.mp z.2)⟩).choose
  exact ⟨max v.length (v.inits.toFinset.attach.sup g), mem_truncCluster.mpr ⟨le_max_left _ _,
    fun w hw ↦ (hex ⟨w, hw⟩).choose_spec.trans (monotone_parkingVisitsTrunc ω w <|
      (Finset.le_sup (f := g) (Finset.mem_attach _
        ⟨w, List.mem_toFinset.mpr ((List.mem_inits w v).mpr hw)⟩)).trans (le_max_right _ _))⟩⟩
private lemma truncCluster_succ_subset {m ω}
    (hno : ∀ v ∈ truncCluster (m + 1) ω, v.length ≠ m + 1) :
    truncCluster (m + 1) ω ⊆ truncCluster m ω := by
  have heq (d : ℕ) : ∀ x ∈ truncCluster (m + 1) ω, m + 1 - x.length ≤ d →
      parkingVisitsTrunc m ω x = parkingVisitsTrunc (m + 1) ω x := by
    induction d with
    | zero => exact fun x hx _ ↦ (hno x hx (by have := (mem_truncCluster.mp hx).1; omega)).elim
    | succ _ ih =>
      intro x hx _; obtain ⟨hxlen, hxpre⟩ := mem_truncCluster.mp hx
      have hxle : x.length ≤ m := Nat.lt_succ_iff.mp (lt_of_le_of_ne hxlen (hno x hx))
      have hce (b : Bool) :
          parkingVisitsTrunc m ω (x ++ [b]) = parkingVisitsTrunc (m + 1) ω (x ++ [b]) :=
        if hb : 1 ≤ parkingVisitsTrunc (m + 1) ω (x ++ [b]) then ih _ (mem_truncCluster.mpr
          ⟨by simp; omega, fun w hw ↦ (prefix_snoc_iff.mp hw).elim (hxpre w) (· ▸ hb)⟩)
          (by simp; omega)
        else by have := monotone_parkingVisitsTrunc ω (x ++ [b]) (Nat.le_add_right m 1)
                dsimp only at this; omega
      rw [visitsTrunc_of_le ω hxle, visitsTrunc_of_le ω hxlen, hce false, hce true]
  intro u hu; obtain ⟨hulen, hupre⟩ := mem_truncCluster.mp hu
  exact mem_truncCluster.mpr ⟨Nat.lt_succ_iff.mp (lt_of_le_of_ne hulen (hno u hu)), fun w hw ↦
    heq (m + 1 - w.length) w (mem_truncCluster.mpr ⟨hw.length_le.trans hulen,
      fun z hz ↦ hupre z (hz.trans hw)⟩) le_rfl ▸ hupre w hw⟩
private lemma root_strict_inc_of_child_two {n ω v} (hv : v ∈ truncCluster n ω)
    (hvlen : v.length = n) (harr : 2 ≤ ω (v ++ [false]) ∨ 2 ≤ ω (v ++ [true])) :
    parkingVisitsTrunc n ω [] + 1 ≤ parkingVisitsTrunc (n + 1) ω [] := by
  suffices ∀ s w : List Bool, v = w ++ s →
      parkingVisitsTrunc n ω w + 1 ≤ parkingVisitsTrunc (n + 1) ω w from this v [] rfl
  intro s; induction s with
  | nil =>
    intro w hw; rw [List.append_nil] at hw; subst hw
    rw [parkingVisitsTrunc_of_length_eq ω hvlen, parkingVisitsTrunc_of_length_lt ω (by omega),
      parkingVisitsTrunc_of_length_eq ω (by simp [hvlen]),
      parkingVisitsTrunc_of_length_eq ω (by simp [hvlen])]; omega
  | cons b s' ih =>
    intro w hw; have hwlt : w.length < n := by have := congrArg List.length hw; simp at this; omega
    have hm (c : Bool) := monotone_parkingVisitsTrunc ω (w ++ [c]) (Nat.le_add_right n 1)
    have hpos := (mem_truncCluster.mp hv).2 (w ++ [b]) ⟨s', by simp [hw]⟩
    have hstep := ih (w ++ [b]) (by simp [hw])
    rw [parkingVisitsTrunc_of_length_lt ω hwlt,
      parkingVisitsTrunc_of_length_lt (n := n + 1) ω (Nat.lt_succ_of_lt hwlt)]
    dsimp only at hm; cases b <;> [have := hm true; have := hm false] <;> omega
private def pickGood (p n : ℕ) (ω : Cfg) : Option (List Bool) :=
  if parkingVisitsTrunc n ω [] = p then (allWords n).find? (· ∈ truncCluster n ω) else none
private lemma of_pickGood_some {p n ω v} (h : pickGood p n ω = some v) :
    parkingVisitsTrunc n ω [] = p ∧ v.length = n ∧ v ∈ truncCluster n ω := by
  simp only [pickGood] at h; split_ifs at h with hp
  exact ⟨hp, mem_allWords_iff.mp (List.mem_of_find?_eq_some h),
    of_decide_eq_true (List.find?_some (p := fun u ↦ decide (u ∈ truncCluster n ω)) h)⟩
private lemma pickGood_congr {p n ω₁ ω₂} (h : ∀ w : List Bool, w.length ≤ n → ω₁ w = ω₂ w) :
    pickGood p n ω₁ = pickGood p n ω₂ := by
  simp only [pickGood, parkingVisitsTrunc_congr_of_length_le h [], truncCluster_congr h]
private def hit (p k N : ℕ) (ω : Cfg) : Prop :=
  ((List.range N).countP fun m ↦ (pickGood p m ω).isSome) = k ∧
    ∀ m < N, ∀ v, pickGood p m ω = some v → ω (v ++ [false]) ≤ 1 ∧ ω (v ++ [true]) ≤ 1
private lemma hit_congr {p k N ω₁ ω₂} (h : ∀ w : List Bool, w.length ≤ N → ω₁ w = ω₂ w) :
    hit p k N ω₁ ↔ hit p k N ω₂ :=
  and_congr (Eq.to_iff (congrArg (· = k) (List.countP_congr fun m hm ↦ by
      rw [pickGood_congr fun w hw ↦ h w (hw.trans (List.mem_range.mp hm).le)])))
    (forall₂_congr fun m hm ↦ forall_congr' fun v ↦ by
      rw [pickGood_congr fun w hw ↦ h w (hw.trans hm.le)]; exact imp_congr_right fun hv ↦ by
        have hl := (of_pickGood_some hv).2.1
        rw [h (v ++ [false]) (by simp [hl]; omega), h (v ++ [true]) (by simp [hl]; omega)])
private lemma countP_eq_inj {g : ℕ → Bool} {k a b : ℕ} (ha : (List.range a).countP g = k)
    (hga : g a = true) (hb : (List.range b).countP g = k) (hgb : g b = true) : a = b := by
  have hlt {x y} (h : x < y) (hx : (List.range x).countP g = k) (hgx : g x = true)
      (hy : (List.range y).countP g = k) : False := by
    have := (List.range_sublist.mpr (Nat.succ_le_of_lt h)).countP_le (p := g)
    simp only [List.range_succ, List.countP_append, List.countP_singleton, hgx, ↓reduceIte, hx,
      hy] at this; omega
  exact (lt_trichotomy a b).resolve_left (hlt · ha hga hb) |>.resolve_right (hlt · hb hgb ha)
private lemma countP_exists_hit (g : ℕ → Bool) : ∀ {m j : ℕ},
    j < (List.range m).countP g → ∃ M < m, (List.range M).countP g = j ∧ g M = true
  | 0, _, h => by simp at h
  | r + 1, j, h => if hj : j < (List.range r).countP g then
      (countP_exists_hit g hj).imp fun _ ⟨hlt, hc⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hc⟩
    else ⟨r, Nat.lt_succ_self r, by
      cases hr : g r <;> simp only [List.range_succ, List.countP_append, List.countP_singleton,
        hr, Bool.false_eq_true, ↓reduceIte] at h <;> [omega; exact ⟨by omega, rfl⟩]⟩
private lemma cylinder_and_children_prob (μ : Measure ℕ) [IsProbabilityMeasure μ] {N : ℕ}
    {v : List Bool} (hv : v.length = N) {S : Cfg → Prop}
    (hS : ∀ ω₁ ω₂ : Cfg, (∀ w : List Bool, w.length ≤ N → ω₁ w = ω₂ w) → (S ω₁ ↔ S ω₂)) :
    MeasurableSet {ω | S ω} ∧
      (parkingMeasure μ).real ({ω | S ω} ∩ {ω | ω (v ++ [false]) ≤ 1 ∧ ω (v ++ [true]) ≤ 1}) =
        (parkingMeasure μ).real {ω | S ω} * (μ.real {0} + μ.real {1}) ^ 2 := by
  classical
  let V := wordsLe N; let T : Finset (List Bool) := {v ++ [false], v ++ [true]}
  let S₁ : Set (V → ℕ) := {f | S fun w ↦ if hw : w ∈ V then f ⟨w, hw⟩ else 0}
  let S₂ : Set (T → ℕ) := Set.univ.pi fun _ ↦ Iic 1
  have hpreP : {ω | S ω} = V.restrict ⁻¹' S₁ :=
    Set.ext fun ω ↦ hS ω _ fun w hw ↦ by simp [show w ∈ V from mem_wordsLe_iff.mpr hw]
  refine ⟨hpreP ▸ Finset.measurable_restrict V .of_discrete, ?_⟩
  have hind : (parkingMeasure μ) (V.restrict ⁻¹' S₁ ∩ T.restrict ⁻¹' S₂) =
      (parkingMeasure μ) (V.restrict ⁻¹' S₁) * (parkingMeasure μ) (T.restrict ⁻¹' S₂) :=
    ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp
      ((iIndepFun_eval_parkingMeasure μ).indepFun_finset V T
        (by simp [V, T, Finset.disjoint_insert_right, mem_wordsLe_iff, hv])
        fun u ↦ measurable_pi_apply u) S₁ S₂ .of_discrete .of_discrete
  have hpreB : {ω : Cfg | ω (v ++ [false]) ≤ 1 ∧ ω (v ++ [true]) ≤ 1} = T.restrict ⁻¹' S₂ := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_preimage, S₂, mem_univ_pi, mem_Iic, Subtype.forall, T,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h0, h1⟩ _ h ↦ h.elim (· ▸ h0) (· ▸ h1), fun h ↦ ⟨h _ (.inl rfl), h _ (.inr rfl)⟩⟩
  have hT : (parkingMeasure μ) (T.restrict ⁻¹' S₂) = (μ (Iic 1)) ^ 2 := by
    rw [← Measure.map_apply (Finset.measurable_restrict T) .of_discrete, parkingMeasure_def,
      Measure.infinitePi_map_restrict, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, Finset.card_pair (by simp : v ++ [false] ≠ v ++ [true])]
  rw [measureReal_def, hpreP, hpreB, hind, hT, ENNReal.toReal_mul, ENNReal.toReal_pow, ← hpreP,
    ← measureReal_def, ← measureReal_def, show Iic (1 : ℕ) = {0} ∪ {1} by ext; simp; omega,
    measureReal_union (by simp) (measurableSet_singleton 1) (measure_ne_top _ _)
      (measure_ne_top _ _)]
/-- Subcritical `μ` satisfying `μ({0}) + μ({1}) < 1` has a.s. finite occupied black clusters. -/
theorem no_infinite_black_cluster {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : μ.real {0} + μ.real {1} < 1) (hsub : IsSubcritical μ) :
    ∀ᵐ ω ∂parkingMeasure μ, ∀ u : List Bool, (blackCluster ω u).Finite := by
  let P := parkingMeasure μ; let q : ℝ := (μ.real {0} + μ.real {1}) ^ 2
  have hq_nn : 0 ≤ q := sq_nonneg _
  have hq_lt1 : q < 1 := by
    dsimp only [q]
    nlinarith [measureReal_nonneg (μ := μ) (s := {0}), measureReal_nonneg (μ := μ) (s := {1})]
  have hEp (p : ℕ) : P {ω | parkingVisits ω [] = (p : ℕ∞) ∧ (blackCluster ω []).Infinite} = 0 := by
    let A (k : ℕ) (x : ℕ × List Bool) : Set Cfg := {ω | hit p k x.1 ω ∧ pickGood p x.1 ω = some x.2}
    let B (v : List Bool) : Set Cfg := {ω | ω (v ++ [false]) ≤ 1 ∧ ω (v ++ [true]) ≤ 1}
    have hmB (v : List Bool) : MeasurableSet (B v) :=
      (measurable_pi_apply _ (MeasurableSet.of_discrete (s := Iic 1))).inter
        (measurable_pi_apply _ (MeasurableSet.of_discrete (s := Iic 1)))
    let H (k : ℕ) : Set Cfg := ⋃ x : ℕ × List Bool, A k x ∩ B x.2
    have hA_cyl (k : ℕ) (x : ℕ × List Bool) :
        MeasurableSet (A k x) ∧ P.real (A k x ∩ B x.2) = P.real (A k x) * q :=
      if hx : x.2.length = x.1 then
        cylinder_and_children_prob μ hx fun _ _ h ↦ by simp [hit_congr h, pickGood_congr h]
      else by rw [show A k x = ∅ from eq_empty_of_forall_notMem fun _ ⟨_, hg⟩ ↦
                hx (of_pickGood_some hg).2.1]; simp
    have hA_disj (k : ℕ) : Pairwise fun x y : ℕ × List Bool ↦ Disjoint (A k x) (A k y) := by
      rintro ⟨N₁, v₁⟩ ⟨N₂, v₂⟩ hne; refine Set.disjoint_left.mpr fun ω ⟨h₁, hg₁⟩ ⟨h₂, hg₂⟩ ↦ hne ?_
      obtain rfl := countP_eq_inj h₁.1 (by simp [hg₁]) h₂.1 (by simp [hg₂])
      exact Prod.ext rfl (Option.some.inj (hg₁.symm.trans hg₂))
    have hH_real (k : ℕ) : P.real (H k) = q * P.real (⋃ x : ℕ × List Bool, A k x) := by
      rw [measureReal_def, measure_iUnion (fun x y h ↦ (hA_disj k h).mono inter_subset_left
            inter_subset_left) fun x ↦ (hA_cyl k x).1.inter (hmB x.2),
        ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _, measureReal_def,
        measure_iUnion (hA_disj k) fun x ↦ (hA_cyl k x).1,
        ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _, ← tsum_mul_left]
      exact tsum_congr fun x ↦ by simp only [← measureReal_def, (hA_cyl k x).2, mul_comm]
    have hHb (k : ℕ) : P.real (H k) ≤ q ^ (k + 1) := by
      induction k with
      | zero => rw [pow_one, hH_real 0]; exact mul_le_of_le_one_right hq_nn measureReal_le_one
      | succ j ih =>
        rw [pow_succ', hH_real (j + 1)]
        refine mul_le_mul_of_nonneg_left ((measureReal_mono fun ω hω ↦ ?_).trans ih) hq_nn
        rcases mem_iUnion.mp hω with ⟨⟨N, _⟩, ⟨hcnt, hprev⟩, _⟩
        obtain ⟨M, hMN, hMc, hMs⟩ := countP_exists_hit _ (hcnt.symm ▸ Nat.lt_add_one j)
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hMs
        exact mem_iUnion.mpr ⟨(M, w), ⟨⟨hMc, fun m hm ↦ hprev m (hm.trans hMN)⟩, hw⟩,
          hprev M hMN w hw⟩
    have hEp_sub (k : ℕ) :
        {ω | parkingVisits ω [] = (p : ℕ∞) ∧ (blackCluster ω []).Infinite} ⊆ H k := by
      intro ω ⟨hvis, hinf⟩; classical
      have hunb (M : ℕ) : ∃ n ≥ M, (pickGood p n ω).isSome = true := by
        obtain ⟨N₀, hN₀'⟩ : ∃ N₀ : ℕ, p ≤ parkingVisitsTrunc N₀ ω [] :=
          (natCast_le_iSup.mp (hvis.symm.trans (parkingVisits_def ω [])).le).elim
            (fun hp ↦ ⟨0, by simp [hp]⟩) id
        have hN₀ (n : ℕ) (hn : N₀ ≤ n) : parkingVisitsTrunc n ω [] = p :=
          le_antisymm (Nat.cast_le.mp ((le_iSup (fun m ↦ (parkingVisitsTrunc m ω [] : ℕ∞)) n).trans
            hvis.le)) (hN₀'.trans (monotone_parkingVisitsTrunc ω [] hn))
        by_contra hnone; set L := max M N₀
        have hsub_d (d : ℕ) : truncCluster (L + d) ω ⊆ truncCluster L ω := by
          induction d with
          | zero => exact Subset.rfl
          | succ s ihs =>
            refine (truncCluster_succ_subset fun v hv hvl ↦ hnone ⟨L + s + 1,
              (le_max_left M N₀).trans (by omega), ?_⟩).trans ihs
            simp only [pickGood, hN₀ (L + s + 1) ((le_max_right M N₀).trans (by omega)), ↓reduceIte,
              List.find?_isSome]
            exact ⟨v, mem_allWords_iff.mpr hvl, decide_eq_true hv⟩
        refine hinf ((truncCluster L ω).finite_toSet.subset fun u hu ↦ ?_)
        obtain ⟨n₀, hun₀⟩ := exists_truncCluster_of_mem hu
        exact if hlt : n₀ ≤ L then mem_truncCluster.mpr ⟨(mem_truncCluster.mp hun₀).1.trans hlt,
            fun w hw ↦ ((mem_truncCluster.mp hun₀).2 w hw).trans
              (monotone_parkingVisitsTrunc ω w hlt)⟩
          else hsub_d (n₀ - L) (by rwa [Nat.add_sub_of_le (le_of_not_ge hlt)])
      have hbf (n : ℕ) (v : List Bool) (hfv : pickGood p n ω = some v) :
          ω (v ++ [false]) ≤ 1 ∧ ω (v ++ [true]) ≤ 1 := by
        obtain ⟨hpn, hvlen, hv_mem⟩ := of_pickGood_some hfv; by_contra! hbad
        have hinc := root_strict_inc_of_child_two hv_mem hvlen
          (if h1 : ω (v ++ [false]) ≤ 1 then Or.inr (by have := hbad h1; omega)
           else Or.inl (by omega))
        have htop := (Nat.cast_le.mpr (hpn ▸ hinc)).trans
          (le_iSup (fun r ↦ (parkingVisitsTrunc r ω [] : ℕ∞)) (n + 1))
        rw [← parkingVisits_def, hvis] at htop; norm_cast at htop; omega
      have hgt (j : ℕ) : ∃ m, j < (List.range m).countP fun r ↦ (pickGood p r ω).isSome := by
        induction j with
        | zero => obtain ⟨n, _, hn⟩ := hunb 0; exact ⟨n + 1, by simp [List.range_succ, hn]⟩
        | succ _ ih =>
          obtain ⟨m, hm⟩ := ih; obtain ⟨n, hmn, hn⟩ := hunb m
          have := (List.range_sublist.mpr hmn).countP_le (p := fun r ↦ (pickGood p r ω).isSome)
          exact ⟨n + 1, by simp only [List.range_succ, List.countP_append, List.countP_singleton,
            hn, ↓reduceIte]; omega⟩
      obtain ⟨m, hm⟩ := hgt k; obtain ⟨N, _, hNc, hNs⟩ := countP_exists_hit _ hm
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hNs
      exact mem_iUnion.mpr ⟨(N, v), ⟨⟨hNc, fun m _ ↦ hbf m⟩, hv⟩, hbf N v hv⟩
    exact measure_mono_null (subset_iInter hEp_sub) <| zero_of_real <| le_antisymm
      (ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1).comp
        (tendsto_add_atTop_nat 1)) fun k ↦ (measureReal_mono (iInter_subset H k)).trans (hHb k))
      measureReal_nonneg
  have hnil : ∀ᵐ ω ∂P, (blackCluster ω []).Finite := by
    rw [ae_iff]; refine measure_mono_null (fun ω hω ↦ ?_) (measure_union_null (measure_mono_null
      (s := {ω | parkingVisits ω [] = ⊤}) (t := {ω | ¬∀ u, parkingVisits ω u < ⊤})
      (fun _ hω hall ↦ (hall []).ne hω)
      (ae_iff.mp (ae_parkingVisits_lt_top_of_isSubcritical hsub))) (measure_iUnion_null hEp))
    cases hv : parkingVisits ω [] with
    | top => exact Or.inl hv | coe p => exact Or.inr (mem_iUnion.mpr ⟨p, hv, hω⟩)
  filter_upwards [ae_all_iff.mpr fun r ↦
    (measurePreserving_binShift_parkingMeasure μ r).quasiMeasurePreserving.ae hnil] with ω hω u
  exact (u.inits.toFinset.finite_toSet.biUnion fun r _ ↦ (hω r).image (r ++ ·)).subset
    (blackCluster_subset_inits ω u)
end Papers.arxiv_2205_15932
