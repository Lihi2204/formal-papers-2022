module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Kunde, "There is no complete
   numerical invariant for smooth conjugacy of circle diffeomorphisms", arXiv:2209.02137v1,
   https://arxiv.org/abs/2209.02137v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Transcendental.HanclIndependence
public import Papers.arxiv_2209_02137.MainReduction

import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Sequences

/-!
# Section 6: Higher Rank Actions (`sec:Higher`)

Formalization of Section 6 (`sec:Higher`, lines 819–878) of Philipp Kunde's *There is no complete
numerical invariant for smooth conjugacy of circle diffeomorphisms* (`arXiv:2209.02137`):

- Space $\mathcal{A}_d$ (`FreeSmoothZdCircleAction d`) of free $\mathbb{Z}^d$ actions by
  orientation-preserving $C^\infty$ circle diffeomorphisms ($d \ge 2$), group-action evaluation
  `zdActionDiff` / `zdActionHom`, $G_\delta$ Polish subspace structure
  (`instPolishSpaceFreeSmoothZdCircleAction`), Borel structure, and $\mathcal{D}$-conjugacy of
  $\mathbb{Z}^d$ actions (`AreActionsConjugateIn`, `areActionsConjugateIn_iff_generators`,
  `actionConjSetoid`).
- **Lemma 6.2 (`lem:Indep`, `lem_indep_hancl`)**: Hančl's $\mathbb{Q}$-linear independence
  criterion for rapidly converging rational series.
- Dyadic AbC parameter construction ($q_{k+1} = l_k q_k^2$ with $l_k = 2^{r_k}$ satisfying
  `eq:l`, `eq:dAlpha`, odd coprime numerators $p^{(i)}_k$, simultaneous convergence of
  $T^{(i)}_{\mathbf{a}, n} \to T^{(i)}_{\mathbf{a}}$, and $\mathbb{Q}$-linear independence of
  $1, \alpha^{(1)}, \dots, \alpha^{(d)}$).
- **Proposition 6.1 (`prop:Main2`, `prop_main_2`)** and **Main Theorem B (`main_theorem_B`,
  `main_theorem_B_not_isSmooth`, `no_complete_numerical_invariant_smooth_zd_action`)**: for every
  $d \ge 2$ and every regularity class $\mathcal{D}$ from Hölder to $C^\infty$, there is no
  complete numerical Borel invariant for $\mathcal{D}$-conjugacy of free smooth $\mathbb{Z}^d$
  actions on the circle.
-/

public section

namespace Papers.arxiv_2209_02137

open Dynamics Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

section FreeSmoothZdActionSpace

private noncomputable def listZdFold {d : ℕ} (g : Fin d → SmoothCircleDiff) (v : Fin d → ℤ) :
    List (Fin d) → SmoothCircleDiff
  | [] => 1
  | i :: l => (g i) ^ (v i) * listZdFold g v l

/-- Evaluation `(g_0)^{v_0} \cdots (g_{d-1})^{v_{d-1}} \in \mathcal{H}^\infty` of a $d$-tuple of
smooth orientation-preserving circle diffeomorphisms on a lattice vector $v \in \mathbb{Z}^d$. -/
noncomputable def zdActionDiff {d : ℕ} (g : Fin d → SmoothCircleDiff) (v : Fin d → ℤ) :
    SmoothCircleDiff :=
  listZdFold g v (List.finRange d)

@[simp]
private lemma listZdFold_zero {d : ℕ} (g : Fin d → SmoothCircleDiff) :
    ∀ l : List (Fin d), listZdFold g 0 l = 1
  | [] => rfl
  | i :: l => by simp [listZdFold, listZdFold_zero g l]

/-- `zdActionDiff g 0 = 1`. -/
@[simp]
theorem zdActionDiff_zero {d : ℕ} (g : Fin d → SmoothCircleDiff) :
    zdActionDiff g 0 = 1 :=
  listZdFold_zero g (List.finRange d)

private lemma commute_listZdFold {d : ℕ} {g : Fin d → SmoothCircleDiff}
    (hcomm : ∀ i j : Fin d, g i * g j = g j * g i) (i : Fin d) (m : ℤ) (v : Fin d → ℤ) :
    ∀ l : List (Fin d), Commute ((g i) ^ m) (listZdFold g v l)
  | [] => Commute.one_right _
  | j :: l =>
    (Commute.zpow_zpow (hcomm i j) m (v j)).mul_right (commute_listZdFold hcomm i m v l)

private lemma listZdFold_add {d : ℕ} {g : Fin d → SmoothCircleDiff}
    (hcomm : ∀ i j : Fin d, g i * g j = g j * g i) (u v : Fin d → ℤ) :
    ∀ l : List (Fin d), listZdFold g (u + v) l = listZdFold g u l * listZdFold g v l
  | [] => (one_mul 1).symm
  | i :: l => by
    simp only [listZdFold, Pi.add_apply, zpow_add, listZdFold_add hcomm u v l]
    have hc : (g i) ^ (v i) * listZdFold g u l = listZdFold g u l * (g i) ^ (v i) :=
      commute_listZdFold hcomm i (v i) u l
    calc (g i) ^ (u i) * (g i) ^ (v i) * (listZdFold g u l * listZdFold g v l)
        = (g i) ^ (u i) * ((g i) ^ (v i) * listZdFold g u l) * listZdFold g v l := by group
      _ = (g i) ^ (u i) * (listZdFold g u l * (g i) ^ (v i)) * listZdFold g v l := by rw [hc]
      _ = ((g i) ^ (u i) * listZdFold g u l) * ((g i) ^ (v i) * listZdFold g v l) := by group

/-- For pairwise commuting generators `g`, `zdActionDiff g (u + v) = zdActionDiff g u *
zdActionDiff g v`. -/
theorem zdActionDiff_add {d : ℕ} {g : Fin d → SmoothCircleDiff}
    (hcomm : ∀ i j : Fin d, g i * g j = g j * g i) (u v : Fin d → ℤ) :
    zdActionDiff g (u + v) = zdActionDiff g u * zdActionDiff g v :=
  listZdFold_add hcomm u v (List.finRange d)

/-- Group homomorphism `Multiplicative (Fin d → ℤ) →* SmoothCircleDiff` induced by a commuting
$d$-tuple of smooth orientation-preserving circle diffeomorphisms. -/
noncomputable def zdActionHom {d : ℕ} (g : Fin d → SmoothCircleDiff)
    (hcomm : ∀ i j : Fin d, g i * g j = g j * g i) :
    Multiplicative (Fin d → ℤ) →* SmoothCircleDiff where
  toFun v := zdActionDiff g (Multiplicative.toAdd v)
  map_one' := zdActionDiff_zero g
  map_mul' u v := zdActionDiff_add hcomm (Multiplicative.toAdd u) (Multiplicative.toAdd v)

private lemma listZdFold_single {d : ℕ} (g : Fin d → SmoothCircleDiff) (i : Fin d) :
    ∀ l : List (Fin d), l.Nodup →
      listZdFold g (Pi.single i 1) l = if i ∈ l then g i else 1
  | [], _ => rfl
  | j :: l, hnd => by
    obtain ⟨hj_not, hnd_l⟩ := List.nodup_cons.mp hnd
    simp only [listZdFold, listZdFold_single g i l hnd_l, List.mem_cons]
    by_cases hij : i = j
    · subst hij
      simp [hj_not]
    · simp [hij]

/-- On the $i$-th standard basis vector `Pi.single i 1`, `zdActionDiff` evaluates to `g i`. -/
@[simp]
theorem zdActionDiff_single {d : ℕ} (g : Fin d → SmoothCircleDiff) (i : Fin d) :
    zdActionDiff g (Pi.single i 1) = g i := by
  unfold zdActionDiff
  simp [listZdFold_single g i (List.finRange d) (List.nodup_finRange d), List.mem_finRange i]

/-- Predicate defining a **free smooth $\mathbb{Z}^d$ action** on `UnitAddCircle` (§6, line 823):
the generators $g_0, \dots, g_{d-1} \in \mathcal{H}^\infty$ commute pairwise, and every nonzero
$v \in \mathbb{Z}^d$ acts without fixed points on $\mathbb{S}^1$. -/
def IsFreeSmoothZdAction {d : ℕ} (g : Fin d → SmoothCircleDiff) : Prop :=
  (∀ i j : Fin d, g i * g j = g j * g i) ∧
    ∀ v : Fin d → ℤ, v ≠ 0 → ∀ z : UnitAddCircle, zdActionDiff g v z ≠ z

/-- The space $\mathcal{A}_d$ of free $\mathbb{Z}^d$ actions by orientation-preserving $C^\infty$
diffeomorphisms of `UnitAddCircle` (§6, line 829). -/
abbrev FreeSmoothZdCircleAction (d : ℕ) : Type :=
  { g : Fin d → SmoothCircleDiff // IsFreeSmoothZdAction g }

private lemma continuous_eval_smoothCircleDiff :
    Continuous (fun p : SmoothCircleDiff × UnitAddCircle ↦ p.1 p.2) := by
  refine SeqContinuous.continuous fun u p₀ hu ↦ ?_
  rw [tendsto_iff_dist_tendsto_zero]
  have hu1 : Tendsto (fun n ↦ (u n).1) atTop (𝓝 p₀.1) := (continuous_fst.tendsto p₀).comp hu
  have hu2 : Tendsto (fun n ↦ (u n).2) atTop (𝓝 p₀.2) := (continuous_snd.tendsto p₀).comp hu
  have hd1 : Tendsto (fun n ↦ ckDist 0 (u n).1 p₀.1) atTop (𝓝 0) :=
    (tendsto_iff_forall_ckDist_tendsto.mp hu1) 0
  have hd2 : Tendsto (fun n ↦ dist (p₀.1 (u n).2) (p₀.1 p₀.2)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp ((p₀.1.toHomeomorph.continuous.tendsto p₀.2).comp hu2)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (by simpa using hd1.add hd2)
  calc dist ((u n).1 (u n).2) (p₀.1 p₀.2)
      ≤ dist ((u n).1 (u n).2) (p₀.1 (u n).2) + dist (p₀.1 (u n).2) (p₀.1 p₀.2) :=
        dist_triangle _ _ _
    _ ≤ ckDist 0 (u n).1 p₀.1 + dist (p₀.1 (u n).2) (p₀.1 p₀.2) :=
        add_le_add
          ((dist_le_c0Dist (u n).1 p₀.1 (u n).2).trans
            ((c0Dist_le_ckDiffSeminorm 0 (u n).1 p₀.1).trans (le_max_left _ _)))
          le_rfl

private lemma continuous_eval_inv_smoothCircleDiff :
    Continuous (fun p : SmoothCircleDiff × UnitAddCircle ↦ (p.1)⁻¹ p.2) := by
  refine SeqContinuous.continuous fun u p₀ hu ↦ ?_
  rw [tendsto_iff_dist_tendsto_zero]
  have hu1 : Tendsto (fun n ↦ (u n).1) atTop (𝓝 p₀.1) := (continuous_fst.tendsto p₀).comp hu
  have hu2 : Tendsto (fun n ↦ (u n).2) atTop (𝓝 p₀.2) := (continuous_snd.tendsto p₀).comp hu
  have hd1 : Tendsto (fun n ↦ ckDist 0 (u n).1 p₀.1) atTop (𝓝 0) :=
    (tendsto_iff_forall_ckDist_tendsto.mp hu1) 0
  have hd2 : Tendsto (fun n ↦ dist ((p₀.1)⁻¹ (u n).2) ((p₀.1)⁻¹ p₀.2)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (((p₀.1)⁻¹.toHomeomorph.continuous.tendsto p₀.2).comp hu2)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (by simpa using hd1.add hd2)
  calc dist (((u n).1)⁻¹ (u n).2) ((p₀.1)⁻¹ p₀.2)
      ≤ dist (((u n).1)⁻¹ (u n).2) ((p₀.1)⁻¹ (u n).2) +
          dist ((p₀.1)⁻¹ (u n).2) ((p₀.1)⁻¹ p₀.2) := dist_triangle _ _ _
    _ ≤ ckDist 0 (u n).1 p₀.1 + dist ((p₀.1)⁻¹ (u n).2) ((p₀.1)⁻¹ p₀.2) :=
        add_le_add
          ((dist_le_c0Dist ((u n).1)⁻¹ (p₀.1)⁻¹ (u n).2).trans
            ((c0Dist_le_ckDiffSeminorm 0 ((u n).1)⁻¹ (p₀.1)⁻¹).trans (le_max_right _ _)))
          le_rfl

private lemma continuous_eval_zpow_smoothCircleDiff (m : ℤ) :
    Continuous (fun p : SmoothCircleDiff × UnitAddCircle ↦ (p.1 ^ m) p.2) := by
  induction m using Int.induction_on with
  | zero =>
    have hfun : (fun p : SmoothCircleDiff × UnitAddCircle ↦ (p.1 ^ (0 : ℤ)) p.2) = Prod.snd := by
      ext p; simp
    rw [hfun]; exact continuous_snd
  | succ k ih =>
    have hfun : (fun p : SmoothCircleDiff × UnitAddCircle ↦ (p.1 ^ ((k : ℤ) + 1)) p.2) =
        fun p ↦ p.1 ((p.1 ^ (k : ℤ)) p.2) := by
      ext p; rw [add_comm, zpow_add, zpow_one, SmoothCircleDiff.mul_apply]
    rw [hfun]
    exact continuous_eval_smoothCircleDiff.comp (continuous_fst.prodMk ih)
  | pred k ih =>
    have hfun : (fun p : SmoothCircleDiff × UnitAddCircle ↦ (p.1 ^ (-(k : ℤ) - 1)) p.2) =
        fun p ↦ (p.1)⁻¹ ((p.1 ^ (-(k : ℤ))) p.2) := by
      ext p
      have h1 : -(k : ℤ) - 1 = (-1 : ℤ) + (-(k : ℤ)) := by ring
      rw [h1, zpow_add, zpow_neg_one, SmoothCircleDiff.mul_apply]
    rw [hfun]
    exact continuous_eval_inv_smoothCircleDiff.comp (continuous_fst.prodMk ih)

private lemma continuous_listZdFold_eval {d : ℕ} (v : Fin d → ℤ) :
    ∀ l : List (Fin d),
      Continuous (fun p : (Fin d → SmoothCircleDiff) × UnitAddCircle ↦ listZdFold p.1 v l p.2)
  | [] => by
    have hfun : (fun p : (Fin d → SmoothCircleDiff) × UnitAddCircle ↦ listZdFold p.1 v [] p.2) =
        Prod.snd := by ext p; simp [listZdFold]
    rw [hfun]; exact continuous_snd
  | i :: l => by
    have hfun : (fun p : (Fin d → SmoothCircleDiff) × UnitAddCircle ↦
          listZdFold p.1 v (i :: l) p.2) =
        fun p ↦ ((p.1 i) ^ (v i)) (listZdFold p.1 v l p.2) := by
      ext p; simp [listZdFold]
    rw [hfun]
    exact (continuous_eval_zpow_smoothCircleDiff (v i)).comp
      (((continuous_apply i).comp continuous_fst).prodMk (continuous_listZdFold_eval v l))

/-- Joint continuity of `(g, z) ↦ zdActionDiff g v z` on
`(Fin d → SmoothCircleDiff) × UnitAddCircle`. -/
theorem continuous_zdActionDiff_eval {d : ℕ} (v : Fin d → ℤ) :
    Continuous (fun p : (Fin d → SmoothCircleDiff) × UnitAddCircle ↦ zdActionDiff p.1 v p.2) :=
  continuous_listZdFold_eval v (List.finRange d)

/-- The locus `{ g : Fin d → SmoothCircleDiff | IsFreeSmoothZdAction g }` is a $G_\delta$ subset
of the Polish product space `Fin d → SmoothCircleDiff`. -/
theorem isGδ_isFreeSmoothZdAction (d : ℕ) :
    IsGδ { g : Fin d → SmoothCircleDiff | IsFreeSmoothZdAction g } := by
  let S_comm : Set (Fin d → SmoothCircleDiff) :=
    ⋂ (i : Fin d) (j : Fin d) (z : UnitAddCircle),
      { g : Fin d → SmoothCircleDiff | g i (g j z) = g j (g i z) }
  have hcomm_eq : { g : Fin d → SmoothCircleDiff | ∀ i j : Fin d, g i * g j = g j * g i } =
      S_comm := by
    ext g
    simp only [S_comm, mem_ofPred_eq, mem_iInter]
    refine ⟨fun h i j z ↦ ?_, fun h i j ↦ ?_⟩
    · have := congrArg (fun f : SmoothCircleDiff ↦ f z) (h i j)
      simpa [SmoothCircleDiff.mul_apply] using this
    · ext z
      exact h i j z
  have hcomm_closed : IsClosed S_comm := by
    have hap : ∀ k : Fin d, Continuous (fun g : Fin d → SmoothCircleDiff ↦ g k) :=
      continuous_apply
    have hc_eval : ∀ (k : Fin d) (w : (Fin d → SmoothCircleDiff) → UnitAddCircle),
        Continuous w → Continuous (fun g : Fin d → SmoothCircleDiff ↦ g k (w g)) :=
      fun k w hw ↦ continuous_eval_smoothCircleDiff.comp ((hap k).prodMk hw)
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun z ↦ ?_
    exact isClosed_eq (hc_eval i _ (hc_eval j _ continuous_const))
      (hc_eval j _ (hc_eval i _ continuous_const))
  let S_free_v : { v : Fin d → ℤ // v ≠ 0 } → Set (Fin d → SmoothCircleDiff) := fun v ↦
    { g : Fin d → SmoothCircleDiff | ∀ z : UnitAddCircle, zdActionDiff g v.1 z ≠ z }
  have hopen_v : ∀ v : { v : Fin d → ℤ // v ≠ 0 }, IsOpen (S_free_v v) := fun v ↦ by
    let F_v : Set ((Fin d → SmoothCircleDiff) × UnitAddCircle) :=
      { p | zdActionDiff p.1 v.1 p.2 = p.2 }
    have hFv_closed : IsClosed F_v := isClosed_eq (continuous_zdActionDiff_eval v.1) continuous_snd
    have himg_closed : IsClosed (Prod.fst '' F_v) :=
      isClosedMap_fst_of_compactSpace _ hFv_closed
    have hcompl_eq : S_free_v v = (Prod.fst '' F_v)ᶜ := by
      ext g
      simp [S_free_v, F_v]
    rw [hcompl_eq]
    exact himg_closed.isOpen_compl
  have hset_eq : { g : Fin d → SmoothCircleDiff | IsFreeSmoothZdAction g } =
      S_comm ∩ ⋂ v : { v : Fin d → ℤ // v ≠ 0 }, S_free_v v := by
    ext g
    simp only [IsFreeSmoothZdAction, mem_ofPred_eq, mem_inter_iff, mem_iInter, S_free_v,
      Subtype.forall]
    rw [← hcomm_eq]; rfl
  rw [hset_eq]
  exact hcomm_closed.isGδ.inter (IsGδ.iInter_of_isOpen hopen_v)

/-- `FreeSmoothZdCircleAction d` is a Polish space under its subspace topology from
`Fin d → SmoothCircleDiff`. -/
scoped instance instPolishSpaceFreeSmoothZdCircleAction (d : ℕ) :
    PolishSpace (FreeSmoothZdCircleAction d) :=
  (isGδ_isFreeSmoothZdAction d).polishSpace

/-- `FreeSmoothZdCircleAction d` carries its Borel $\sigma$-algebra. -/
theorem borelSpace_freeSmoothZdCircleAction (d : ℕ) :
    BorelSpace (FreeSmoothZdCircleAction d) :=
  inferInstance

/-- Two smooth $\mathbb{Z}^d$ circle actions $A, B \in \mathcal{A}_d$ are
**$\mathcal{D}$-conjugate** if a single circle homeomorphism $h \in \mathcal{D}$ simultaneously
conjugates the action of every $v \in \mathbb{Z}^d$. -/
def AreActionsConjugateIn {d : ℕ} (D : Set (UnitAddCircle ≃ₜ UnitAddCircle))
    (A B : FreeSmoothZdCircleAction d) : Prop :=
  ∃ h ∈ D, ∀ v : Fin d → ℤ,
    ⇑h ∘ ⇑(zdActionDiff B.1 v) ∘ ⇑h.symm = ⇑(zdActionDiff A.1 v)

private lemma conj_zpow_of_conj_gen {f₁ f₂ : SmoothCircleDiff} {h : UnitAddCircle ≃ₜ UnitAddCircle}
    (hc : ⇑h ∘ ⇑f₂ ∘ ⇑h.symm = ⇑f₁) (m : ℤ) :
    ⇑h ∘ ⇑(f₂ ^ m) ∘ ⇑h.symm = ⇑(f₁ ^ m) := by
  induction m using Int.induction_on with
  | zero =>
    ext z; simp
  | succ k ih =>
    ext z
    have hk : ∀ y, h ((f₂ ^ (k : ℤ)) (h.symm y)) = (f₁ ^ (k : ℤ)) y := congrFun ih
    have h1 : ∀ y, h (f₂ (h.symm y)) = f₁ y := congrFun hc
    have hrew2 : (f₂ ^ ((k : ℤ) + 1)) (h.symm z) = f₂ ((f₂ ^ (k : ℤ)) (h.symm z)) := by
      rw [add_comm, zpow_add, zpow_one, SmoothCircleDiff.mul_apply]
    have hrew1 : (f₁ ^ ((k : ℤ) + 1)) z = f₁ ((f₁ ^ (k : ℤ)) z) := by
      rw [add_comm, zpow_add, zpow_one, SmoothCircleDiff.mul_apply]
    simp only [comp_apply, hrew2, hrew1]
    rw [← hk z, ← h1 (h ((f₂ ^ (k : ℤ)) (h.symm z))), h.symm_apply_apply]
  | pred k ih =>
    ext z
    have hk : ∀ y, h ((f₂ ^ (-(k : ℤ))) (h.symm y)) = (f₁ ^ (-(k : ℤ))) y := congrFun ih
    have hinv : ∀ y, h (f₂⁻¹ (h.symm y)) = f₁⁻¹ y := fun y ↦ by
      have h1 := congrFun hc (f₁⁻¹ y)
      simp only [comp_apply] at h1
      have hf1 : f₁ (f₁⁻¹ y) = y := by
        change (f₁ * f₁⁻¹) y = y; rw [mul_inv_cancel, SmoothCircleDiff.one_apply]
      rw [hf1] at h1
      have hsymm := congrArg h.symm h1
      rw [h.symm_apply_apply] at hsymm
      have hf2 : f₂⁻¹ (f₂ (h.symm (f₁⁻¹ y))) = h.symm (f₁⁻¹ y) := by
        change (f₂⁻¹ * f₂) _ = _; rw [inv_mul_cancel, SmoothCircleDiff.one_apply]
      have h2 := congrArg (fun w ↦ h (f₂⁻¹ w)) hsymm.symm
      simpa only [hf2, h.apply_symm_apply] using h2
    have heq : -(k : ℤ) - 1 = (-1 : ℤ) + (-(k : ℤ)) := by ring
    simp only [comp_apply, heq, zpow_add, zpow_neg_one, SmoothCircleDiff.mul_apply]
    rw [← hk z, ← hinv (h ((f₂ ^ (-(k : ℤ))) (h.symm z))), h.symm_apply_apply]

/-- Generator characterization of `AreActionsConjugateIn`: conjugating a $\mathbb{Z}^d$ action for
all $v \in \mathbb{Z}^d$ is equivalent to simultaneously conjugating the $d$ standard generators. -/
theorem areActionsConjugateIn_iff_generators {d : ℕ} (D : Set (UnitAddCircle ≃ₜ UnitAddCircle))
    (A B : FreeSmoothZdCircleAction d) :
    AreActionsConjugateIn D A B ↔
      ∃ h ∈ D, ∀ i : Fin d, ⇑h ∘ ⇑(B.1 i) ∘ ⇑h.symm = ⇑(A.1 i) := by
  constructor
  · rintro ⟨h, hhD, hall⟩
    refine ⟨h, hhD, fun i ↦ ?_⟩
    simpa only [zdActionDiff_single] using hall (Pi.single i 1)
  · rintro ⟨h, hhD, hgen⟩
    refine ⟨h, hhD, fun v ↦ ?_⟩
    have hfold : ∀ l : List (Fin d),
        ⇑h ∘ ⇑(listZdFold B.1 v l) ∘ ⇑h.symm = ⇑(listZdFold A.1 v l) := by
      intro l
      induction l with
      | nil => ext z; simp [listZdFold]
      | cons i l ih =>
        ext z
        have hi : ∀ y, h ((B.1 i ^ v i) (h.symm y)) = (A.1 i ^ v i) y := fun y ↦ by
          simpa only [comp_apply] using congrFun (conj_zpow_of_conj_gen (hgen i) (v i)) y
        have hl := congrFun ih z
        simp only [comp_apply, listZdFold, SmoothCircleDiff.mul_apply] at hl ⊢
        rw [← hl, ← hi (h (listZdFold B.1 v l (h.symm z))), h.symm_apply_apply]
    exact hfold (List.finRange d)

/-- Monotonicity of `AreActionsConjugateIn` with respect to the regularity class `D`. -/
theorem areActionsConjugateIn_mono {d : ℕ} {D₁ D₂ : Set (UnitAddCircle ≃ₜ UnitAddCircle)}
    (hsub : D₁ ⊆ D₂) {A B : FreeSmoothZdCircleAction d}
    (h : AreActionsConjugateIn D₁ A B) : AreActionsConjugateIn D₂ A B := by
  obtain ⟨g, hg, hc⟩ := h
  exact ⟨g, hsub hg, hc⟩

/-- Equivalence relation of $\mathcal{D}$-conjugacy on `FreeSmoothZdCircleAction d` when
$\mathcal{D}$ is a conjugacy group. -/
def actionConjSetoid (d : ℕ) (D : Set (UnitAddCircle ≃ₜ UnitAddCircle)) (hG : IsConjugacyGroup D) :
    Setoid (FreeSmoothZdCircleAction d) where
  r := AreActionsConjugateIn D
  iseqv := by
    obtain ⟨hrefl, hsymm, htrans⟩ := (isConjugacyGroup_iff D).mp hG
    exact
      { refl := fun _ ↦ ⟨Homeomorph.refl _, hrefl, fun _ ↦ rfl⟩
        symm := fun ⟨h, hh, heq⟩ ↦ ⟨h.symm, hsymm h hh, fun v ↦ by
          ext x
          simp only [comp_apply, Homeomorph.symm_symm]
          rw [← heq v]
          simp only [comp_apply, Homeomorph.symm_apply_apply]⟩
        trans := fun ⟨h₁, hh₁, heq₁⟩ ⟨h₂, hh₂, heq₂⟩ ↦
          ⟨h₂.trans h₁, htrans h₁ hh₁ h₂ hh₂, fun v ↦ by
            ext x
            simp only [comp_apply, Homeomorph.trans_apply, Homeomorph.symm_trans_apply]
            rw [← heq₁ v, ← heq₂ v]
            rfl⟩ }

end FreeSmoothZdActionSpace

section Lemma62HanclLinearIndependence

/-- **Lemma 6.2 (`lem:Indep`, §6, lines 842–851; Hančl Theorem 2.1)**: if positive integer
sequences $(a_{i, n})$ and $(b_{i, n})$ ($i \in \mathrm{Fin}\ d$, $d \ge 1$) eventually satisfy
Hančl's divisibility, super-exponential growth, numerator upper bound, pairwise dominance, and
denominator proximity conditions for some $\varepsilon > 0$, then $1$ together with the $1$-indexed
series $\sum_{n=0}^\infty b_{i, n+1} / a_{i, n+1}$ ($i \in \mathrm{Fin}\ d$) — as well as $1$
together with the $0$-indexed series $\sum_{n=0}^\infty b_{i, n} / a_{i, n}$ — are linearly
independent over $\mathbb{Q}$ (and hence over $\mathbb{Z}$). -/
theorem lem_indep_hancl {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {a b : Fin d → ℕ → ℕ}
    (ha_pos : ∀ i n, 0 < a i n) (hb_pos : ∀ i, ∀ᶠ n : ℕ in atTop, 0 < b i n)
    (ha0_dvd : ∀ᶠ n : ℕ in atTop, a ⟨0, hd⟩ n ∣ a ⟨0, hd⟩ (n + 1))
    (ha0_growth : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - 1)) ≤
        (a ⟨0, hd⟩ (n + 1) : ℝ) / (a ⟨0, hd⟩ n : ℝ))
    (hb_bound : ∀ i, ∀ᶠ n : ℕ in atTop,
      (b i n : ℝ) < (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n)))
    (hdom : ∀ i j : Fin d, j < i →
      Tendsto (fun n ↦ ((a i n : ℝ) * (b j n : ℝ)) / ((b i n : ℝ) * (a j n : ℝ)))
        atTop (𝓝 0))
    (ha_upper : ∀ i, ∀ᶠ n : ℕ in atTop,
      (a i n : ℝ) *
        (2 : ℝ) ^ (-((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n))) <
        (a ⟨0, hd⟩ n : ℝ))
    (ha_lower : ∀ i, ∀ᶠ n : ℕ in atTop,
      (a ⟨0, hd⟩ n : ℝ) < (a i n : ℝ) *
        (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + ε) * Real.sqrt n))) :
    LinearIndependent ℚ
      (fun x : Option (Fin d) ↦
        Option.elim x (1 : ℝ)
          (fun i : Fin d ↦ ∑' n : ℕ, (b i (n + 1) : ℝ) / (a i (n + 1) : ℝ))) ∧
    LinearIndependent ℚ
      (fun x : Option (Fin d) ↦
        Option.elim x (1 : ℝ)
          (fun i : Fin d ↦ ∑' n : ℕ, (b i n : ℝ) / (a i n : ℝ))) :=
  ⟨NumberTheory.hancl_linearIndependent_real_succ hd hε ha_pos hb_pos ha0_dvd ha0_growth
      hb_bound hdom ha_upper ha_lower,
    NumberTheory.hancl_linearIndependent_real hd hε ha_pos hb_pos ha0_dvd ha0_growth
      hb_bound hdom ha_upper ha_lower⟩

end Lemma62HanclLinearIndependence

section DyadicHigherRankConstructionAndMainTheoremB

private def zdWordExtend {m : ℕ} (w : Fin m → Bool) : ℕ → Bool :=
  fun i ↦ if hi : i < m then w ⟨i, hi⟩ else false

private lemma stageConjDiff_congr_params {s₁ s₂ n q₁ q₂ : ℕ}
    {hs₁ : 1 ≤ s₁} {hs₂ : 1 ≤ s₂} {hn : 1 ≤ n} {hq₁ : 20 ≤ q₁} {hq₂ : 20 ≤ q₂}
    {b₁ b₂ : Bool} (hs : s₁ = s₂) (hq : q₁ = q₂) (hb : b₁ = b₂) :
    stageConjDiff hs₁ hn hq₁ b₁ = stageConjDiff hs₂ hn hq₂ b₂ := by
  subst hs; subst hq; subst hb; rfl

private noncomputable def zdCumulRaw (q : ℕ → ℕ) (hq : ∀ i, 20 ≤ q i) (a : ℕ → Bool) :
    ℕ → SmoothCircleDiff
  | 0 => 1
  | k + 1 =>
    zdCumulRaw q hq a k * stageConjDiff (s := 1) le_rfl (Nat.succ_pos k) (hq k) (a k)

private lemma zdCumulRaw_congr {q₁ q₂ : ℕ → ℕ} {hq₁ : ∀ i, 20 ≤ q₁ i} {hq₂ : ∀ i, 20 ≤ q₂ i}
    {a₁ a₂ : ℕ → Bool} {m : ℕ}
    (hq : ∀ i < m, q₁ i = q₂ i) (ha : ∀ i < m, a₁ i = a₂ i) :
    zdCumulRaw q₁ hq₁ a₁ m = zdCumulRaw q₂ hq₂ a₂ m := by
  induction m with
  | zero => simp [zdCumulRaw]
  | succ k ih =>
    simp only [zdCumulRaw]
    rw [ih (fun i hi ↦ hq i (Nat.lt_succ_of_lt hi)) (fun i hi ↦ ha i (Nat.lt_succ_of_lt hi))]
    congr 1
    exact stageConjDiff_congr_params rfl (hq k (Nat.lt_succ_self k)) (ha k (Nat.lt_succ_self k))

private noncomputable def zdMaxCumulNorm (q : ℕ → ℕ) (hq : ∀ i, 20 ≤ q i) (k : ℕ) : ℝ :=
  Finset.univ.sup' ⟨fun _ ↦ false, Finset.mem_univ _⟩ fun w : Fin (k + 1) → Bool ↦
    symmCkNorm (k + 2) (zdCumulRaw q hq (zdWordExtend w) (k + 1))

private lemma symmCkNorm_zdCumulRaw_le (q : ℕ → ℕ) (hq : ∀ i, 20 ≤ q i) (k : ℕ)
    (a : ℕ → Bool) :
    symmCkNorm (k + 2) (zdCumulRaw q hq a (k + 1)) ≤ zdMaxCumulNorm q hq k := by
  let w : Fin (k + 1) → Bool := fun j ↦ a j
  have heq : zdCumulRaw q hq a (k + 1) = zdCumulRaw q hq (zdWordExtend w) (k + 1) :=
    zdCumulRaw_congr (fun _ _ ↦ rfl) (fun i hi ↦ by simp [zdWordExtend, hi, w])
  rw [heq]
  exact Finset.le_sup'
    (fun w' : Fin (k + 1) → Bool ↦ symmCkNorm (k + 2) (zdCumulRaw q hq (zdWordExtend w') (k + 1)))
    (Finset.mem_univ w)

private noncomputable def zdStepExponent (d k : ℕ) (q_raw : ℕ → ℕ) : ℕ :=
  let q_safe : ℕ → ℕ := fun i ↦ max 128 (q_raw i)
  let hq20 : ∀ i, 20 ≤ q_safe i := fun i ↦ (by norm_num : 20 ≤ 128).trans (le_max_left _ _)
  let M_k : ℝ := zdMaxCumulNorm q_safe hq20 k
  let B_abc : ℕ :=
    64 * 2 ^ (k + 3) * abcDerivBase ^ (2 * (k + 1)) *
      ∏ i ∈ Finset.range (k + 1), (q_safe i) ^ (16 * (i + 1))
  let R_rot : ℝ :=
    4 * (3 : ℝ) ^ (d * (k + 1)) *
      (2 * ((k : ℝ) + 1) ^ 2 * conjRotConst (k + 1) * M_k ^ (k + 2))
  max ((d + 1) ^ k + 2 * d + 4) (max B_abc (⌈R_rot⌉₊ + 1))

private lemma add_le_zdStepExponent (d k : ℕ) (q_raw : ℕ → ℕ) :
    (d + 1) ^ k + 2 * d + 4 ≤ zdStepExponent d k q_raw :=
  le_max_left _ _

private lemma abc_le_zdStepExponent (d k : ℕ) (q_raw : ℕ → ℕ) :
    64 * 2 ^ (k + 3) * abcDerivBase ^ (2 * (k + 1)) *
      (∏ i ∈ Finset.range (k + 1), (max 128 (q_raw i)) ^ (16 * (i + 1))) ≤
        zdStepExponent d k q_raw :=
  (le_max_left _ _).trans (le_max_right _ _)

private lemma ceil_rot_le_zdStepExponent (d k : ℕ) (q_raw : ℕ → ℕ) :
    let q_safe : ℕ → ℕ := fun i ↦ max 128 (q_raw i)
    let hq20 : ∀ i, 20 ≤ q_safe i := fun i ↦ (by norm_num : 20 ≤ 128).trans (le_max_left _ _)
    let M_k : ℝ := zdMaxCumulNorm q_safe hq20 k
    let R_rot : ℝ :=
      4 * (3 : ℝ) ^ (d * (k + 1)) *
        (2 * ((k : ℝ) + 1) ^ 2 * conjRotConst (k + 1) * M_k ^ (k + 2))
    ⌈R_rot⌉₊ + 1 ≤ zdStepExponent d k q_raw :=
  (le_max_right _ _).trans (le_max_right _ _)

private noncomputable def zdPrefixQ (d : ℕ) : ℕ → (ℕ → ℕ)
  | 0 => fun _ ↦ 128
  | k + 1 =>
    let q_prev := zdPrefixQ d k
    let q_safe : ℕ → ℕ := fun i ↦ max 128 (q_prev i)
    let r_k := zdStepExponent d k q_prev
    Function.update q_prev (k + 1) (2 ^ r_k * (q_safe k) ^ 2)

private lemma zdPrefixQ_eq_of_le (d : ℕ) {i m : ℕ} (him : i ≤ m) :
    zdPrefixQ d m i = zdPrefixQ d i i := by
  induction m with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ k ih =>
    rcases eq_or_lt_of_le him with rfl | hlt
    · rfl
    · have hne : i ≠ k + 1 := hlt.ne
      have h1 : zdPrefixQ d (k + 1) i = zdPrefixQ d k i := Function.update_of_ne hne _ _
      exact h1.trans (ih (Nat.lt_succ_iff.mp hlt))

/-- Dyadic denominator sequence $q_k = \text{zdDenom } d\ k$ ($q_0 = 128$,
$q_{k+1} = l_k q_k^2$) for Section 6. -/
noncomputable def zdDenom (d k : ℕ) : ℕ :=
  zdPrefixQ d k k

/-- Dyadic multiplier $l_k = 2^{r_k}$ (`eq:l`, §6, line 858) at stage $k$. -/
noncomputable def zdStepL (d k : ℕ) : ℕ :=
  2 ^ (zdStepExponent d k (zdPrefixQ d k))

private lemma zdDenom_zero (d : ℕ) : zdDenom d 0 = 128 := rfl

private lemma one_twenty_eight_le_zdPrefixQ (d : ℕ) :
    ∀ (m i : ℕ), 128 ≤ zdPrefixQ d m i
  | 0, _ => le_rfl
  | k + 1, i => by
    dsimp only [zdPrefixQ]
    by_cases hi : i = k + 1
    · rw [hi, Function.update_self]
      have h1 : 1 ≤ 2 ^ (zdStepExponent d k (zdPrefixQ d k)) := Nat.one_le_two_pow
      have h2 : 128 ≤ (max 128 (zdPrefixQ d k k)) ^ 2 := by
        have h128 : 128 ≤ max 128 (zdPrefixQ d k k) := le_max_left _ _
        nlinarith
      nlinarith
    · rw [Function.update_of_ne hi]
      exact one_twenty_eight_le_zdPrefixQ d k i

private lemma zdDenom_succ (d k : ℕ) :
    zdDenom d (k + 1) = zdStepL d k * (zdDenom d k) ^ 2 := by
  dsimp only [zdDenom, zdStepL, zdPrefixQ]
  rw [Function.update_self]
  have hmax : max 128 (zdPrefixQ d k k) = zdPrefixQ d k k :=
    max_eq_right (one_twenty_eight_le_zdPrefixQ d k k)
  rw [hmax]

private lemma zdDenom_is_two_pow (d : ℕ) :
    ∀ k : ℕ, ∃ e : ℕ, 7 ≤ e ∧ zdDenom d k = 2 ^ e
  | 0 => ⟨7, le_rfl, by norm_num [zdDenom_zero]⟩
  | k + 1 => by
    obtain ⟨e, he7, he_eq⟩ := zdDenom_is_two_pow d k
    refine ⟨zdStepExponent d k (zdPrefixQ d k) + e * 2, by omega, ?_⟩
    rw [zdDenom_succ, zdStepL, he_eq, ← pow_mul, ← pow_add]

/-- Canonical `AbCScaleDenom` (`scale _ = 1`) attached to `zdDenom d` in Section 6. -/
noncomputable def zdAbCScaleDenom (d : ℕ) : AbCScaleDenom where
  scale := fun _ ↦ 1
  q := zdDenom d
  one_le_scale := fun _ ↦ le_rfl
  scale_le_two_pow := fun _ ↦ Nat.one_le_two_pow
  q0_ge := by rw [zdDenom_zero]
  q_dvd := fun k ↦ by
    rw [zdDenom_succ, sq]
    exact ⟨zdStepL d k * zdDenom d k, by ring⟩
  q_growth := fun k ↦ by
    rw [zdDenom_succ]
    let r_k := zdStepExponent d k (zdPrefixQ d k)
    have hr_ge : 64 * 2 ^ (k + 3) * abcDerivBase ^ (2 * (k + 1)) *
        (∏ i ∈ Finset.range (k + 1), (zdDenom d i) ^ (16 * (i + 1))) ≤ r_k := by
      have hprod_eq : (∏ i ∈ Finset.range (k + 1),
            (max 128 (zdPrefixQ d k i)) ^ (16 * (i + 1))) =
          ∏ i ∈ Finset.range (k + 1), (zdDenom d i) ^ (16 * (i + 1)) :=
        Finset.prod_congr rfl fun i hi ↦ by
          have hle : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [max_eq_right (one_twenty_eight_le_zdPrefixQ d k i), zdPrefixQ_eq_of_le d hle]
          rfl
      have h1 := abc_le_zdStepExponent d k (zdPrefixQ d k)
      rwa [hprod_eq] at h1
    have hpow_ge : r_k ≤ zdStepL d k := Nat.lt_two_pow_self.le
    have hq_pos : 1 ≤ (zdDenom d k) ^ 2 :=
      pow_pos (Nat.lt_of_lt_of_le (by norm_num : 0 < 128) (one_twenty_eight_le_zdPrefixQ d k k)) 2
    exact hr_ge.trans (hpow_ge.trans (Nat.le_mul_of_pos_right _ hq_pos))

/-- Numerator sequence $p^{(i)}_k \in \mathbb{Z}$ (`eq:dAlpha`, §6, lines 856–864). -/
noncomputable def zdNum (d : ℕ) (i : Fin d) : ℕ → ℤ
  | 0 => 1
  | k + 1 => zdNum d i k * (zdStepL d k : ℤ) * (zdDenom d k : ℤ) + (3 ^ (i.1 * (k + 1)) : ℤ)

/-- Every numerator $p^{(i)}_k$ is odd and coprime to the power-of-$2$ denominator $q_k$ (§6,
line 864). -/
theorem odd_and_isCoprime_zdNum (d : ℕ) (i : Fin d) (k : ℕ) :
    Odd (zdNum d i k) ∧ IsCoprime (zdNum d i k) (zdDenom d k : ℤ) := by
  have hodd : Odd (zdNum d i k) := by
    cases k with
    | zero => exact odd_one
    | succ m =>
      rw [zdNum]
      obtain ⟨e, he7, he_eq⟩ := zdDenom_is_two_pow d m
      have heven_q : Even (zdDenom d m : ℤ) := by
        obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ e)
        rw [he_eq, pow_succ']; push_cast
        exact even_two_mul _
      have heven_prod : Even (zdNum d i m * (zdStepL d m : ℤ) * (zdDenom d m : ℤ)) :=
        heven_q.mul_left _
      have hodd_3 : Odd ((3 ^ (i.1 * (m + 1)) : ℕ) : ℤ) := by
        exact_mod_cast Odd.pow (by decide : Odd 3)
      exact heven_prod.add_odd hodd_3
  refine ⟨hodd, ?_⟩
  obtain ⟨e, _, he_eq⟩ := zdDenom_is_two_pow d k
  rw [he_eq, Nat.cast_pow, Nat.cast_ofNat]
  refine IsCoprime.pow_right ?_
  obtain ⟨m, hm⟩ := hodd
  refine ⟨1, -m, ?_⟩
  rw [hm]; ring

/-- Exact rational recurrence $\alpha^{(i)}_{k+1} = \alpha^{(i)}_k + 3^{i (k + 1)} / q_{k+1}$
(`eq:dAlpha`, §6, line 862). -/
theorem zdRat_succ (d : ℕ) (i : Fin d) (k : ℕ) :
    (zdNum d i (k + 1) : ℝ) / (zdDenom d (k + 1) : ℝ) =
      (zdNum d i k : ℝ) / (zdDenom d k : ℝ) +
        (3 ^ (i.1 * (k + 1)) : ℝ) / (zdDenom d (k + 1) : ℝ) := by
  have hqk_pos : (0 : ℝ) < zdDenom d k :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (one_twenty_eight_le_zdPrefixQ d k k))
  have hl_pos : (0 : ℝ) < zdStepL d k := by unfold zdStepL; positivity
  have hsucc_cast : (zdDenom d (k + 1) : ℝ) = (zdStepL d k : ℝ) * (zdDenom d k : ℝ) ^ 2 := by
    exact_mod_cast zdDenom_succ d k
  rw [zdNum, hsucc_cast]
  push_cast
  field_simp [hqk_pos.ne', hl_pos.ne']

private lemma zdRat_eq_sum_range (d : ℕ) (i : Fin d) :
    ∀ m : ℕ, (zdNum d i m : ℝ) / (zdDenom d m : ℝ) =
      ∑ n ∈ Finset.range (m + 1), (3 ^ (i.1 * n) : ℝ) / (zdDenom d n : ℝ)
  | 0 => by simp [zdNum]
  | k + 1 => by
    rw [Finset.sum_range_succ, ← zdRat_eq_sum_range d i k, zdRat_succ]

/-- Limit rotation numbers $\alpha^{(i)} = \sum_{n=0}^\infty 3^{i n} / q_n$ (§6, line 874). -/
noncomputable def zdLimitAlpha (d : ℕ) (i : Fin d) : ℝ :=
  ∑' n : ℕ, (3 ^ (i.1 * n) : ℝ) / (zdDenom d n : ℝ)

private lemma four_mul_three_pow_mul_zdDenom_le_succ (d k : ℕ) :
    4 * 3 ^ d * zdDenom d k ≤ zdDenom d (k + 1) := by
  rw [zdDenom_succ, sq]
  have hr : 2 * d + 4 ≤ zdStepExponent d k (zdPrefixQ d k) := by
    have h1 := add_le_zdStepExponent d k (zdPrefixQ d k)
    omega
  have h3_le_4 : 3 ^ d ≤ 2 ^ (2 * d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) d
  have h4_mul : 4 * 3 ^ d ≤ zdStepL d k := by
    calc 4 * 3 ^ d ≤ 2 ^ 2 * 2 ^ (2 * d) := Nat.mul_le_mul_left 4 h3_le_4
      _ = 2 ^ (2 + 2 * d) := (pow_add 2 2 (2 * d)).symm
      _ ≤ 2 ^ (2 * d + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ zdStepL d k := Nat.pow_le_pow_right (by norm_num) hr
  have hq1 : 1 ≤ zdDenom d k := (zdAbCScaleDenom d).one_le_q k
  calc 4 * 3 ^ d * zdDenom d k
      ≤ zdStepL d k * zdDenom d k := Nat.mul_le_mul_right _ h4_mul
    _ ≤ zdStepL d k * (zdDenom d k * zdDenom d k) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hq1)

private lemma zdSeriesTerm_succ_le_quarter (d : ℕ) (i : Fin d) (n : ℕ) :
    (3 ^ (i.1 * (n + 1)) : ℝ) / (zdDenom d (n + 1) : ℝ) ≤
      (1 / 4 : ℝ) * ((3 ^ (i.1 * n) : ℝ) / (zdDenom d n : ℝ)) := by
  have hqn_pos : (0 : ℝ) < zdDenom d n := by exact_mod_cast (zdAbCScaleDenom d).one_le_q n
  have hq1_pos : (0 : ℝ) < zdDenom d (n + 1) := by
    exact_mod_cast (zdAbCScaleDenom d).one_le_q (n + 1)
  have hden : 4 * (3 : ℝ) ^ d * (zdDenom d n : ℝ) ≤ zdDenom d (n + 1) := by
    exact_mod_cast four_mul_three_pow_mul_zdDenom_le_succ d n
  have hi_le : (3 : ℝ) ^ i.1 ≤ (3 : ℝ) ^ d :=
    pow_le_pow_right₀ (by norm_num) i.2.le
  have hnum : (3 ^ (i.1 * (n + 1)) : ℝ) = (3 ^ (i.1 * n) : ℝ) * (3 : ℝ) ^ i.1 := by
    rw [Nat.mul_succ, pow_add]
  rw [hnum, show (1 / 4 : ℝ) * ((3 ^ (i.1 * n) : ℝ) / (zdDenom d n : ℝ)) =
    (3 ^ (i.1 * n) : ℝ) / (4 * (zdDenom d n : ℝ)) by ring]
  rw [div_le_div_iff₀ hq1_pos (by positivity)]
  calc ((3 ^ (i.1 * n) : ℝ) * (3 : ℝ) ^ i.1) * (4 * (zdDenom d n : ℝ))
      ≤ ((3 ^ (i.1 * n) : ℝ) * (3 : ℝ) ^ d) * (4 * (zdDenom d n : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hi_le (by positivity)) (by positivity)
    _ = (3 ^ (i.1 * n) : ℝ) * (4 * (3 : ℝ) ^ d * (zdDenom d n : ℝ)) := by ring
    _ ≤ (3 ^ (i.1 * n) : ℝ) * (zdDenom d (n + 1) : ℝ) :=
        mul_le_mul_of_nonneg_left hden (by positivity)

private lemma zdSeriesTerm_pos (d : ℕ) (i : Fin d) (n : ℕ) :
    0 < (3 ^ (i.1 * n) : ℝ) / (zdDenom d n : ℝ) := by
  have hq : (0 : ℝ) < zdDenom d n := by exact_mod_cast (zdAbCScaleDenom d).one_le_q n
  positivity

private lemma summable_zdSeriesTerm (d : ℕ) (i : Fin d) :
    Summable (fun n : ℕ ↦ (3 ^ (i.1 * n) : ℝ) / (zdDenom d n : ℝ)) := by
  let u : ℕ → ℝ := fun n ↦ (3 ^ (i.1 * n) : ℝ) / (zdDenom d n : ℝ)
  have hle : ∀ n : ℕ, u n ≤ u 0 * (1 / 4 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      calc u (m + 1) ≤ (1 / 4 : ℝ) * u m := zdSeriesTerm_succ_le_quarter d i m
        _ ≤ (1 / 4 : ℝ) * (u 0 * (1 / 4 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = u 0 * (1 / 4 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  exact Summable.of_nonneg_of_le (fun n ↦ (zdSeriesTerm_pos d i n).le) hle
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (u 0))

private lemma zdLimitAlpha_err_bounds (d : ℕ) (i : Fin d) (k : ℕ) :
    (3 ^ (i.1 * (k + 1)) : ℝ) / (zdDenom d (k + 1) : ℝ) ≤
        zdLimitAlpha d i - (zdNum d i k : ℝ) / (zdDenom d k : ℝ) ∧
      zdLimitAlpha d i - (zdNum d i k : ℝ) / (zdDenom d k : ℝ) ≤
        2 * ((3 ^ (i.1 * (k + 1)) : ℝ) / (zdDenom d (k + 1) : ℝ)) := by
  let u : ℕ → ℝ := fun n ↦ (3 ^ (i.1 * n) : ℝ) / (zdDenom d n : ℝ)
  have hsum : Summable u := summable_zdSeriesTerm d i
  have htail_eq : zdLimitAlpha d i - (zdNum d i k : ℝ) / (zdDenom d k : ℝ) =
      ∑' m : ℕ, u (m + (k + 1)) := by
    unfold zdLimitAlpha
    rw [zdRat_eq_sum_range d i k, ← hsum.sum_add_tsum_nat_add (k + 1)]
    change (∑ n ∈ Finset.range (k + 1), u n + ∑' m : ℕ, u (m + (k + 1))) -
        ∑ n ∈ Finset.range (k + 1), u n = ∑' m : ℕ, u (m + (k + 1))
    ring
  rw [htail_eq]
  have hsum_shift : Summable (fun m : ℕ ↦ u (m + (k + 1))) :=
    hsum.comp_injective (add_left_injective (k + 1))
  have hlo : u (k + 1) ≤ ∑' m : ℕ, u (m + (k + 1)) := by
    simpa only [zero_add] using hsum_shift.le_tsum 0 fun m _ ↦ by dsimp [u]; positivity
  have hgeom_le : ∀ m : ℕ, u (m + (k + 1)) ≤ u (k + 1) * (1 / 2 : ℝ) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ r ih =>
      have h1 : u ((r + 1) + (k + 1)) = u ((r + (k + 1)) + 1) := by congr 1; omega
      rw [h1]
      calc u ((r + (k + 1)) + 1)
          ≤ (1 / 4 : ℝ) * u (r + (k + 1)) := zdSeriesTerm_succ_le_quarter d i (r + (k + 1))
        _ ≤ (1 / 2 : ℝ) * (u (k + 1) * (1 / 2 : ℝ) ^ r) :=
            mul_le_mul (by norm_num) ih (by dsimp [u]; positivity) (by norm_num)
        _ = u (k + 1) * (1 / 2 : ℝ) ^ (r + 1) := by rw [pow_succ]; ring
  have hhi : ∑' m : ℕ, u (m + (k + 1)) ≤ 2 * u (k + 1) := by
    calc ∑' m : ℕ, u (m + (k + 1))
        ≤ ∑' m : ℕ, u (k + 1) * (1 / 2 : ℝ) ^ m :=
          hsum_shift.tsum_le_tsum hgeom_le
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      _ = u (k + 1) * ∑' m : ℕ, (1 / 2 : ℝ) ^ m := tsum_mul_left
      _ = u (k + 1) * 2 := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      _ = 2 * u (k + 1) := mul_comm _ _
  exact ⟨hlo, hhi⟩

private lemma zdLimitAlpha_step_and_hat_bounds (d : ℕ) (i : Fin d) :
    let P := zdAbCScaleDenom d
    (∀ (a : ℕ → Bool) (n : ℕ),
      ckDist (n + 1) (abcStageDiff P (zdNum d i) a (n + 1))
        (abcStageDiff P (zdNum d i) a n) ≤ 1 / ((n : ℝ) + 1) ^ 2) ∧
    (∀ (a : ℕ → Bool) (n : ℕ),
      ckDist (n + 1) (abcStageDiff P (zdNum d i) a (n + 1))
        (abcHatDiff P (zdLimitAlpha d i) a (n + 1)) ≤ 1 / ((n : ℝ) + 1) ^ 2) := by
  let P := zdAbCScaleDenom d
  refine step_and_hat_bounds_of_err_le P (zdNum d i) (zdLimitAlpha d i)
    (fun k ↦ ?_) (fun a k ↦ ?_)
  · obtain ⟨hlo_k, -⟩ := zdLimitAlpha_err_bounds d i k
    obtain ⟨hlo_1, hhi_1⟩ := zdLimitAlpha_err_bounds d i (k + 1)
    have hpos_k : 0 < zdLimitAlpha d i - (zdNum d i k : ℝ) / (zdDenom d k : ℝ) :=
      lt_of_lt_of_le (zdSeriesTerm_pos d i (k + 1)) hlo_k
    have hpos_1 : 0 < zdLimitAlpha d i - (zdNum d i (k + 1) : ℝ) / (zdDenom d (k + 1) : ℝ) :=
      lt_of_lt_of_le (zdSeriesTerm_pos d i (k + 2)) hlo_1
    change |zdLimitAlpha d i - (zdNum d i (k + 1) : ℝ) / (zdDenom d (k + 1) : ℝ)| <
      |zdLimitAlpha d i - (zdNum d i k : ℝ) / (zdDenom d k : ℝ)|
    rw [abs_of_pos hpos_1, abs_of_pos hpos_k]
    have hqstep := zdSeriesTerm_succ_le_quarter d i (k + 1)
    have hpos_term : 0 < (3 ^ (i.1 * (k + 1)) : ℝ) / (zdDenom d (k + 1) : ℝ) :=
      zdSeriesTerm_pos d i (k + 1)
    linarith
  · obtain ⟨hlo_k, hhi_k⟩ := zdLimitAlpha_err_bounds d i k
    have hpos_k : 0 < zdLimitAlpha d i - (zdNum d i k : ℝ) / (zdDenom d k : ℝ) :=
      lt_of_lt_of_le (zdSeriesTerm_pos d i (k + 1)) hlo_k
    change |zdLimitAlpha d i - (zdNum d i k : ℝ) / (zdDenom d k : ℝ)| ≤ _
    rw [abs_of_pos hpos_k]
    let q_safe : ℕ → ℕ := fun j ↦ max 128 (zdPrefixQ d k j)
    let hq20 : ∀ j, 20 ≤ q_safe j := fun j ↦ (by norm_num : 20 ≤ 128).trans (le_max_left _ _)
    have hcum_eq : cumulConjDiff P a (k + 1) = zdCumulRaw q_safe hq20 a (k + 1) := by
      have haux : ∀ m ≤ k + 1, cumulConjDiff P a m = zdCumulRaw q_safe hq20 a m := by
        intro m hm
        induction m with
        | zero => simp [zdCumulRaw]
        | succ r ih =>
          rw [cumulConjDiff_succ, zdCumulRaw, ih (Nat.le_of_succ_le hm)]
          congr 1
          have hqr : P.q r = q_safe r := by
            dsimp only [P, zdAbCScaleDenom, q_safe]
            rw [max_eq_right (one_twenty_eight_le_zdPrefixQ d k r),
              zdPrefixQ_eq_of_le d (by omega : r ≤ k)]
            rfl
          rw [AbCScaleDenom.stageDiff_def]
          exact stageConjDiff_congr_params (rfl : P.scale r = 1) hqr rfl
      exact haux (k + 1) le_rfl
    let M_k : ℝ := zdMaxCumulNorm q_safe hq20 k
    have hnorm_le : symmCkNorm (k + 2) (cumulConjDiff P a (k + 1)) ≤ M_k := by
      rw [hcum_eq]; exact symmCkNorm_zdCumulRaw_le q_safe hq20 k a
    have hS1 : 1 ≤ symmCkNorm (k + 2) (cumulConjDiff P a (k + 1)) :=
      one_le_symmCkNorm (by omega) _
    have hC1 : 1 ≤ conjRotConst (k + 1) := one_le_conjRotConst (k + 1)
    let R_rot : ℝ :=
      4 * (3 : ℝ) ^ (d * (k + 1)) *
        (2 * ((k : ℝ) + 1) ^ 2 * conjRotConst (k + 1) * M_k ^ (k + 2))
    have hR_le_q : R_rot ≤ zdDenom d (k + 1) := by
      have hr_ceil : ⌈R_rot⌉₊ + 1 ≤ zdStepExponent d k (zdPrefixQ d k) :=
        ceil_rot_le_zdStepExponent d k (zdPrefixQ d k)
      have hceil_le : R_rot ≤ (zdStepExponent d k (zdPrefixQ d k) : ℝ) :=
        (Nat.le_ceil R_rot).trans (by exact_mod_cast (Nat.le_succ_of_le le_rfl).trans hr_ceil)
      have hpow_ge : (zdStepExponent d k (zdPrefixQ d k) : ℝ) ≤ zdStepL d k := by
        exact_mod_cast Nat.lt_two_pow_self.le
      have hq1_ge : (zdStepL d k : ℝ) ≤ zdDenom d (k + 1) := by
        rw [zdDenom_succ]
        have hq2_pos : 1 ≤ (zdDenom d k) ^ 2 := Nat.one_le_pow 2 _ (P.one_le_q k)
        exact_mod_cast Nat.le_mul_of_pos_right (zdStepL d k) hq2_pos
      exact hceil_le.trans (hpow_ge.trans hq1_ge)
    let W_a : ℝ := 2 * ((k : ℝ) + 1) ^ 2 * conjRotConst (k + 1) *
      (symmCkNorm (k + 2) (cumulConjDiff P a (k + 1))) ^ (k + 2)
    have hWa_pos : 0 < W_a :=
      mul_pos (mul_pos (by positivity) (zero_lt_one.trans_le hC1))
        (pow_pos (zero_lt_one.trans_le hS1) (k + 2))
    have hWa_le : W_a ≤ 2 * ((k : ℝ) + 1) ^ 2 * conjRotConst (k + 1) * M_k ^ (k + 2) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans hS1) hnorm_le (k + 2)) (by positivity)
    have hi_pow : (3 ^ (i.1 * (k + 1)) : ℝ) ≤ (3 : ℝ) ^ (d * (k + 1)) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right (k + 1) i.2.le)
    have hq1_pos : (0 : ℝ) < zdDenom d (k + 1) := by exact_mod_cast P.one_le_q (k + 1)
    refine hhi_k.trans ?_
    rw [show 2 * ((3 ^ (i.1 * (k + 1)) : ℝ) / (zdDenom d (k + 1) : ℝ)) =
      (2 * (3 ^ (i.1 * (k + 1)) : ℝ)) / (zdDenom d (k + 1) : ℝ) by ring]
    rw [div_le_div_iff₀ hq1_pos hWa_pos, one_mul]
    calc (2 * (3 ^ (i.1 * (k + 1)) : ℝ)) * W_a
        ≤ (4 * (3 : ℝ) ^ (d * (k + 1))) *
            (2 * ((k : ℝ) + 1) ^ 2 * conjRotConst (k + 1) * M_k ^ (k + 2)) :=
          mul_le_mul
            (by linarith [hi_pow, show (0 : ℝ) ≤ (3 : ℝ) ^ (d * (k + 1)) by positivity])
            hWa_le hWa_pos.le (by positivity)
      _ = R_rot := rfl
      _ ≤ zdDenom d (k + 1) := hR_le_q

/-- $\mathbb{Q}$-linear independence of $1$ and the $d$ rotation numbers
$\alpha^{(0)}, \dots, \alpha^{(d-1)}$ constructed in Section 6 (via Hančl's Theorem 2.1, Lemma 6.2).
-/
theorem linearIndependent_rat_zdLimitAlpha {d : ℕ} (hd : 2 ≤ d) :
    LinearIndependent ℚ
      (fun x : Option (Fin d) ↦ Option.elim x (1 : ℝ) (zdLimitAlpha d)) := by
  have hd1 : 1 ≤ d := by omega
  let a_seq : Fin d → ℕ → ℕ := fun _ n ↦ zdDenom d n
  let b_seq : Fin d → ℕ → ℕ := fun i n ↦ 3 ^ (i.1 * n)
  have ha_pos : ∀ i n, 0 < a_seq i n := fun _ n ↦ (zdAbCScaleDenom d).one_le_q n
  have hb_pos : ∀ i, ∀ᶠ n : ℕ in atTop, 0 < b_seq i n :=
    fun _ ↦ Eventually.of_forall fun _ ↦ pow_pos (by norm_num) _
  have ha0_dvd : ∀ᶠ n : ℕ in atTop, a_seq ⟨0, hd1⟩ n ∣ a_seq ⟨0, hd1⟩ (n + 1) :=
    Eventually.of_forall fun n ↦ (zdAbCScaleDenom d).q_dvd n
  have ha_dvd : ∀ i, ∀ᶠ n : ℕ in atTop, a_seq i n ∣ a_seq ⟨0, hd1⟩ n :=
    fun _ ↦ Eventually.of_forall fun _ ↦ dvd_rfl
  have ha0_growth : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - 1)) ≤
        (a_seq ⟨0, hd1⟩ (n + 1) : ℝ) / (a_seq ⟨0, hd1⟩ n : ℝ) := by
    refine NumberTheory.hancl_rpow_growth_of_nat_pow (ha_pos ⟨0, hd1⟩)
      (Eventually.of_forall fun n ↦ ?_)
    dsimp only [a_seq]
    rw [zdDenom_succ, sq]
    have hr : (d + 1) ^ (n - 1) ≤ zdStepExponent d n (zdPrefixQ d n) := by
      have h1 : (d + 1) ^ (n - 1) ≤ (d + 1) ^ n :=
        Nat.pow_le_pow_right (by omega) (Nat.sub_le n 1)
      have h2 := add_le_zdStepExponent d n (zdPrefixQ d n)
      omega
    have hpow : 2 ^ ((d + 1) ^ (n - 1)) ≤ zdStepL d n :=
      Nat.pow_le_pow_right (by norm_num) hr
    have hq1 : 1 ≤ zdDenom d n := (zdAbCScaleDenom d).one_le_q n
    calc zdDenom d n * 2 ^ ((d + 1) ^ (n - 1))
        ≤ zdDenom d n * zdStepL d n := Nat.mul_le_mul_left _ hpow
      _ = zdStepL d n * (zdDenom d n * 1) := by ring
      _ ≤ zdStepL d n * (zdDenom d n * zdDenom d n) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq1)
  have hb_bound : ∀ i, ∀ᶠ n : ℕ in atTop,
      (b_seq i n : ℝ) <
        (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + (1 / 4 : ℝ)) * Real.sqrt n)) := by
    intro i
    have hsqrt2_lt : Real.sqrt 2 < 3 / 2 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    filter_upwards [eventually_ge_atTop 36] with n hn
    let r : ℕ := n / 2 - 3
    have hr_ge : 15 ≤ r := by omega
    have hhr : 3 + r = n / 2 := by omega
    have hn_le : n ≤ 2 * r + 7 := by omega
    have h2dn_lt : 2 * d * n < (d + 1) ^ (n / 2) := by
      have h1 : 2 * d * n < 9 * (d + 1) * (r + 1) := by
        have : 2 * d * n ≤ 2 * d * (2 * r + 7) := Nat.mul_le_mul_left (2 * d) hn_le
        have : 2 * (2 * r + 7) < 9 * (r + 1) := by omega
        have : 2 * d * (2 * r + 7) < 9 * d * (r + 1) := by
          calc 2 * d * (2 * r + 7) = d * (2 * (2 * r + 7)) := by ring
            _ < d * (9 * (r + 1)) := Nat.mul_lt_mul_of_pos_left ‹_› (by omega)
            _ = 9 * d * (r + 1) := by ring
        have : 9 * d * (r + 1) < 9 * (d + 1) * (r + 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      have h9 : 9 * (d + 1) ≤ (d + 1) ^ 3 := by
        have h3 : 3 ≤ d + 1 := by omega
        calc 9 * (d + 1) = 3 * 3 * (d + 1) := by ring
          _ ≤ (d + 1) * (d + 1) * (d + 1) :=
              Nat.mul_le_mul_right (d + 1) (Nat.mul_le_mul h3 h3)
          _ = (d + 1) ^ 3 := by ring
      have hr_pow : r + 1 ≤ (d + 1) ^ r :=
        (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := r))).trans
          (Nat.pow_le_pow_left (by omega : 2 ≤ d + 1) r)
      calc 2 * d * n < 9 * (d + 1) * (r + 1) := h1
        _ ≤ (d + 1) ^ 3 * (d + 1) ^ r := Nat.mul_le_mul h9 hr_pow
        _ = (d + 1) ^ (3 + r) := (pow_add (d + 1) 3 r).symm
        _ = (d + 1) ^ (n / 2) := by rw [hhr]
    have h6_le_sq : (6 : ℝ) ≤ Real.sqrt n := by
      have h36 : (36 : ℝ) ≤ n := by exact_mod_cast hn
      have hsq36 : Real.sqrt 36 = 6 := by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← hsq36]
      exact Real.sqrt_le_sqrt h36
    have hsq_nn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
    have hn_sq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    have h6_mul : 6 * Real.sqrt n ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_right h6_le_sq hsq_nn).trans_eq hn_sq
    have hexp_ge : ((n / 2 : ℕ) : ℝ) ≤
        (n : ℝ) - (Real.sqrt 2 + (1 / 4 : ℝ)) * Real.sqrt n := by
      have hdiv_le : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
        have hnat : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
        have hcast : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
        linarith
      have hcoef : (Real.sqrt 2 + (1 / 4 : ℝ)) * Real.sqrt n ≤ 2 * Real.sqrt n :=
        mul_le_mul_of_nonneg_right (by linarith) hsq_nn
      linarith
    have hd1_ge1 : (1 : ℝ) ≤ (d + 1 : ℝ) := by linarith
    have hrpow_exp : ((2 * d * n : ℕ) : ℝ) <
        (d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + (1 / 4 : ℝ)) * Real.sqrt n) := by
      calc ((2 * d * n : ℕ) : ℝ)
          < (((d + 1) ^ (n / 2) : ℕ) : ℝ) := Nat.cast_lt.mpr h2dn_lt
        _ = (d + 1 : ℝ) ^ ((n / 2 : ℕ) : ℝ) := by push_cast; rw [Real.rpow_natCast]
        _ ≤ (d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + (1 / 4 : ℝ)) * Real.sqrt n) :=
            Real.rpow_le_rpow_of_exponent_le hd1_ge1 hexp_ge
    have hb_le_2 : (b_seq i n : ℝ) ≤ (2 : ℝ) ^ ((2 * d * n : ℕ) : ℝ) := by
      dsimp only [b_seq]
      rw [Real.rpow_natCast]
      have hnat : 3 ^ (i.1 * n) ≤ 2 ^ (2 * d * n) := by
        calc 3 ^ (i.1 * n) ≤ 3 ^ (d * n) :=
              Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right n i.2.le)
          _ ≤ (2 ^ 2) ^ (d * n) := Nat.pow_le_pow_left (by norm_num) _
          _ = 2 ^ (2 * d * n) := by rw [← pow_mul, mul_assoc]
      exact_mod_cast hnat
    exact hb_le_2.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hrpow_exp)
  have hdom : ∀ i j : Fin d, j < i →
      Tendsto (fun n ↦ ((a_seq i n : ℝ) * (b_seq j n : ℝ)) /
        ((b_seq i n : ℝ) * (a_seq j n : ℝ))) atTop (𝓝 0) := by
    intro i j hji
    refine squeeze_zero (fun n ↦ by dsimp [a_seq, b_seq]; positivity) (fun n ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1))
    have hq_pos : (0 : ℝ) < zdDenom d n := by exact_mod_cast ha_pos i n
    have hsimpl : ((a_seq i n : ℝ) * (b_seq j n : ℝ)) /
        ((b_seq i n : ℝ) * (a_seq j n : ℝ)) =
        (3 : ℝ) ^ (j.1 * n) / (3 : ℝ) ^ (i.1 * n) := by
      dsimp only [a_seq, b_seq]; push_cast; field_simp [hq_pos.ne']
    rw [hsimpl]
    have hsub_add : j.1 * n + (i.1 - j.1) * n = i.1 * n := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hji.le]
    have h1_le : n ≤ (i.1 - j.1) * n := by
      have hij1 : 1 ≤ i.1 - j.1 := by omega
      simpa only [one_mul] using Nat.mul_le_mul_right n hij1
    have h3j_ne : (3 : ℝ) ^ (j.1 * n) ≠ 0 := by positivity
    have hdiv_eq : (3 : ℝ) ^ (j.1 * n) / ((3 : ℝ) ^ (j.1 * n) * (3 : ℝ) ^ ((i.1 - j.1) * n)) =
        ((3 : ℝ)⁻¹) ^ ((i.1 - j.1) * n) := by
      rw [div_mul_eq_div_div, div_self h3j_ne, one_div, inv_pow]
    rw [← hsub_add, pow_add, hdiv_eq, one_div]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h1_le
  have ha_lower : ∀ i, ∀ᶠ n : ℕ in atTop,
      (a_seq ⟨0, hd1⟩ n : ℝ) < (a_seq i n : ℝ) *
        (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + (1 / 4 : ℝ)) * Real.sqrt n)) := by
    intro i
    refine Eventually.of_forall fun n ↦ ?_
    have hexp_pos : 0 < (d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + (1 / 4 : ℝ)) * Real.sqrt n) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hgt1 : (1 : ℝ) <
        (2 : ℝ) ^ ((d + 1 : ℝ) ^ ((n : ℝ) - (Real.sqrt 2 + (1 / 4 : ℝ)) * Real.sqrt n)) :=
      Real.one_lt_rpow (by norm_num) hexp_pos
    have hq_pos : (0 : ℝ) < a_seq ⟨0, hd1⟩ n := by exact_mod_cast ha_pos ⟨0, hd1⟩ n
    dsimp only [a_seq] at hq_pos ⊢
    exact lt_mul_of_one_lt_right hq_pos hgt1
  have hli := NumberTheory.hancl_linearIndependent_real_of_dvd hd1 (by norm_num : (0 : ℝ) < 1 / 4)
    ha_pos hb_pos ha0_dvd ha_dvd ha0_growth hb_bound hdom ha_lower
  have hfun_eq : (fun x : Option (Fin d) ↦
        Option.elim x (1 : ℝ) (fun i : Fin d ↦ ∑' n : ℕ, (b_seq i n : ℝ) / (a_seq i n : ℝ))) =
      fun x : Option (Fin d) ↦ Option.elim x (1 : ℝ) (zdLimitAlpha d) := by
    ext x
    cases x with
    | none => rfl
    | some i =>
      dsimp only [Option.elim, b_seq, a_seq, zdLimitAlpha]
      congr 1; ext n; push_cast; rfl
  rwa [hfun_eq] at hli

private lemma irrational_zdLimitAlpha {d : ℕ} (hd : 2 ≤ d) (i : Fin d) :
    Irrational (zdLimitAlpha d i) := by
  have hli := linearIndependent_rat_zdLimitAlpha hd
  rw [Irrational]
  rintro ⟨q, hq⟩
  rw [Fintype.linearIndependent_iff] at hli
  let c : Option (Fin d) → ℚ := fun x ↦
    match x with
    | none => -q
    | some j => if j = i then 1 else 0
  have hrel : ∑ x : Option (Fin d), c x • Option.elim x (1 : ℝ) (zdLimitAlpha d) = 0 := by
    rw [Fintype.sum_option]
    dsimp only [Option.elim]
    have hsum_c : ∑ j : Fin d, c (some j) • zdLimitAlpha d j = zdLimitAlpha d i := by
      rw [Finset.sum_eq_single i]
      · simp [c]
      · intro j _ hji; simp [c, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum_c]
    simp only [c, Rat.smul_def, Rat.cast_neg, hq, mul_one]
    ring
  have hci : c (some i) = 0 := hli c hrel (some i)
  simp [c] at hci

private lemma listZdFold_rot_conj {d : ℕ} (α : Fin d → ℝ)
    {T_a : Fin d → SmoothCircleDiff} {H_a : UnitAddCircle ≃ₜ UnitAddCircle}
    (hconj : ∀ i : Fin d, ⇑H_a ∘ circleRotation (α i) ∘ ⇑H_a.symm = ⇑(T_a i))
    (v : Fin d → ℤ) :
    ∀ (l : List (Fin d)) (y : ℝ),
      listZdFold T_a v l (H_a (y : UnitAddCircle)) =
        H_a ((y + (l.map fun i ↦ (v i : ℝ) * α i).sum : ℝ) : UnitAddCircle)
  | [], y => by simp [listZdFold]
  | i :: l, y => by
    have hpow : ∀ (m : ℤ) (u : ℝ),
        ((T_a i) ^ m) (H_a (u : UnitAddCircle)) =
          H_a ((u + (m : ℝ) * α i : ℝ) : UnitAddCircle) := by
      intro m
      induction m using Int.induction_on with
      | zero => intro u; simp
      | succ k ih =>
        intro u
        have hstep : ((T_a i) ^ ((k : ℤ) + 1)) (H_a (u : UnitAddCircle)) =
            T_a i (((T_a i) ^ (k : ℤ)) (H_a (u : UnitAddCircle))) := by
          rw [add_comm, zpow_add, zpow_one, SmoothCircleDiff.mul_apply]
        rw [hstep, ih u, ← hconj i]
        simp only [comp_apply, H_a.symm_apply_apply, circleRotation_coe]
        congr 2; push_cast; ring
      | pred k ih =>
        intro u
        have heq : -(k : ℤ) - 1 = (-1 : ℤ) + (-(k : ℤ)) := by ring
        rw [heq, zpow_add, zpow_neg_one, SmoothCircleDiff.mul_apply, ih u]
        apply (T_a i).injective
        have hinv_cancel : ∀ z : UnitAddCircle, T_a i ((T_a i)⁻¹ z) = z := fun z ↦ by
          change (T_a i * (T_a i)⁻¹) z = z
          rw [mul_inv_cancel, SmoothCircleDiff.one_apply]
        rw [hinv_cancel, ← hconj i]
        simp only [comp_apply, H_a.symm_apply_apply, circleRotation_coe]
        congr 2; push_cast; ring
    simp only [listZdFold, SmoothCircleDiff.mul_apply, List.map_cons, List.sum_cons]
    rw [listZdFold_rot_conj α hconj v l y, hpow (v i)]
    congr 2; ring

/-- **Proposition 6.1 (`prop:Main2`, §6, lines 828–838)**: for every $d \ge 2$, there exists a
continuous injective map $\Phi : \{0, 1\}^\mathbb{N} \to \mathcal{A}_d$ into the Polish space
`FreeSmoothZdCircleAction d` satisfying:
- `(R1)`: if $\mathbf{a}\, E_0\, \mathbf{b}$, then $\Phi(\mathbf{a})$ and $\Phi(\mathbf{b})$ are
  $C^\infty$-conjugate (`AreActionsConjugateIn smoothOrientPresDiffeos`);
- `(R2)`: if $\neg (\mathbf{a}\, E_0\, \mathbf{b})$, then $\Phi(\mathbf{a})$ and $\Phi(\mathbf{b})$
  are not $d_H$-Hölder-conjugate for any $d_H \in (0, 1)$. -/
theorem prop_main_2 {d : ℕ} (hd : 2 ≤ d) :
    ∃ Φ : (ℕ → Bool) → FreeSmoothZdCircleAction d,
      Continuous Φ ∧
      Injective Φ ∧
      (∀ a b : ℕ → Bool,
        TauCeti.eZero a b →
          AreActionsConjugateIn smoothOrientPresDiffeos (Φ a) (Φ b)) ∧
      (∀ a b : ℕ → Bool,
        ¬ TauCeti.eZero a b →
          ¬ ∃ δ ∈ Ioo (0 : ℝ) 1,
            AreActionsConjugateIn (holderOrientPresHomeos δ) (Φ a) (Φ b)) := by
  let P := zdAbCScaleDenom d
  have hd_pos : 0 < d := by omega
  let i₀ : Fin d := ⟨0, hd_pos⟩
  have hex_i : ∀ i : Fin d, ∃ T_i : (ℕ → Bool) → SmoothCircleDiff,
      (∀ a : ℕ → Bool, Tendsto (abcHatDiff P (zdLimitAlpha d i) a) atTop (𝓝 (T_i a))) ∧
      Continuous T_i := fun i ↦ by
    obtain ⟨hstep, hhat_b⟩ := zdLimitAlpha_step_and_hat_bounds d i
    obtain ⟨T_i, -, -, hhat_i, -, -, hcont_i⟩ :=
      abc_convergence_of_step_bounds P (zdNum d i) (zdLimitAlpha d i) hstep hhat_b
    exact ⟨T_i, hhat_i, hcont_i⟩
  choose T hhat hcont using hex_i
  have hirr : ∀ i : Fin d, Irrational (zdLimitAlpha d i) := irrational_zdLimitAlpha hd
  have hsame_H : ∀ (a : ℕ → Bool) (i : Fin d),
      limitConjHomeo P (hirr i) a (hhat i a) = limitConjHomeo P (hirr i₀) a (hhat i₀ a) := by
    intro a i
    ext z
    have ht1 := tendsto_apply_of_tendsto_continuousMap
      (limitConjHomeo_spec P (hirr i) a (hhat i a)).2.2.2.2.1 z
    have ht2 := tendsto_apply_of_tendsto_continuousMap
      (limitConjHomeo_spec P (hirr i₀) a (hhat i₀ a)).2.2.2.2.1 z
    exact tendsto_nhds_unique ht1 ht2
  have hfree_act : ∀ a : ℕ → Bool, IsFreeSmoothZdAction (fun i : Fin d ↦ T i a) := by
    intro a
    let H_a := limitConjHomeo P (hirr i₀) a (hhat i₀ a)
    have hconj_all : ∀ i : Fin d,
        ⇑H_a ∘ circleRotation (zdLimitAlpha d i) ∘ ⇑H_a.symm = ⇑(T i a) := fun i ↦ by
      have hsp := (limitConjHomeo_spec P (hirr i) a (hhat i a)).2.2.1
      rwa [hsame_H a i] at hsp
    refine ⟨fun i j ↦ ?_, fun v hv_ne z hfix ↦ ?_⟩
    · ext z
      obtain ⟨y, rfl⟩ := H_a.surjective z
      induction y using QuotientAddGroup.induction_on with | H u =>
      have hi_u : ∀ w : ℝ, T i a (H_a (w : UnitAddCircle)) =
          H_a ((w + zdLimitAlpha d i : ℝ) : UnitAddCircle) := fun w ↦ by
        rw [← hconj_all i]
        simp only [comp_apply, H_a.symm_apply_apply, circleRotation_coe]
        congr 2; ring
      have hj_u : ∀ w : ℝ, T j a (H_a (w : UnitAddCircle)) =
          H_a ((w + zdLimitAlpha d j : ℝ) : UnitAddCircle) := fun w ↦ by
        rw [← hconj_all j]
        simp only [comp_apply, H_a.symm_apply_apply, circleRotation_coe]
        congr 2; ring
      simp only [SmoothCircleDiff.mul_apply, hj_u u, hi_u, hj_u]
      congr 2; ring
    · obtain ⟨y, rfl⟩ := H_a.surjective z
      induction y using QuotientAddGroup.induction_on with | H u =>
      have heval := listZdFold_rot_conj (zdLimitAlpha d) hconj_all v (List.finRange d) u
      change zdActionDiff (fun i ↦ T i a) v (H_a (u : UnitAddCircle)) = _ at heval
      rw [hfix] at heval
      have hcoe_eq : ((u + ((List.finRange d).map fun i ↦
          (v i : ℝ) * zdLimitAlpha d i).sum : ℝ) : UnitAddCircle) = (u : UnitAddCircle) :=
        H_a.injective heval.symm
      obtain ⟨m, hm⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ u).mp hcoe_eq
      have hsum_eq : ((List.finRange d).map fun i ↦ (v i : ℝ) * zdLimitAlpha d i).sum =
          ∑ i : Fin d, (v i : ℝ) * zdLimitAlpha d i := by
        rw [← Fin.sum_univ_def]
      rw [hsum_eq] at hm
      have hli := linearIndependent_rat_zdLimitAlpha hd
      rw [Fintype.linearIndependent_iff] at hli
      let c : Option (Fin d) → ℚ := fun x ↦
        match x with
        | none => -m
        | some i => v i
      have hrel : ∑ x : Option (Fin d), c x • Option.elim x (1 : ℝ) (zdLimitAlpha d) = 0 := by
        simp only [Fintype.sum_option, c, Option.elim, Rat.smul_def, Rat.cast_neg,
          Rat.cast_intCast, mul_one]
        linarith
      apply hv_ne
      ext i
      have hci : c (some i) = 0 := hli c hrel (some i)
      exact Int.cast_eq_zero.mp hci
  let Φ : (ℕ → Bool) → FreeSmoothZdCircleAction d :=
    fun a ↦ ⟨fun i ↦ T i a, hfree_act a⟩
  have hΦ_cont : Continuous Φ :=
    (continuous_pi fun i ↦ hcont i).subtype_mk hfree_act
  have hT0_inj : Injective (T i₀) := abc_limit_injective P (hirr i₀) (hhat i₀)
  have hΦ_inj : Injective Φ := fun a b hab ↦
    hT0_inj (congrFun (congrArg Subtype.val hab) i₀)
  refine ⟨Φ, hΦ_cont, hΦ_inj, fun a b he0 ↦ ?_, fun a b hne0 ↦ ?_⟩
  · rw [areActionsConjugateIn_iff_generators]
    obtain ⟨N, hab⟩ := eventually_atTop.mp (TauCeti.eZero_iff.mp he0)
    let G : SmoothCircleDiff := cumulConjDiff P a N * (cumulConjDiff P b N)⁻¹
    refine ⟨G.toHomeomorph, (mem_smoothOrientPresDiffeos_iff _).mpr ⟨G, rfl⟩, fun i ↦ ?_⟩
    have hH_eq := limitConjHomeo_comp_symm_eq_of_tail_eq P (hirr i) (hhat i) hab
    have hSpecA := (limitConjHomeo_spec P (hirr i) a (hhat i a)).2.2.1
    have hSpecB := (limitConjHomeo_spec P (hirr i) b (hhat i b)).2.2.1
    change ⇑G.toHomeomorph ∘ ⇑(T i b) ∘ ⇑G.toHomeomorph.symm = ⇑(T i a)
    rw [← hH_eq]
    ext z
    simp only [comp_apply, Homeomorph.trans_apply, Homeomorph.symm_trans_apply,
      Homeomorph.symm_symm]
    rw [← hSpecB, ← hSpecA]
    simp only [comp_apply, Homeomorph.symm_apply_apply]
  · rintro ⟨δ, hδ, hconj_act⟩
    rw [areActionsConjugateIn_iff_generators] at hconj_act
    obtain ⟨g, hg, hgen⟩ := hconj_act
    have hconj_0 : AreConjugateIn (holderOrientPresHomeos δ) (T i₀ a) (T i₀ b) :=
      (areConjugateIn_iff _ _ _).mpr ⟨g, hg, hgen i₀⟩
    exact abc_not_holder_conjugate_of_not_eZero P (hirr i₀) (hhat i₀) hne0 ⟨δ, hδ, hconj_0⟩

/-- Continuous reduction from $E_0$ to $\mathcal{D}$-conjugacy on `FreeSmoothZdCircleAction d` for
every $d \ge 2$ and every regularity class $\mathcal{D}$ from Hölder to $C^\infty$ (§6, lines
826–838). -/
theorem cor_continuous_reduction_zd_action {d : ℕ} (hd : 2 ≤ d)
    {D : Set (UnitAddCircle ≃ₜ UnitAddCircle)} (hD : IsRegularityFromHolderToSmooth D) :
    IsContinuousReduction (fun a b : ℕ → Bool ↦ TauCeti.eZero a b)
      (AreActionsConjugateIn (d := d) D) := by
  obtain ⟨_, hsm_sub, hhold⟩ := (isRegularityFromHolderToSmooth_iff D).mp hD
  obtain ⟨Φ, hΦ_cont, -, hR1, hR2⟩ := prop_main_2 hd
  rw [isContinuousReduction_iff]
  refine ⟨Φ, hΦ_cont, fun a b ↦
    ⟨fun h ↦ areActionsConjugateIn_mono hsm_sub (hR1 a b h), fun h ↦ ?_⟩⟩
  by_contra hnot
  apply hR2 a b hnot
  obtain ⟨g, hgD, hgeq⟩ := h
  obtain ⟨δ, hδ0, hδ1, hgh⟩ := hhold g hgD
  exact ⟨δ, ⟨hδ0, hδ1⟩, g, hgh, hgeq⟩

/-- **Main Theorem B (`sec:Higher`, §6, lines 822–824)**: for every $d \ge 2$ and every regularity
class $\mathcal{D}$ from Hölder to $C^\infty$, there is no complete numerical Borel invariant for
$\mathcal{D}$-conjugacy on the Polish space `FreeSmoothZdCircleAction d` of free $\mathbb{Z}^d$
actions by orientation-preserving $C^\infty$ circle diffeomorphisms. -/
theorem main_theorem_B {d : ℕ} (hd : 2 ≤ d)
    {D : Set (UnitAddCircle ≃ₜ UnitAddCircle)} (hD : IsRegularityFromHolderToSmooth D) :
    HasNoCompleteNumericalBorelInvariant (AreActionsConjugateIn (d := d) D) :=
  feldman_no_complete_numerical_invariant
    (cor_continuous_reduction_zd_action hd hD).toIsBorelReduction

/-- Non-smoothness formulation of Main Theorem B when $\mathcal{D}$ is a conjugacy group
(`¬ (actionConjSetoid d D hG).IsSmooth`). -/
theorem main_theorem_B_not_isSmooth {d : ℕ} (hd : 2 ≤ d)
    {D : Set (UnitAddCircle ≃ₜ UnitAddCircle)} (hD : IsRegularityFromHolderToSmooth D)
    (hG : IsConjugacyGroup D) :
    ¬ (actionConjSetoid d D hG).IsSmooth :=
  not_isSmooth_of_isBorelReduction_eZero
    (cor_continuous_reduction_zd_action hd hD).toIsBorelReduction

/-- Explicit specialization of Main Theorem B to smooth ($C^\infty$) conjugacy of free smooth
$\mathbb{Z}^d$ circle actions ($d \ge 2$). -/
theorem no_complete_numerical_invariant_smooth_zd_action {d : ℕ} (hd : 2 ≤ d) :
    HasNoCompleteNumericalBorelInvariant
      (AreActionsConjugateIn (d := d) smoothOrientPresDiffeos) :=
  main_theorem_B hd isRegularityFromHolderToSmooth_smoothOrientPresDiffeos

end DyadicHigherRankConstructionAndMainTheoremB

end Papers.arxiv_2209_02137

