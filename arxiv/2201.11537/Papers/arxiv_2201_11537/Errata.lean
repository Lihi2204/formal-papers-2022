module

public import PaperLib.Analysis.BoundedVariation.VariableWiener.Basic
public import PaperLib.Analysis.BoundedVariation.VariableWiener.Norm
public import PaperLib.Analysis.BoundedVariation.VariableWiener.Regularity
public import PaperLib.Analysis.BoundedVariation.VariableWiener.Subspaces
public import PaperLib.Analysis.BanachLocalTheory.Kahane
public import TauCeti.Analysis.Convex.Uniform.Basic
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Reflexive

/-!
# Formalization Notes and Repaired Statements for `arXiv:2201.11537v1`

Formalizes both mathematical errata discovered in Ani Ozbetelashvili and Shalva Zviadadze,
*"On the generalized Wiener bounded variation spaces with $p$-variable"*, `arXiv:2201.11537v1`
(CC0 1.0):

1. **Erratum 1 — Theorem 2.2 (`main.tex:116–118`) is false as stated**:
   The paper claims that if $1 < \inf_Q \bar{p}(Q) \le \sup_Q \bar{p}(Q) < +\infty$, then
   $WBV_{p(\cdot)}[a, b]$ is uniformly convex and reflexive (by citing Herda 1968, Theorems 6–9).
   In fact, for any constant exponent $p \equiv p_0 > 1$ (e.g. $p \equiv 2$), and more generally
   whenever $1 < p_0 \le p \le M$ and $p$ is log-Hölder continuous on a nondegenerate subinterval
   $[c, d] \subseteq [a, b]$, $WBV_{p(\cdot)}[a, b]$ contains a closed linear subspace linearly
   homeomorphic to $c_0(\mathbb{N})$ (`VariableWiener.exists_closedSubmodule_cle_c0`). Since
   $c_0(\mathbb{N})$ is non-reflexive
   (`ZeroAtInftyContinuousMap.not_surjective_inclusionInDoubleDual`)
   and reflexivity is inherited by closed subspaces (`Submodule.surjective_inclusionInDoubleDual`),
   $WBV_{p(\cdot)}[a, b]$ is neither reflexive nor uniformly convex.

2. **Erratum 2 — Corollary 2.1 (`main.tex:189–195`) is false at the endpoint $p \equiv 1$**:
   The paper claims that for *every* bounded $p : [a, b] \to [1, \infty)$, $WBV_{p(\cdot)}[a, b]$
   has a closed subspace isomorphic to $c_0$ (citing Castillo–Merentes–Rafeiro, Corollary 3.3,
   which actually requires $\inf p(x) > 1$). When $p \equiv 1$, $WBV_1[a, b]$ coincides with
   classical Jordan bounded variation on $[a, b]$ vanishing at $a$, which has Rademacher cotype $2$
   (proved below via Szarek's optimal Khintchine inequality
   `TauCeti.one_div_sqrt_two_mul_norm_toLp_two_le_rademacherMoment_one`), whereas
   $c_0(\mathbb{N})$ has no finite cotype. Thus $WBV_1[a, b]$ contains no closed subspace linearly
   homeomorphic to $c_0(\mathbb{N})$. Under the repaired hypothesis $1 < p_0 \le p \le M$ and
   log-Hölder continuity on a nondegenerate subinterval $[c, d] \subseteq [a, b]$, the embedding
   holds (`cor_2_1_repaired`).

## Main declarations

- `Papers.arxiv_2201_11537.thm_2_2_counterexample_const_two`: disproves Theorem 2.2 at
  $p \equiv 2$.
- `Papers.arxiv_2201_11537.thm_2_2_counterexample_logHolder`: disproves Theorem 2.2 for every
  exponent $p$ bounded away from $1$ and $\infty$ and log-Hölder continuous on a subinterval.
- `Papers.arxiv_2201_11537.wbv_const_one_hasCotype_two`: proves Rademacher cotype $2$ with
  constant $\sqrt{2}$ for $WBV_1[a, b]$.
- `Papers.arxiv_2201_11537.cor_2_1_counterexample_const_one`: disproves Corollary 2.1 at
  $p \equiv 1$.
- `Papers.arxiv_2201_11537.cor_2_1_repaired`: repaired Corollary 2.1 under local bounds
  $1 < p_0 \le p \le M$ and log-Hölder continuity on $[c, d] \subseteq [a, b]$.
-/

@[expose] public section

noncomputable section

open scoped Topology NNReal ENNReal BigOperators
open Filter MeasureTheory Set VariableWiener

namespace Papers.arxiv_2201_11537

local instance instFactMeasurableConst (c : ℝ) : Fact (Measurable (fun _ : ℝ ↦ c)) :=
  ⟨measurable_const⟩

local instance instFactAeOneLeOne (a b : ℝ) :
    Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ (fun _ : ℝ ↦ (1 : ℝ)) t) :=
  ⟨Eventually.of_forall fun _ ↦ le_rfl⟩

local instance instFactAeOneLeTwo (a b : ℝ) :
    Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ (fun _ : ℝ ↦ (2 : ℝ)) t) :=
  ⟨Eventually.of_forall fun _ ↦ by norm_num⟩

/-! ### Erratum 1: Counterexamples to Theorem 2.2 (`main.tex:116–118`) -/

private lemma not_reflexive_and_not_uniformConvex_of_closedSubmodule_cle_c0
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : ∃ Y : Submodule ℝ E, IsClosed (Y : Set E) ∧
      Nonempty (ZeroAtInftyContinuousMap ℕ ℝ ≃L[ℝ] Y)) :
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) ∧
    ¬ UniformConvexSpace E := by
  obtain ⟨Y, hY_closed, ⟨e⟩⟩ := h
  have hnot_refl : ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
    intro hsurj
    have hY_surj : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y) :=
      Y.surjective_inclusionInDoubleDual hY_closed hsurj
    have hc0_surj :
        Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (ZeroAtInftyContinuousMap ℕ ℝ)) :=
      (e.symm.surjective_inclusionInDoubleDual_iff).mp hY_surj
    exact ZeroAtInftyContinuousMap.not_surjective_inclusionInDoubleDual hc0_surj
  have hnot_uc : ¬ UniformConvexSpace E := by
    intro huc
    have : UniformConvexSpace E := huc
    exact hnot_refl TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  exact ⟨hnot_refl, hnot_uc⟩

/-- Erratum 1 (`main.tex:116–118`, Theorem 2.2 — general log-Hölder family): if $a < b$ and
$p : \mathbb{R} \to [1, \infty)$ is measurable with $1 < p_0 \le p \le M$ and log-Hölder
continuous on some nondegenerate subinterval $[c, d] \subseteq [a, b]$, then $WBV_{p(\cdot)}[a, b]$
is neither reflexive nor uniformly convex. -/
theorem thm_2_2_counterexample_logHolder {a b : ℝ} (hab : a < b) {p : ℝ → ℝ}
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    {c d p₀ M L : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hp₀ : 1 < p₀) (hp₀M : p₀ ≤ M) (hL : 0 ≤ L)
    (hp_bounds : ∀ x ∈ Icc c d, p₀ ≤ p x ∧ p x ≤ M)
    (hp_log : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d,
      |p x - p y| * Real.log (Real.exp 1 * (d - c) / |x - y|) ≤ L) :
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (WBVSpace a b p)) ∧
    ¬ UniformConvexSpace (WBVSpace a b p) :=
  not_reflexive_and_not_uniformConvex_of_closedSubmodule_cle_c0
    (exists_closedSubmodule_cle_c0 hab hac hcd hdb hp₀ hp₀M hL hp_bounds hp_log)

/-- Erratum 1 (`main.tex:116–118`, Theorem 2.2 — constant $p \equiv 2$ counterexample): for any
$a < b$, the constant exponent $p \equiv 2$ satisfies
$1 < \inf_Q \bar{p}(Q) \le \sup_Q \bar{p}(Q) < \infty$, yet $WBV_2[a, b]$ is neither reflexive
nor uniformly convex. -/
theorem thm_2_2_counterexample_const_two {a b : ℝ} (hab : a < b) :
    (1 < ⨅ q : SubInterval a b, harmonicMeanExp (fun _ ↦ 2) q.1.1 q.1.2 ∧
      BddAbove (Set.range fun q : SubInterval a b ↦
        harmonicMeanExp (fun _ ↦ 2) q.1.1 q.1.2)) ∧
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (WBVSpace a b (fun _ ↦ 2))) ∧
    ¬ UniformConvexSpace (WBVSpace a b (fun _ ↦ 2)) := by
  have h_bds : 1 < ⨅ q : SubInterval a b, harmonicMeanExp (fun _ ↦ 2) q.1.1 q.1.2 ∧
      BddAbove (Set.range fun q : SubInterval a b ↦
        harmonicMeanExp (fun _ ↦ 2) q.1.1 q.1.2) :=
    (iInf_harmonicMeanExp_gt_one_and_bddAbove_iff hab measurable_const
      (Eventually.of_forall fun _ ↦ by norm_num)).mpr
      ⟨2, 2, by norm_num, Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have h_not := not_reflexive_and_not_uniformConvex_of_closedSubmodule_cle_c0
    (exists_closedSubmodule_cle_c0_of_const hab (p := fun _ ↦ 2) le_rfl hab le_rfl
      (p₀ := 2) (by norm_num) fun _ _ ↦ rfl)
  exact ⟨h_bds, h_not.1, h_not.2⟩

/-! ### Erratum 2: Cotype 2 of $WBV_1[a, b]$ and Counterexample to Corollary 2.1
(`main.tex:189–195`) -/

private noncomputable def extWBV {a b : ℝ} {p : ℝ → ℝ} (f : WBVSpace a b p) (x : ℝ) : ℝ :=
  if hx : x ∈ Icc a b then f ⟨x, hx⟩ else 0

private lemma extWBV_apply_mem {a b : ℝ} {p : ℝ → ℝ} (f : WBVSpace a b p)
    {x : ℝ} (hx : x ∈ Icc a b) : extWBV f x = f ⟨x, hx⟩ :=
  dite_eq_left hx

private lemma abs_sum_units_smul_extWBV_sub {a b : ℝ} {p : ℝ → ℝ}
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    {n : ℕ} (y : Fin n → WBVSpace a b p) (ε : Fin n → ℤˣ) (u v : Icc a b) :
    |extWBV (∑ i : Fin n, ε i • y i) v.1 - extWBV (∑ i : Fin n, ε i • y i) u.1| =
    |∑ i : Fin n, (ε i : ℝ) * (y i v - y i u)| := by
  rw [extWBV_apply_mem _ v.2, extWBV_apply_mem _ u.2]
  have heval : ∀ w : Icc a b, (∑ i : Fin n, ε i • y i) w =
      ∑ i : Fin n, (ε i : ℝ) * y i w := by
    intro w
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | @insert a' s ha' ih =>
      rw [Finset.sum_insert ha', Finset.sum_insert ha', WBVSpace.add_apply, ih]
      congr 1
      rcases Int.units_eq_one_or (ε a') with h | h <;> simp [h, WBVSpace.neg_apply]
  rw [heval v, heval u, ← Finset.sum_sub_distrib]
  simp_rw [mul_sub]

private lemma partition_sum_const_one_le_norm {a b : ℝ}
    (f : WBVSpace a b (fun _ ↦ 1)) (P : Partition a b) :
    (∑ k : Fin P.n, |extWBV f (P.right k) - extWBV f (P.left k)|) ≤ ‖f‖ := by
  rw [WBVSpace.norm_def]
  refine le_csInf f.mem' fun r hr ↦ ?_
  have hsum_enn : (∑ k : Fin P.n,
      ENNReal.ofReal (|extWBV f (P.right k) - extWBV f (P.left k)| / r)) ≤ 1 := by
    calc (∑ k : Fin P.n,
            ENNReal.ofReal (|extWBV f (P.right k) - extWBV f (P.left k)| / r))
        = ∑ k : Fin P.n,
            ENNReal.ofReal (|extWBV f (P.right k) / r - extWBV f (P.left k) / r| ^
              harmonicMeanExp (fun _ ↦ 1) (P.left k) (P.right k)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [harmonicMeanExp_const zero_lt_one (P.left_lt_right k), Real.rpow_one, ← sub_div,
              abs_div, abs_of_pos hr.1]
      _ ≤ eVarWBV (fun _ ↦ 1) (fun x ↦ extWBV f x / r) a b :=
            sum_le_eVarWBV (fun _ ↦ 1) (fun x ↦ extWBV f x / r) P
      _ ≤ 1 := hr.2
  rw [← ENNReal.ofReal_one] at hsum_enn
  have hsum_real : (∑ k : Fin P.n,
      (|extWBV f (P.right k) - extWBV f (P.left k)| / r)) ≤ 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun k _ ↦ div_nonneg (abs_nonneg _) hr.1.le)] at hsum_enn
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hsum_enn
  rw [← Finset.sum_div, div_le_one hr.1] at hsum_real
  exact hsum_real

private lemma two_le_card_of_mem_mem {a b : ℝ} (hab : a < b) {S : Finset ℝ}
    (haS : a ∈ S) (hbS : b ∈ S) : 2 ≤ S.card := by
  have hpair : ({a, b} : Finset ℝ) ⊆ S := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
    · exact haS
    · rw [Finset.mem_singleton] at hx; subst hx; exact hbS
  calc 2 = ({a, b} : Finset ℝ).card := (Finset.card_pair hab.ne).symm
    _ ≤ S.card := Finset.card_le_card hpair

private def finsetPartition {a b : ℝ} (hab : a < b) (S : Finset ℝ)
    (haS : a ∈ S) (hbS : b ∈ S) (hS_icc : ∀ x ∈ S, x ∈ Icc a b) : Partition a b where
  n := S.card - 1
  hn := by have := two_le_card_of_mem_mem hab haS hbS; omega
  pts := fun i ↦ S.orderEmbOfFin rfl ⟨i.1, by
    have := two_le_card_of_mem_mem hab haS hbS; omega⟩
  strictMono := fun i j hij ↦ (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)
  left_eq := by
    have hmem0 : S.orderEmbOfFin rfl ⟨0, Finset.card_pos.mpr ⟨a, haS⟩⟩ ∈ S :=
      Finset.orderEmbOfFin_mem S rfl _
    refine le_antisymm ?_ (hS_icc _ hmem0).1
    have ha_range : a ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact haS
    obtain ⟨idx, hidx⟩ := ha_range
    calc (S.orderEmbOfFin rfl) ⟨0, Finset.card_pos.mpr ⟨a, haS⟩⟩
        ≤ (S.orderEmbOfFin rfl) idx :=
            (S.orderEmbOfFin rfl).monotone (Fin.le_def.mpr (Nat.zero_le idx.1))
      _ = a := hidx
  right_eq := by
    have h2 := two_le_card_of_mem_mem hab haS hbS
    have hmem_last : S.orderEmbOfFin rfl ⟨S.card - 1, by omega⟩ ∈ S :=
      Finset.orderEmbOfFin_mem S rfl _
    refine le_antisymm (hS_icc _ hmem_last).2 ?_
    have hb_range : b ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hbS
    obtain ⟨idx, hidx⟩ := hb_range
    have hidx_le : idx.1 ≤ S.card - 1 := by have := idx.2; omega
    calc b = (S.orderEmbOfFin rfl) idx := hidx.symm
      _ ≤ (S.orderEmbOfFin rfl) ⟨S.card - 1, by omega⟩ :=
            (S.orderEmbOfFin rfl).monotone (Fin.le_def.mpr hidx_le)

private lemma finsetPartition_pts_mem {a b : ℝ} (hab : a < b) (S : Finset ℝ)
    (haS : a ∈ S) (hbS : b ∈ S) (hS_icc : ∀ x ∈ S, x ∈ Icc a b)
    {x : ℝ} (hx : x ∈ S) :
    ∃ i : Fin ((finsetPartition hab S haS hbS hS_icc).n + 1),
      (finsetPartition hab S haS hbS hS_icc).pts i = x := by
  have hx_range : x ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨idx, hidx⟩ := hx_range
  have h2 := two_le_card_of_mem_mem hab haS hbS
  refine ⟨⟨idx.1, by dsimp [finsetPartition]; omega⟩, hidx⟩

private lemma abs_sub_le_subpartition_sum {a b : ℝ} (g : ℝ → ℝ) (Q : Partition a b)
    {i j : Fin (Q.n + 1)} (hij : i ≤ j) :
    |g (Q.pts j) - g (Q.pts i)| ≤
      ∑ k ∈ Finset.Ico i.1 j.1,
        if hk : k < Q.n then |g (Q.right ⟨k, hk⟩) - g (Q.left ⟨k, hk⟩)| else 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  induction m generalizing j with
  | zero =>
    have hij_eq : i = j := Fin.ext (by omega)
    subst hij_eq
    simp
  | succ m ih =>
    let j' : Fin (Q.n + 1) := ⟨j.1 - 1, by omega⟩
    have hij' : i ≤ j' := Fin.mk_le_mk.mpr (by omega)
    have hjm' : j'.1 = i.1 + m := by change j.1 - 1 = i.1 + m; omega
    have hj'_lt : j'.1 < Q.n := by have := j.2; change j.1 - 1 < Q.n; omega
    have hj_eq : j.1 = j'.1 + 1 := by change j.1 = (j.1 - 1) + 1; omega
    rw [hj_eq, Finset.sum_Ico_succ_top (Fin.le_def.mp hij'), dite_eq_left hj'_lt]
    have hright_eq : Q.right ⟨j'.1, hj'_lt⟩ = Q.pts j := by
      rw [Partition.right_def]; dsimp [Fin.succ]; congr 1; ext; exact hj_eq.symm
    have hleft_eq : Q.left ⟨j'.1, hj'_lt⟩ = Q.pts j' := rfl
    rw [hright_eq, hleft_eq]
    have h1 : |g (Q.pts j) - g (Q.pts i)| ≤
        |g (Q.pts j) - g (Q.pts j')| + |g (Q.pts j') - g (Q.pts i)| := by
      have : g (Q.pts j) - g (Q.pts i) =
          (g (Q.pts j) - g (Q.pts j')) + (g (Q.pts j') - g (Q.pts i)) := by ring
      rw [this]
      exact abs_add_le _ _
    linarith [ih hij' hjm']

private lemma partition_sum_le_refinement {a b : ℝ} (g : ℝ → ℝ) (P Q : Partition a b)
    (href : ∀ i : Fin (P.n + 1), ∃ j : Fin (Q.n + 1), Q.pts j = P.pts i) :
    (∑ k : Fin P.n, |g (P.right k) - g (P.left k)|) ≤
      ∑ m : Fin Q.n, |g (Q.right m) - g (Q.left m)| := by
  choose φ hφ using href
  have hφ_mono : Monotone φ := fun i₁ i₂ hle ↦ by
    by_contra hlt; push Not at hlt
    have h1 := Q.strictMono hlt
    rw [hφ i₁, hφ i₂] at h1
    exact (P.strictMono.monotone hle).not_gt h1
  have hstep : ∀ k : Fin P.n,
      |g (P.right k) - g (P.left k)| ≤
        ∑ m ∈ Finset.Ico (φ k.castSucc).1 (φ k.succ).1,
          if hm : m < Q.n then |g (Q.right ⟨m, hm⟩) - g (Q.left ⟨m, hm⟩)| else 0 := fun k ↦ by
    rw [Partition.right_def, Partition.left_def]
    rw [← hφ k.succ, ← hφ k.castSucc]
    exact abs_sub_le_subpartition_sum g Q (hφ_mono (Fin.castSucc_le_succ k))
  have hdisj : ((Finset.univ : Finset (Fin P.n)) : Set (Fin P.n)).PairwiseDisjoint
      (fun k : Fin P.n ↦ Finset.Ico (φ k.castSucc).1 (φ k.succ).1) := by
    intro k₁ _ k₂ _ hne
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ by
        rw [Finset.mem_Ico] at hm₁ hm₂
        have hle : (φ k₁.succ).1 ≤ (φ k₂.castSucc).1 :=
          Fin.le_def.mp (hφ_mono (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))))
        omega
    · exact absurd rfl hne
    · exact Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ by
        rw [Finset.mem_Ico] at hm₁ hm₂
        have hle : (φ k₂.succ).1 ≤ (φ k₁.castSucc).1 :=
          Fin.le_def.mp (hφ_mono (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hgt))))
        omega
  calc (∑ k : Fin P.n, |g (P.right k) - g (P.left k)|)
      ≤ ∑ k : Fin P.n, ∑ m ∈ Finset.Ico (φ k.castSucc).1 (φ k.succ).1,
          if hm : m < Q.n then |g (Q.right ⟨m, hm⟩) - g (Q.left ⟨m, hm⟩)| else 0 :=
          Finset.sum_le_sum fun k _ ↦ hstep k
    _ = ∑ m ∈ Finset.univ.biUnion (fun k : Fin P.n ↦ Finset.Ico (φ k.castSucc).1 (φ k.succ).1),
          if hm : m < Q.n then |g (Q.right ⟨m, hm⟩) - g (Q.left ⟨m, hm⟩)| else 0 :=
          (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ m ∈ Finset.range Q.n,
          if hm : m < Q.n then |g (Q.right ⟨m, hm⟩) - g (Q.left ⟨m, hm⟩)| else 0 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (fun m hm ↦ ?_) (fun _ _ _ ↦ by split_ifs <;> positivity)
          obtain ⟨k, _, hmk⟩ := Finset.mem_biUnion.mp hm
          rw [Finset.mem_Ico] at hmk
          exact Finset.mem_range.mpr (lt_of_lt_of_le hmk.2 (Nat.lt_succ_iff.mp (φ k.succ).2))
    _ = ∑ m : Fin Q.n, |g (Q.right m) - g (Q.left m)| := by
          rw [Finset.sum_fin_eq_sum_range]

private lemma exists_partition_norm_sub_le_const_one {a b : ℝ} (hab : a < b)
    (f : WBVSpace a b (fun _ ↦ 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Partition a b,
      ‖f‖ - ε ≤ ∑ k : Fin P.n, |extWBV f (P.right k) - extWBV f (P.left k)| := by
  by_contra! hnot
  let R : ℝ := max (‖f‖ - ε) 0
  have hR_lt : R < ‖f‖ := by
    dsimp [R]; exact max_lt (by linarith) (by
      have h0 : ¬ ‖f‖ ≤ 0 := fun hle ↦ by
        have hP0 := hnot (Partition.single hab)
        have hnn : 0 ≤ ∑ k : Fin (Partition.single hab).n,
            |extWBV f ((Partition.single hab).right k) -
              extWBV f ((Partition.single hab).left k)| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      exact not_le.mp h0)
  let r : ℝ := (R + ‖f‖) / 2
  have hr_pos : 0 < r := by
    have : 0 ≤ R := le_max_right _ _
    dsimp [r]; linarith
  have hr_lt : r < ‖f‖ := by dsimp [r]; linarith
  have hmod : eVarWBV (fun _ ↦ 1) (fun x ↦ extWBV f x / r) a b ≤ 1 := by
    rw [eVarWBV_le_iff]; intro P
    have hsum_le : (∑ k : Fin P.n, |extWBV f (P.right k) - extWBV f (P.left k)|) ≤ r := by
      have := hnot P
      have hleR : ‖f‖ - ε ≤ R := le_max_left _ _
      dsimp [r]; linarith
    have hdiv_le : (∑ k : Fin P.n, |extWBV f (P.right k) - extWBV f (P.left k)| / r) ≤ 1 := by
      rw [← Finset.sum_div, div_le_one hr_pos]; exact hsum_le
    calc (∑ k : Fin P.n,
            ENNReal.ofReal (|extWBV f (P.right k) / r - extWBV f (P.left k) / r| ^
              harmonicMeanExp (fun _ ↦ 1) (P.left k) (P.right k)))
        = ∑ k : Fin P.n,
            ENNReal.ofReal (|extWBV f (P.right k) - extWBV f (P.left k)| / r) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [harmonicMeanExp_const zero_lt_one (P.left_lt_right k), Real.rpow_one, ← sub_div,
              abs_div, abs_of_pos hr_pos]
      _ = ENNReal.ofReal (∑ k : Fin P.n, |extWBV f (P.right k) - extWBV f (P.left k)| / r) :=
            (ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)).symm
      _ ≤ 1 := ENNReal.ofReal_le_one.mpr hdiv_le
  have hnorm_le : ‖f‖ ≤ r := by
    rw [WBVSpace.norm_def]
    exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hr_pos, hmod⟩
  linarith

/-- Rademacher cotype $2$ for $WBV_1[a, b]$ (`main.tex:189–195` erratum analysis): for $a < b$,
the classical-exponent space $WBV_1[a, b]$ satisfies `TauCeti.HasCotype _ 2 ⟨√2, _⟩`, i.e.
$\bigl(\sum_{i=1}^n \|y_i\|_{WBV_1}^2\bigr)^{1/2} \le \sqrt{2} \cdot
\bigl(\mathbb{E}_\varepsilon \|\sum_{i=1}^n \varepsilon_i y_i\|_{WBV_1}^2\bigr)^{1/2}$
for all finite families $y_1, \dots, y_n \in WBV_1[a, b]$. -/
theorem wbv_const_one_hasCotype_two {a b : ℝ} (hab : a < b) :
    TauCeti.HasCotype (WBVSpace a b (fun _ ↦ 1)) 2 (Real.toNNReal √2) := by
  rw [TauCeti.hasCotype_iff]
  intro n y
  cases n with
  | zero => simp [PiLp.norm_eq_of_L2]
  | succ m =>
    let n' := m + 1
    have h_step : ∀ P : Partition a b,
        ‖WithLp.toLp (2 : ℝ≥0∞) (fun i : Fin n' ↦
          ∑ k : Fin P.n, |extWBV (y i) (P.right k) - extWBV (y i) (P.left k)|)‖ ≤
        √2 * TauCeti.rademacherSecondMoment y := by
      intro P
      let w : Fin P.n → PiLp 2 (fun _ : Fin n' ↦ ℝ) := fun k ↦
        WithLp.toLp (2 : ℝ≥0∞) (fun i : Fin n' ↦
          |extWBV (y i) (P.right k) - extWBV (y i) (P.left k)|)
      have h_eq_sum : WithLp.toLp (2 : ℝ≥0∞) (fun i : Fin n' ↦
          ∑ k : Fin P.n, |extWBV (y i) (P.right k) - extWBV (y i) (P.left k)|) =
          ∑ k : Fin P.n, w k := by
        ext i; simp [w]
      have h_khintchine : ∀ k : Fin P.n,
          ‖w k‖ ≤ √2 * (𝔼 ε : Fin n' → ℤˣ,
            |extWBV (∑ i : Fin n', ε i • y i) (P.right k) -
              extWBV (∑ i : Fin n', ε i • y i) (P.left k)|) := fun k ↦ by
        let ak : Fin n' → ℝ := fun i ↦
          extWBV (y i) (P.right k) - extWBV (y i) (P.left k)
        have hwk_norm : ‖w k‖ = ‖WithLp.toLp (2 : ℝ≥0∞) ak‖ := by
          simp only [PiLp.norm_eq_of_L2, w, ak, Real.norm_eq_abs, abs_abs]
        have hszarek :=
          PaperLib.BanachLocalTheory.one_div_sqrt_two_mul_norm_toLp_two_le_rademacherMoment_one
            ak
        have hrad1_eq : TauCeti.rademacherMomentKhintchine 1 ak =
            𝔼 ε : Fin n' → ℤˣ,
              |extWBV (∑ i : Fin n', ε i • y i) (P.right k) -
                extWBV (∑ i : Fin n', ε i • y i) (P.left k)| := by
          simp only [TauCeti.rademacherMoment_def_khintchine, Real.rpow_one, inv_one]
          congr 1; ext ε
          have hmemL := P.mem_Icc_left k
          have hmemR := P.mem_Icc_right k
          have hsub := abs_sum_units_smul_extWBV_sub y ε ⟨P.left k, hmemL⟩ ⟨P.right k, hmemR⟩
          change |∑ i : Fin n', ε i • ak i| = _
          rw [hsub]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rcases Int.units_eq_one_or (ε i) with h | h <;>
            simp [h, ak, extWBV_apply_mem _ hmemR, extWBV_apply_mem _ hmemL]
        rw [hwk_norm]
        refine (div_le_iff₀' (by positivity : (0 : ℝ) < √2)).mp ?_
        rw [div_eq_inv_mul, ← one_div]
        exact hszarek.trans_eq hrad1_eq
      calc ‖WithLp.toLp (2 : ℝ≥0∞) (fun i : Fin n' ↦
              ∑ k : Fin P.n, |extWBV (y i) (P.right k) - extWBV (y i) (P.left k)|)‖
          = ‖∑ k : Fin P.n, w k‖ := by rw [h_eq_sum]
        _ ≤ ∑ k : Fin P.n, ‖w k‖ := norm_sum_le Finset.univ w
        _ ≤ ∑ k : Fin P.n, √2 * (𝔼 ε : Fin n' → ℤˣ,
              |extWBV (∑ i : Fin n', ε i • y i) (P.right k) -
                extWBV (∑ i : Fin n', ε i • y i) (P.left k)|) :=
              Finset.sum_le_sum fun k _ ↦ h_khintchine k
        _ = √2 * (𝔼 ε : Fin n' → ℤˣ,
              ∑ k : Fin P.n, |extWBV (∑ i : Fin n', ε i • y i) (P.right k) -
                extWBV (∑ i : Fin n', ε i • y i) (P.left k)|) := by
              rw [← Finset.mul_sum, ← Finset.expect_sum_comm]
        _ ≤ √2 * (𝔼 ε : Fin n' → ℤˣ, ‖∑ i : Fin n', ε i • y i‖) := by
              gcongr with ε _
              exact partition_sum_const_one_le_norm (∑ i : Fin n', ε i • y i) P
        _ = √2 * TauCeti.rademacherMomentKhintchine 1 y := by
              simp only [TauCeti.rademacherMoment_def_khintchine, Real.rpow_one, inv_one]; rfl
        _ ≤ √2 * TauCeti.rademacherSecondMoment y := by
              gcongr
              exact TauCeti.rademacherMoment_one_le_rademacherSecondMoment y
    by_contra! hnot_cotype
    rw [Real.coe_toNNReal √2 (Real.sqrt_nonneg 2)] at hnot_cotype
    have hn_pos : 0 < (n' : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hsqrt_pos : 0 < √(n' : ℝ) := Real.sqrt_pos.mpr hn_pos
    let δ : ℝ := (‖WithLp.toLp (2 : ℝ≥0∞) y‖ - √2 * TauCeti.rademacherSecondMoment y) /
      (2 * √(n' : ℝ))
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hnot_cotype) (by positivity)
    choose Pᵢ hPᵢ using fun i : Fin n' ↦ exists_partition_norm_sub_le_const_one hab (y i) hδ_pos
    let S : Finset ℝ := insert a (insert b
      (Finset.univ.biUnion fun i : Fin n' ↦ Finset.univ.image (Pᵢ i).pts))
    have haS : a ∈ S := Finset.mem_insert_self a _
    have hbS : b ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
    have hS_icc : ∀ x ∈ S, x ∈ Icc a b := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact left_mem_Icc.mpr hab.le
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact right_mem_Icc.mpr hab.le
        · obtain ⟨i, _, hx'⟩ := Finset.mem_biUnion.mp hx
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx'
          exact (Pᵢ i).mem_Icc_pts j
    let Q := finsetPartition hab S haS hbS hS_icc
    have h_ref_i : ∀ i : Fin n',
        ‖y i‖ ≤ (∑ k : Fin Q.n, |extWBV (y i) (Q.right k) - extWBV (y i) (Q.left k)|) + δ := by
      intro i
      have href : ∀ j : Fin ((Pᵢ i).n + 1), ∃ r : Fin (Q.n + 1), Q.pts r = (Pᵢ i).pts j := by
        intro j
        refine finsetPartition_pts_mem hab S haS hbS hS_icc ?_
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩))
      have hle := partition_sum_le_refinement (extWBV (y i)) (Pᵢ i) Q href
      linarith [hPᵢ i]
    have h_l2_le : ‖WithLp.toLp (2 : ℝ≥0∞) y‖ ≤
        ‖WithLp.toLp (2 : ℝ≥0∞) (fun i : Fin n' ↦
          ∑ k : Fin Q.n, |extWBV (y i) (Q.right k) - extWBV (y i) (Q.left k)|)‖ +
        ‖WithLp.toLp (2 : ℝ≥0∞) (fun _ : Fin n' ↦ δ)‖ := by
      have htri := norm_add_le
        (WithLp.toLp (2 : ℝ≥0∞) (fun i : Fin n' ↦
          ∑ k : Fin Q.n, |extWBV (y i) (Q.right k) - extWBV (y i) (Q.left k)|))
        (WithLp.toLp (2 : ℝ≥0∞) (fun _ : Fin n' ↦ δ))
      refine le_trans ?_ htri
      simp only [PiLp.norm_eq_of_L2, PiLp.add_apply, Real.norm_eq_abs]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
      have h1 : 0 ≤ ‖y i‖ := norm_nonneg _
      have h2 : ‖y i‖ ≤
          |(∑ k : Fin Q.n, |extWBV (y i) (Q.right k) - extWBV (y i) (Q.left k)|) + δ| :=
        (h_ref_i i).trans (le_abs_self _)
      nlinarith
    have h_const_norm : ‖WithLp.toLp (2 : ℝ≥0∞) (fun _ : Fin n' ↦ δ)‖ = √(n' : ℝ) * δ := by
      simp only [PiLp.norm_eq_of_L2, Real.norm_eq_abs, abs_of_pos hδ_pos, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg n'),
        Real.sqrt_sq hδ_pos.le]
    rw [h_const_norm] at h_l2_le
    have h_delta_mul : √(n' : ℝ) * δ =
        (‖WithLp.toLp (2 : ℝ≥0∞) y‖ - √2 * TauCeti.rademacherSecondMoment y) / 2 := by
      dsimp [δ]; field_simp [hsqrt_pos.ne']
    linarith [h_step Q]

/-- Erratum 2 (`main.tex:189–195`, Corollary 2.1 — constant $p \equiv 1$ counterexample): for any
$a < b$, the constant bounded exponent $p \equiv 1$ ($1 \le p(x) \le 1$) yields $WBV_1[a, b]$
having Rademacher cotype $2$, so $WBV_1[a, b]$ contains NO closed linear subspace linearly
homeomorphic to $c_0(\mathbb{N})$. -/
theorem cor_2_1_counterexample_const_one {a b : ℝ} (hab : a < b) :
    ¬ ∃ Y : Submodule ℝ (WBVSpace a b (fun _ ↦ 1)),
      IsClosed (Y : Set (WBVSpace a b (fun _ ↦ 1))) ∧
      Nonempty (Y ≃L[ℝ] ZeroAtInftyContinuousMap ℕ ℝ) := by
  rintro ⟨Y, _, ⟨e⟩⟩
  have hcot_wbv : TauCeti.HasCotype (WBVSpace a b (fun _ ↦ 1)) 2 (Real.toNNReal √2) :=
    wbv_const_one_hasCotype_two hab
  have hcot_Y : TauCeti.HasCotype Y 2 (Real.toNNReal √2) :=
    hcot_wbv.of_linearIsometry Y.subtypeₗᵢ
  have hcot_c0 := hcot_Y.of_continuousLinearEquiv e.symm
  set C : ℝ := ((‖(e.symm.symm : Y →L[ℝ] ZeroAtInftyContinuousMap ℕ ℝ)‖₊ *
    Real.toNNReal √2 *
    ‖(e.symm : ZeroAtInftyContinuousMap ℕ ℝ →L[ℝ] Y)‖₊ : ℝ≥0) : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt (C ^ 2)
  let n := N + 1
  let z : Fin n → ZeroAtInftyContinuousMap ℕ ℝ :=
    fun i ↦ ZeroAtInftyContinuousMap.single i.1 (1 : ℝ)
  have h_ineq := hcot_c0.norm_toLp_le z
  have h_lhs : ‖WithLp.toLp (2 : ℝ≥0∞) z‖ = √(n : ℝ) := by
    simp only [PiLp.norm_eq_of_L2, z, ZeroAtInftyContinuousMap.norm_single, norm_one,
      one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h_rhs : TauCeti.rademacherSecondMoment z ≤ 1 := by
    rw [TauCeti.rademacherSecondMoment_def]
    have h_each : ∀ ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • z i‖ ^ (2 : ℕ) ≤ 1 := by
      intro ε
      have h_norm_le : ‖∑ i : Fin n, ε i • z i‖ ≤ 1 := by
        let s : Finset ℕ := (Finset.univ : Finset (Fin n)).image Fin.val
        let coeff : ℕ → ℝ := fun k ↦ if hk : k < n then (ε ⟨k, hk⟩ : ℝ) else 0
        have hsum_eq : (∑ i : Fin n, ε i • z i) =
            ∑ k ∈ s, ZeroAtInftyContinuousMap.single k (coeff k) := by
          dsimp [s, coeff, z]
          rw [Finset.sum_image (fun i₁ _ i₂ _ h ↦ Fin.ext h)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [dite_eq_left i.2]
          ext k
          simp only [FunLike.coe_smul, Pi.smul_apply, ZeroAtInftyContinuousMap.single_apply]
          split_ifs with h1 <;> rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
        change ((‖∑ i : Fin n, ε i • z i‖₊ : ℝ≥0) : ℝ) ≤ ((1 : ℝ≥0) : ℝ)
        rw [NNReal.coe_le_coe, hsum_eq, ZeroAtInftyContinuousMap.nnnorm_sum_single]
        refine Finset.sup_le fun k _ ↦ ?_
        dsimp [coeff]; split_ifs with hk
        · have h1 : |(ε ⟨k, hk⟩ : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (ε ⟨k, hk⟩) with h | h <;> simp [h]
          exact Subtype.mk_le_mk.mpr (by rw [Real.norm_eq_abs, h1])
        · simp
      have hnn := norm_nonneg (∑ i : Fin n, ε i • z i)
      nlinarith
    have hexp_le : (𝔼 ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • z i‖ ^ (2 : ℕ)) ≤ 1 := by
      rw [Fintype.expect_eq_sum_div_card]
      calc (∑ ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • z i‖ ^ (2 : ℕ)) /
              (Fintype.card (Fin n → ℤˣ) : ℝ)
          ≤ (∑ _ε : Fin n → ℤˣ, (1 : ℝ)) / (Fintype.card (Fin n → ℤˣ) : ℝ) := by
              gcongr with ε _
              exact h_each ε
        _ = 1 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by norm_num; exact hexp_le⟩
  rw [h_lhs] at h_ineq
  have hC_nn : 0 ≤ C := NNReal.coe_nonneg _
  have h_sqrt_le : √(n : ℝ) ≤ C := by
    have : C * TauCeti.rademacherSecondMoment z ≤ C * 1 :=
      mul_le_mul_of_nonneg_left h_rhs hC_nn
    linarith
  have h_n_le : (n : ℝ) ≤ C ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h_sqrt_le 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
  have hN_lt_n : (N : ℝ) < (n : ℝ) := by dsimp [n]; push_cast; linarith
  linarith

/-- Erratum 2 (`main.tex:189–195`, repaired Corollary 2.1): under the strengthened local
hypotheses $1 < p_0 \le p \le M$ and log-Hölder continuity on a nondegenerate subinterval
$[c, d] \subseteq [a, b]$ (and in particular whenever $p = p_0 > 1$ is constant on $[c, d]$),
$WBV_{p(\cdot)}[a, b]$ contains a closed linear subspace linearly homeomorphic to
$c_0(\mathbb{N})$. -/
theorem cor_2_1_repaired {a b : ℝ} {p : ℝ → ℝ} (hab : a < b)
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    {c d p₀ M L : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hp₀ : 1 < p₀) (hp₀M : p₀ ≤ M) (hL : 0 ≤ L)
    (hp_bounds : ∀ x ∈ Icc c d, p₀ ≤ p x ∧ p x ≤ M)
    (hp_log : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d,
      |p x - p y| * Real.log (Real.exp 1 * (d - c) / |x - y|) ≤ L) :
    ∃ Y : Submodule ℝ (WBVSpace a b p),
      IsClosed (Y : Set (WBVSpace a b p)) ∧ Nonempty (Y ≃L[ℝ] ZeroAtInftyContinuousMap ℕ ℝ) := by
  obtain ⟨Y, hY, ⟨e⟩⟩ := exists_closedSubmodule_cle_c0 hab hac hcd hdb hp₀ hp₀M hL hp_bounds hp_log
  exact ⟨Y, hY, ⟨e.symm⟩⟩

end Papers.arxiv_2201_11537
