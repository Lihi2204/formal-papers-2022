module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Azimi, Z. Naghdi,
   "Subspace-hypercyclic conditional type operators on $L^p$-spaces", arXiv:2211.07939,
   https://arxiv.org/abs/2211.07939. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07939.ChebyshevExtract
public import Papers.arxiv_2211_07939.MixingCore
public import Papers.arxiv_2211_07939.PeriodicAndNecessary
public import Mathlib.Data.List.TFAE
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sufficiency, Weak Mixing Equivalences, and Topological Mixing

This module formalizes the second half of Section 2 of M. R. Azimi and Z. Naghdi,
*Subspace-hypercyclic conditional type operators on $L^p$-spaces* (`arXiv:2211.07939`,
`main.tex:530-757`):

- `Papers.arxiv_2211_07939.theorem_2_5_sufficient_of_rnDerivIterSub` and
  `Papers.arxiv_2211_07939.theorem_2_5_sufficient`: Theorem 2.5 (,
  `main.tex:530-625`), sharp sufficient conditions for subspace-hypercyclicity of $T_u$ on
  $L^p(\mathcal{A})$ under the subalgebra a.e. surjectivity hypothesis
  $\varphi^{-1}(\mathcal{A}) = \mathcal{A}$ a.e.
- `Papers.arxiv_2211_07939.proposition_2_6_tfae`: Proposition 2.6 (,
  `main.tex:626-725`), four-way equivalence of the subspace-hypercyclicity criterion,
  subspace-hypercyclicity of $T_u$, subspace-hypercyclicity of $T_u \oplus T_u$, and
  subspace-weak mixing (without requiring $\varphi^{-1}(\mathcal{A}) = \mathcal{A}$ a.e. as a
  standing hypothesis).
- `Papers.arxiv_2211_07939.corollary_2_7_mp`, `Papers.arxiv_2211_07939.corollary_2_7_mpr`,
  and `Papers.arxiv_2211_07939.corollary_2_7_iff`: Corollary 2.7 (,
  `main.tex:726-757`), characterization of subspace-topological mixing of $T_u$ on
  $L^p(\mathcal{A})$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2211_07939

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

section SufficientAndMixing

variable {X : Type*} {m m₀ : MeasurableSpace X}

/-! ## Private Helpers -/

private lemma clm_prodMap_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (n : ℕ) (x : E × E) :
    ((T.prodMap T) ^ n) x = ((T ^ n) x.1, (T ^ n) x.2) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change (T.prodMap T) (((T.prodMap T) ^ k) x) = (T ((T ^ k) x.1), T ((T ^ k) x.2))
    rw [ih]
    rfl

private lemma essSupRestrict_congr_ae {μ : @Measure X m₀} {V : Set X} {f g : X → ℝ}
    (h : f =ᵐ[μ.restrict V] g) :
    essSupRestrict μ V f = essSupRestrict μ V g := by
  rw [essSupRestrict_def, essSupRestrict_def]
  refine essSup_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

/-! ## Theorem 2.5: Sufficient Conditions for Subspace-Hypercyclicity (`main.tex:530-625`) -/

/-- **Theorem 2.5 (subalgebra Radon-Nikodym form, sharp repair)** (`main.tex:530-625`,
): Let $\varphi$ be a normal transformation with
$\varphi^{-1}(\mathcal{A}) = \mathcal{A}$ a.e. and
$\sup_n \|h_n^{\mathcal{A}\sharp}\|_\infty < \infty$. If for every $F \in \mathcal{A}$ with
$0 < \mu(F) < \infty$ there exist $\mathcal{A}$-measurable subsets $V_k \subseteq F$ and integers
$(n_k)$ such that $\mu(F \setminus V_k) \to 0$,
$\|(\prod_{i=0}^{n_k-1} E^{\mathcal{A}}(u) \circ \varphi^i)^{-1}|_{V_k}\|_\infty \to 0$, and
$\|(h^{\mathcal{A}}_{n_k})^{1/p} (\prod_{i=0}^{n_k-1} E^{\mathcal{A}}(u) \circ \varphi^i)
\circ \varphi^{-n_k}|_{V_k}\|_\infty \to 0$ in $\mathbb{R}_{\ge 0}^\infty$, then $T_u$ is
subspace-hypercyclic with respect to $L^p(\mathcal{A})$. -/
theorem theorem_2_5_sufficient_of_rnDerivIterSub (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    [SecondCountableTopology (Lp ℝ p μ)] [Nontrivial (lpMeas ℝ ℝ m p μ)]
    {φ : X → X} (hφ : IsNormalTransformation μ φ) (hφ_meas : Measurable[m, m] φ)
    (hsub : IsSubalgebraAeSurjective m μ φ) {u : X → ℝ}
    (hu : IsBoundedWeightedComp μ p φ u) (hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u)
    (hsharp : ∃ M : ℝ≥0, ∀ n : ℕ,
      (Measure.map ((normalInverse μ φ)^[n]) μ).trim hm ≤ (M : ℝ≥0∞) • (μ.trim hm))
    (hcond : ∀ F : Set X, MeasurableSet[m] F → 0 < μ F → μ F < ⊤ →
      ∃ (V : ℕ → Set X) (n : ℕ → ℕ),
        (∀ k, MeasurableSet[m] (V k) ∧ V k ⊆ F) ∧
        Tendsto (fun k ↦ μ (F \ V k)) atTop (nhds 0) ∧
        Tendsto (fun k ↦ essSupInvRestrict μ (V k) (iterCondWeight hm μ φ u (n k)))
          atTop (nhds 0) ∧
        Tendsto (fun k ↦ essSupRestrict μ (V k) (fun x ↦
          (rnDerivIterSub hm μ φ (n k) x) ^ (1 / p.toReal) *
            iterCondWeight hm μ φ u (n k) ((normalInverse μ φ)^[n k] x)))
          atTop (nhds 0)) :
    IsSubspaceHypercyclic (condWeightedCompCLM hm μ p φ u hu) (lpMeas ℝ ℝ m p μ) := by
  have : BaireSpace (lpMeas ℝ ℝ m p μ) := baireSpace_lpMeas hm μ p
  let T := condWeightedCompCLM hm μ p φ u hu
  let M := lpMeas ℝ ℝ m p μ
  refine IsSubspaceTransitive.isSubspaceHypercyclic
    (isSubspaceTransitive_iff.mpr ⟨isClosed_lpMeas hm μ p, inferInstance, ?_⟩)
  intro U V hU ⟨y, hyU⟩ hV ⟨x, hxV⟩
  rcases Metric.isOpen_iff.mp hU y hyU with ⟨εU, hεU, hballU⟩
  rcases Metric.isOpen_iff.mp hV x hxV with ⟨εV, hεV, hballV⟩
  obtain ⟨f, Ff, hFf_meas, hFf_fin, hf_meas, hf_bdd, hf_supp, hf_mem, hf_dist⟩ :=
    exists_bounded_memLp_subalgebra_dist_lt hm μ hp_top x (half_pos hεV)
  obtain ⟨g, Fg, hFg_meas, hFg_fin, hg_meas, hg_bdd, hg_supp, hg_mem, hg_dist⟩ :=
    exists_bounded_memLp_subalgebra_dist_lt hm μ hp_top y (half_pos hεU)
  obtain ⟨F₀, hF₀_meas, hF₀_pos, hF₀_fin⟩ :=
    exists_pos_measure_subalgebra_of_nontrivial hm μ p hp_top
  let F : Set X := Ff ∪ Fg ∪ F₀
  have hF_meas : MeasurableSet[m] F := (hFf_meas.union hFg_meas).union hF₀_meas
  have hF_pos : 0 < μ F := hF₀_pos.trans_le (measure_mono Set.subset_union_right)
  have hF_fin : μ F < ⊤ := (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
    ⟨(measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hFf_fin, hFg_fin⟩), hF₀_fin⟩)
  obtain ⟨Vs, ns, hVs, hFV, hW_inv, hW_pull⟩ := hcond F hF_meas hF_pos hF_fin
  obtain ⟨w, hw_tend, hTw_tend⟩ := exists_seq_tendsto_and_pow_tendsto hm μ p hp_top hφ hφ_meas hsub
    hu hu_loc hsharp hF_meas hF_fin hf_meas hg_meas hf_bdd hg_bdd
    (fun z hz ↦ hf_supp z fun h ↦ hz (Or.inl (Or.inl h)))
    (fun z hz ↦ hg_supp z fun h ↦ hz (Or.inl (Or.inr h)))
    hf_mem hg_mem hVs hFV hW_inv hW_pull
  have hev_w : ∀ᶠ k in atTop, w k ∈ V := by
    filter_upwards [hw_tend.eventually (Metric.ball_mem_nhds (hf_mem.toLp f) (half_pos hεV))]
      with k hk
    refine hballV ?_
    change dist (w k : Lp ℝ p μ) (x : Lp ℝ p μ) < εV
    calc dist (w k : Lp ℝ p μ) (x : Lp ℝ p μ)
        ≤ dist (w k : Lp ℝ p μ) (hf_mem.toLp f) + dist (hf_mem.toLp f) (x : Lp ℝ p μ) :=
          dist_triangle _ _ _
      _ < εV / 2 + εV / 2 := add_lt_add hk hf_dist
      _ = εV := add_halves εV
  let S : ℕ → M → M := fun k z ↦
    ⟨(T ^ (ns k)) (z : Lp ℝ p μ), condWeightedCompCLM_pow_mem_lpMeas hm μ p φ u hu z.2 (ns k)⟩
  have hS_cont : ∀ k, Continuous (S k) := fun k ↦
    ((T ^ (ns k)).continuous.comp continuous_subtype_val).subtype_mk _
  have hev_Tw : ∀ᶠ k in atTop, S k (w k) ∈ U := by
    filter_upwards [hTw_tend.eventually (Metric.ball_mem_nhds (hg_mem.toLp g) (half_pos hεU))]
      with k hk
    refine hballU ?_
    change dist ((T ^ (ns k)) (w k : Lp ℝ p μ)) (y : Lp ℝ p μ) < εU
    calc dist ((T ^ (ns k)) (w k : Lp ℝ p μ)) (y : Lp ℝ p μ)
        ≤ dist ((T ^ (ns k)) (w k : Lp ℝ p μ)) (hg_mem.toLp g) +
            dist (hg_mem.toLp g) (y : Lp ℝ p μ) := dist_triangle _ _ _
      _ < εU / 2 + εU / 2 := add_lt_add hk hg_dist
      _ = εU := add_halves εU
  rcases (hev_w.and hev_Tw).exists with ⟨k, hwkV, hSwkU⟩
  exact ⟨ns k, (S k) ⁻¹' U ∩ V, (hU.preimage (hS_cont k)).inter hV, ⟨w k, hSwkU, hwkV⟩,
    fun z ⟨hzU, hzV⟩ ↦ ⟨⟨S k z, hzU, rfl⟩, hzV⟩⟩

/-- **Theorem 2.5** (`main.tex:530-625`, , sharp repair with
$\varphi^{-1}(\mathcal{A}) = \mathcal{A}$ a.e.): Sufficient condition for subspace-hypercyclicity
of $T_u$ on $L^p(\mathcal{A})$ stated with the ambient Radon-Nikodym derivative $h_{n_k}$. The
finitely non-mixing and full-support ($\sigma(u) = X$) hypotheses of the paper are not needed for
sufficiency. -/
theorem theorem_2_5_sufficient (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite μ] [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    [SecondCountableTopology (Lp ℝ p μ)] [Nontrivial (lpMeas ℝ ℝ m p μ)]
    {φ : X → X} (hφ : IsNormalTransformation μ φ) (hφ_meas : Measurable[m, m] φ)
    (hsub : IsSubalgebraAeSurjective m μ φ) {u : X → ℝ}
    (hu : IsBoundedWeightedComp μ p φ u) (hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u)
    (hsharp : ∃ M : ℝ≥0, ∀ n : ℕ,
      (Measure.map ((normalInverse μ φ)^[n]) μ).trim hm ≤ (M : ℝ≥0∞) • (μ.trim hm))
    (hcond : ∀ F : Set X, MeasurableSet[m] F → 0 < μ F → μ F < ⊤ →
      ∃ (V : ℕ → Set X) (n : ℕ → ℕ),
        (∀ k, MeasurableSet[m] (V k) ∧ V k ⊆ F) ∧
        Tendsto (fun k ↦ μ (F \ V k)) atTop (nhds 0) ∧
        Tendsto (fun k ↦ essSupInvRestrict μ (V k) (iterCondWeight hm μ φ u (n k)))
          atTop (nhds 0) ∧
        Tendsto (fun k ↦ essSupRestrict μ (V k) (fun x ↦
          (rnDerivIter μ φ (n k) x) ^ (1 / p.toReal) *
            iterCondWeight hm μ φ u (n k) ((normalInverse μ φ)^[n k] x)))
          atTop (nhds 0)) :
    IsSubspaceHypercyclic (condWeightedCompCLM hm μ p φ u hu) (lpMeas ℝ ℝ m p μ) := by
  refine theorem_2_5_sufficient_of_rnDerivIterSub hm μ p hp_top hφ hφ_meas hsub hu hu_loc hsharp ?_
  intro F hF_meas hF_pos hF_fin
  obtain ⟨V, n, hV, hFV, hW_inv, hW_pull⟩ := hcond F hF_meas hF_pos hF_fin
  refine ⟨V, n, hV, hFV, hW_inv, ?_⟩
  have hφ_qmp : QuasiMeasurePreserving φ μ μ := (isNormalTransformation_iff.mp hφ).1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hW_pull (fun _ ↦ zero_le)
    fun k ↦ ?_
  have : SigmaFinite (μ.trim (comap_iterate_le hm hφ_meas (n k))) :=
    hsub.sigmaFinite_trim_comap_iterate hm hφ_qmp hφ_meas (n k)
  have : SigmaFinite ((Measure.map (φ^[n k]) μ).trim hm) :=
    sigmaFinite_trim_map_iterate_of_comap hm hφ_meas (n k) this
  have hw_aem : AEStronglyMeasurable[m]
      (iterCondWeight hm μ φ u (n k) ∘ (normalInverse μ φ)^[n k]) μ :=
    hsub.aestronglyMeasurable_comp_normalInverse_iterate hφ
      (stronglyMeasurable_iterCondWeight hm μ hφ_meas u (n k)) (n k)
  let w := hw_aem.mk _
  have hw_ae : iterCondWeight hm μ φ u (n k) ∘ (normalInverse μ φ)^[n k] =ᵐ[μ] w := hw_aem.ae_eq_mk
  have hle := essSupRestrict_rnDerivIterSub_le hm hφ_qmp (n k) (hV k).1
    hw_aem.stronglyMeasurable_mk Fact.out hp_top
  have heq₁ : essSupRestrict μ (V k) (fun x ↦ (rnDerivIterSub hm μ φ (n k) x) ^ (1 / p.toReal) *
        iterCondWeight hm μ φ u (n k) ((normalInverse μ φ)^[n k] x)) =
      essSupRestrict μ (V k) (fun x ↦ (rnDerivIterSub hm μ φ (n k) x) ^ (1 / p.toReal) * w x) :=
    essSupRestrict_congr_ae (by
      filter_upwards [ae_restrict_of_ae hw_ae] with x hx; dsimp only [Function.comp_apply] at hx
      rw [hx])
  have heq₂ : essSupRestrict μ (V k) (fun x ↦ (rnDerivIter μ φ (n k) x) ^ (1 / p.toReal) *
        iterCondWeight hm μ φ u (n k) ((normalInverse μ φ)^[n k] x)) =
      essSupRestrict μ (V k) (fun x ↦ (rnDerivIter μ φ (n k) x) ^ (1 / p.toReal) * w x) :=
    essSupRestrict_congr_ae (by
      filter_upwards [ae_restrict_of_ae hw_ae] with x hx; dsimp only [Function.comp_apply] at hx
      rw [hx])
  rw [heq₁, heq₂]; exact hle

/-! ## Proposition 2.6: Four-Way Equivalence (`main.tex:626-725`) -/

/-- **Proposition 2.6** (`main.tex:626-725`, ): Let $\varphi$ be a normal finitely
non-mixing transformation with $\varphi^{-1}(\mathcal{A}) \subseteq \mathcal{A}$ and
$\sup_n \|h_n^\sharp\|_\infty < \infty$. Then the following are equivalent for $T_u$ on
$L^p(\mathcal{A})$ ($1 \le p < \infty$, $L^p(\Sigma)$ separable):
(i) $T_u$ satisfies the subspace-hypercyclicity criterion;
(ii) $T_u$ is subspace-hypercyclic with respect to $L^p(\mathcal{A})$;
(iii) $T_u \oplus T_u$ is subspace-hypercyclic with respect to
$L^p(\mathcal{A}) \oplus L^p(\mathcal{A})$;
(iv) $T_u$ is subspace-weakly mixing with respect to $L^p(\mathcal{A})$. -/
theorem proposition_2_6_tfae (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    [SecondCountableTopology (Lp ℝ p μ)]
    {φ : X → X} (hφ : IsNormalTransformation μ φ) (hφ_meas : Measurable[m, m] φ)
    (hφ_fnm : IsFinitelyNonMixing μ φ)
    (hsharp : ∃ M : ℝ≥0, ∀ n : ℕ, Measure.map ((normalInverse μ φ)^[n]) μ ≤ (M : ℝ≥0∞) • μ)
    {u : X → ℝ} (hu : IsBoundedWeightedComp μ p φ u)
    (hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u)
    (hW_loc : ∀ n : ℕ, IsLocallyIntegrableOnSubalgebra (comap_iterate_le hm hφ_meas n) μ
      (iterCondWeight hm μ φ u n)) :
    let T := condWeightedCompCLM hm μ p φ u hu
    let M := lpMeas ℝ ℝ m p μ
    List.TFAE [
      SatisfiesSubspaceHypercyclicityCriterion T M,
      IsSubspaceHypercyclic T M,
      IsSubspaceHypercyclic (T.prodMap T) (M.prod M),
      IsSubspaceWeaklyMixing T M
    ] := by
  intro T M
  have : BaireSpace M := baireSpace_lpMeas hm μ p
  have : BaireSpace (M.prod M) := baireSpace_lpMeas_prod hm μ p
  tfae_have 1 → 2 := fun h ↦ h.isSubspaceHypercyclic
  tfae_have 3 → 4 := fun h ↦ isSubspaceWeaklyMixing_iff.mpr h
  tfae_have 4 → 1 := fun h ↦
    h.satisfiesSubspaceHypercyclicityCriterion (condWeightedCompCLM_mem_lpMeas hm μ p φ u hu)
  tfae_have 2 → 3 := fun hhyp ↦ by
    rcases isSubspaceHypercyclic_iff.mp hhyp with ⟨_, hvec⟩
    have hM_nt : Nontrivial M := (isSubspaceHypercyclicVector_iff.mp hvec).2.1
    have hMM_nt : Nontrivial (M.prod M) := by
      obtain ⟨a, b, hab⟩ := hM_nt
      exact ⟨⟨⟨(a.1, 0), Submodule.mem_prod.mpr ⟨a.2, M.zero_mem⟩⟩,
        ⟨(b.1, 0), Submodule.mem_prod.mpr ⟨b.2, M.zero_mem⟩⟩,
        fun h ↦ hab (Subtype.ext (congrArg Prod.fst (Subtype.ext_iff.mp h)))⟩⟩
    have hsub : IsSubalgebraAeSurjective m μ φ :=
      isSubalgebraAeSurjective_of_denseRange hm μ p hp_top hφ_meas hu hu_loc
        (hhyp.denseRange_on_subspace (condWeightedCompCLM_mem_lpMeas hm μ p φ u hu))
    have hsharp_trim : ∃ C : ℝ≥0, ∀ n : ℕ,
        (Measure.map ((normalInverse μ φ)^[n]) μ).trim hm ≤ (C : ℝ≥0∞) • (μ.trim hm) := by
      rcases hsharp with ⟨C, hC⟩
      exact ⟨C, fun n ↦ trim_le_smul_of_le_smul hm (hC n)⟩
    refine IsSubspaceTransitive.isSubspaceHypercyclic
      (isSubspaceTransitive_iff.mpr
        ⟨isClosed_lpMeas_prod hm μ p, hMM_nt, fun U V hU ⟨y, hyU⟩ hV ⟨x, hxV⟩ ↦ ?_⟩)
    rcases Metric.isOpen_iff.mp hU y hyU with ⟨εU, hεU, hballU⟩
    rcases Metric.isOpen_iff.mp hV x hxV with ⟨εV, hεV, hballV⟩
    have hx_mem := Submodule.mem_prod.mp x.2
    have hy_mem := Submodule.mem_prod.mp y.2
    obtain ⟨f₁, F₁, hF₁_m, hF₁_f, hf₁_m, hf₁_b, hf₁_s, hf₁_Lp, hf₁_d⟩ :=
      exists_bounded_memLp_subalgebra_dist_lt hm μ hp_top ⟨x.1.1, hx_mem.1⟩ (half_pos hεV)
    obtain ⟨f₂, F₂, hF₂_m, hF₂_f, hf₂_m, hf₂_b, hf₂_s, hf₂_Lp, hf₂_d⟩ :=
      exists_bounded_memLp_subalgebra_dist_lt hm μ hp_top ⟨x.1.2, hx_mem.2⟩ (half_pos hεV)
    obtain ⟨g₁, G₁, hG₁_m, hG₁_f, hg₁_m, hg₁_b, hg₁_s, hg₁_Lp, hg₁_d⟩ :=
      exists_bounded_memLp_subalgebra_dist_lt hm μ hp_top ⟨y.1.1, hy_mem.1⟩ (half_pos hεU)
    obtain ⟨g₂, G₂, hG₂_m, hG₂_f, hg₂_m, hg₂_b, hg₂_s, hg₂_Lp, hg₂_d⟩ :=
      exists_bounded_memLp_subalgebra_dist_lt hm μ hp_top ⟨y.1.2, hy_mem.2⟩ (half_pos hεU)
    obtain ⟨F₀, hF₀_m, hF₀_p, hF₀_f⟩ := exists_pos_measure_subalgebra_of_nontrivial hm μ p hp_top
    let F : Set X := ((F₁ ∪ F₂) ∪ (G₁ ∪ G₂)) ∪ F₀
    have hF_meas : MeasurableSet[m] F :=
      ((hF₁_m.union hF₂_m).union (hG₁_m.union hG₂_m)).union hF₀_m
    have hF_pos : 0 < μ F := hF₀_p.trans_le (measure_mono Set.subset_union_right)
    have hF_fin : μ F < ⊤ := (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨(measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
        ⟨(measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hF₁_f, hF₂_f⟩),
         (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hG₁_f, hG₂_f⟩)⟩), hF₀_f⟩)
    obtain ⟨Vs, ns, hVs, hFV, hW_inv, hW_pull⟩ :=
      exists_good_seq_of_isSubspaceHypercyclic hm μ p hp_top hφ hφ_meas hφ_fnm hu hu_loc hW_loc
        hhyp hF_meas hF_pos hF_fin
    obtain ⟨w₁, hw₁_t, hTw₁_t⟩ := exists_seq_tendsto_and_pow_tendsto hm μ p hp_top hφ hφ_meas hsub
      hu hu_loc hsharp_trim hF_meas hF_fin hf₁_m hg₁_m hf₁_b hg₁_b
      (fun z hz ↦ hf₁_s z fun h ↦ hz (Or.inl (Or.inl (Or.inl h))))
      (fun z hz ↦ hg₁_s z fun h ↦ hz (Or.inl (Or.inr (Or.inl h))))
      hf₁_Lp hg₁_Lp hVs hFV hW_inv hW_pull
    obtain ⟨w₂, hw₂_t, hTw₂_t⟩ := exists_seq_tendsto_and_pow_tendsto hm μ p hp_top hφ hφ_meas hsub
      hu hu_loc hsharp_trim hF_meas hF_fin hf₂_m hg₂_m hf₂_b hg₂_b
      (fun z hz ↦ hf₂_s z fun h ↦ hz (Or.inl (Or.inl (Or.inr h))))
      (fun z hz ↦ hg₂_s z fun h ↦ hz (Or.inl (Or.inr (Or.inr h))))
      hf₂_Lp hg₂_Lp hVs hFV hW_inv hW_pull
    let w : ℕ → M.prod M := fun k ↦
      ⟨((w₁ k : Lp ℝ p μ), (w₂ k : Lp ℝ p μ)), Submodule.mem_prod.mpr ⟨(w₁ k).2, (w₂ k).2⟩⟩
    let S : ℕ → M.prod M → M.prod M := fun k z ↦
      ⟨((T.prodMap T) ^ (ns k)) (z : Lp ℝ p μ × Lp ℝ p μ), by
        rw [clm_prodMap_pow]
        have hz := Submodule.mem_prod.mp z.2
        exact Submodule.mem_prod.mpr
          ⟨condWeightedCompCLM_pow_mem_lpMeas hm μ p φ u hu hz.1 (ns k),
           condWeightedCompCLM_pow_mem_lpMeas hm μ p φ u hu hz.2 (ns k)⟩⟩
    have hS_cont : ∀ k, Continuous (S k) := fun k ↦
      (((T.prodMap T) ^ (ns k)).continuous.comp continuous_subtype_val).subtype_mk _
    have hev_V : ∀ᶠ k in atTop, w k ∈ V := by
      filter_upwards
        [hw₁_t.eventually (Metric.ball_mem_nhds (hf₁_Lp.toLp f₁) (half_pos hεV)),
         hw₂_t.eventually (Metric.ball_mem_nhds (hf₂_Lp.toLp f₂) (half_pos hεV))] with k hk1 hk2
      refine hballV ?_
      change max (dist (w₁ k : Lp ℝ p μ) x.1.1) (dist (w₂ k : Lp ℝ p μ) x.1.2) < εV
      exact max_lt
        ((dist_triangle _ (hf₁_Lp.toLp f₁) _).trans_lt (by linarith [hk1, hf₁_d]))
        ((dist_triangle _ (hf₂_Lp.toLp f₂) _).trans_lt (by linarith [hk2, hf₂_d]))
    have hev_U : ∀ᶠ k in atTop, S k (w k) ∈ U := by
      filter_upwards
        [hTw₁_t.eventually (Metric.ball_mem_nhds (hg₁_Lp.toLp g₁) (half_pos hεU)),
         hTw₂_t.eventually (Metric.ball_mem_nhds (hg₂_Lp.toLp g₂) (half_pos hεU))] with k hk1 hk2
      refine hballU ?_
      change dist (((T.prodMap T) ^ (ns k)) (w k : Lp ℝ p μ × Lp ℝ p μ)) y.1 < εU
      rw [clm_prodMap_pow]
      change max (dist ((T ^ (ns k)) (w₁ k : Lp ℝ p μ)) y.1.1)
        (dist ((T ^ (ns k)) (w₂ k : Lp ℝ p μ)) y.1.2) < εU
      exact max_lt
        ((dist_triangle _ (hg₁_Lp.toLp g₁) _).trans_lt (by linarith [hk1, hg₁_d]))
        ((dist_triangle _ (hg₂_Lp.toLp g₂) _).trans_lt (by linarith [hk2, hg₂_d]))
    rcases (hev_V.and hev_U).exists with ⟨k, hwkV, hSwkU⟩
    exact ⟨ns k, (S k) ⁻¹' U ∩ V, (hU.preimage (hS_cont k)).inter hV, ⟨w k, hSwkU, hwkV⟩,
      fun z ⟨hzU, hzV⟩ ↦ ⟨⟨S k z, hzU, rfl⟩, hzV⟩⟩
  tfae_finish

/-! ## Corollary 2.7: Characterization of Subspace-Topological Mixing (`main.tex:726-757`) -/

/-- **Corollary 2.7 (`(i) ⇒ (ii)`, unrepaired)** (`main.tex:726-757`, ): If $T_u$ is
subspace-topologically mixing with respect to $L^p(\mathcal{A})$ for a normal finitely non-mixing
transformation $\varphi$ with $\varphi^{-1}(\mathcal{A}) \subseteq \mathcal{A}$, then for every
$F \in \mathcal{A}$ with $0 < \mu(F) < \infty$ there exist $\mathcal{A}$-measurable subsets
$V_n \subseteq F$ satisfying the full-sequence $\mathbb{R}_{\ge 0}^\infty$ convergence
conditions. -/
theorem corollary_2_7_mp (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {φ : X → X} (hφ : IsNormalTransformation μ φ) (hφ_meas : Measurable[m, m] φ)
    (hφ_fnm : IsFinitelyNonMixing μ φ) {u : X → ℝ}
    (hu : IsBoundedWeightedComp μ p φ u) (hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u)
    (hW_loc : ∀ n : ℕ, IsLocallyIntegrableOnSubalgebra (comap_iterate_le hm hφ_meas n) μ
      (iterCondWeight hm μ φ u n))
    (hmix : IsSubspaceTopologicallyMixing (condWeightedCompCLM hm μ p φ u hu) (lpMeas ℝ ℝ m p μ))
    {F : Set X} (hF_meas : MeasurableSet[m] F) (hF_pos : 0 < μ F) (hF_fin : μ F < ⊤) :
    ∃ V : ℕ → Set X,
      (∀ n, MeasurableSet[m] (V n) ∧ V n ⊆ F) ∧
      Tendsto (fun n ↦ μ (F \ V n)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ essSupInvRestrict μ (V n) (iterCondWeight hm μ φ u n))
        atTop (nhds 0) ∧
      Tendsto (fun n ↦ essSupRestrict μ (V n) (fun x ↦
        (rnDerivIterSub hm μ φ n x) ^ (1 / p.toReal) *
          iterCondWeight hm μ φ u n ((normalInverse μ φ)^[n] x)))
        atTop (nhds 0) := by
  let T := condWeightedCompCLM hm μ p φ u hu
  have hsub : IsSubalgebraAeSurjective m μ φ :=
    isSubalgebraAeSurjective_of_denseRange hm μ p hp_top hφ_meas hu hu_loc
      (hmix.denseRange_on_subspace (condWeightedCompCLM_mem_lpMeas hm μ p φ u hu))
  let χF : Lp ℝ p μ := indicatorConstLp p (hm F hF_meas) hF_fin.ne (1 : ℝ)
  have hχF_mem : χF ∈ lpMeas ℝ ℝ m p μ := indicatorConstLp_mem_lpMeas_ce hm hF_meas hF_fin 1
  have hlevel : ∀ k : ℕ, ∃ Mk : ℕ, ∀ n ≥ Mk, ∃ V : Set X,
      MeasurableSet[m] V ∧ V ⊆ F ∧
      μ (F \ V) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∧
      essSupInvRestrict μ V (iterCondWeight hm μ φ u n) ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∧
      essSupRestrict μ V (fun x ↦ (rnDerivIterSub hm μ φ n x) ^ (1 / p.toReal) *
        iterCondWeight hm μ φ u n ((normalInverse μ φ)^[n] x)) ≤
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) := fun k ↦ by
    obtain ⟨ε₁, δ₄, η, N₀, N₁, hε₁_pos, hε₁_lt, hε₁_ratio, hδ₄_sum, hε₁_pow, hη, hdisj⟩ :=
      exists_chebyshev_params hm hp_top hφ_fnm hF_meas hF_pos hF_fin
        (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
    let U : Set (lpMeas ℝ ℝ m p μ) := Metric.ball ⟨χF, hχF_mem⟩ (ε₁ ^ 2)
    have hU_open : IsOpen U := Metric.isOpen_ball
    have hU_ne : U.Nonempty := ⟨⟨χF, hχF_mem⟩, Metric.mem_ball_self (sq_pos_of_pos hε₁_pos)⟩
    obtain ⟨N_mix, hN_mix⟩ := (isSubspaceTopologicallyMixing_iff.mp hmix).2.2 U U
      hU_open hU_ne hU_open hU_ne
    refine ⟨max N_mix (max N₀ N₁ + 1), fun n hn ↦ ?_⟩
    obtain ⟨W, _, ⟨z, hzW⟩, hWsub⟩ := hN_mix n (le_trans (le_max_left _ _) hn)
    have hz_in : z ∈ U := (hWsub hzW).2
    rcases (hWsub hzW).1 with ⟨y, hyU, hy_eq⟩
    have hf_dist : ‖(z : Lp ℝ p μ) - χF‖ < ε₁ ^ 2 := by
      have h1 : dist (z : Lp ℝ p μ) χF < ε₁ ^ 2 := hz_in; rwa [dist_eq_norm] at h1
    have hTn_dist : ‖(T ^ n) (z : Lp ℝ p μ) - χF‖ < ε₁ ^ 2 := by
      have h1 : dist (y : Lp ℝ p μ) χF < ε₁ ^ 2 := hyU
      rw [dist_eq_norm] at h1
      change ‖(T ^ n) (z : Lp ℝ p μ) - χF‖ < ε₁ ^ 2
      rw [← hy_eq]; exact h1
    obtain ⟨V, hV_meas, hV_sub, hFV_lt, hinv, hpull⟩ :=
      exists_good_subset_of_near_indicator hm μ p hp_top hφ hφ_meas hsub hu hu_loc n (hW_loc n)
        hF_meas hF_fin (hdisj n (by omega)) hε₁_pos hε₁_lt hε₁_ratio hδ₄_sum hε₁_pow
        (hη n (by omega)) z.2 hf_dist hTn_dist
    exact ⟨V, hV_meas, hV_sub, hFV_lt.trans_le (min_le_right _ _), hinv, hpull⟩
  choose M hM using hlevel
  let N : ℕ → ℕ := Nat.rec (M 0) fun k prev ↦ max (prev + 1) (M (k + 1))
  have hN_ge : ∀ k, M k ≤ N k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k' => exact le_max_right _ _
  have hN_strict : StrictMono N :=
    strictMono_nat_of_lt_succ fun k ↦ lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  let k_of : ℕ → ℕ := Nat.rec 0 fun n prev ↦ if N (prev + 1) ≤ n + 1 then prev + 1 else prev
  have hk_inv : ∀ n, (n < N 0 → k_of n = 0) ∧ (N 0 ≤ n → N (k_of n) ≤ n) ∧ n < N (k_of n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ ↦ rfl, fun h ↦ h, ?_⟩
      exact lt_of_le_of_lt (Nat.zero_le (N 0)) (hN_strict Nat.zero_lt_one)
    | succ n ih =>
      rcases ih with ⟨ih0, ih_le, ih_lt⟩
      change (n + 1 < N 0 → (if N (k_of n + 1) ≤ n + 1 then k_of n + 1 else k_of n) = 0) ∧
        (N 0 ≤ n + 1 → N (if N (k_of n + 1) ≤ n + 1 then k_of n + 1 else k_of n) ≤ n + 1) ∧
        n + 1 < N ((if N (k_of n + 1) ≤ n + 1 then k_of n + 1 else k_of n) + 1)
      split_ifs with h
      · refine ⟨fun hlt ↦ ?_, fun _ ↦ h, ?_⟩
        · have : N 0 ≤ N (k_of n + 1) := hN_strict.monotone (Nat.zero_le (k_of n + 1))
          omega
        · have : N (k_of n + 1) < N (k_of n + 1 + 1) := hN_strict (Nat.lt_succ_self (k_of n + 1))
          omega
      · refine ⟨fun hlt ↦ ih0 (by omega), fun hge ↦ ?_, by omega⟩
        rcases le_or_gt (N 0) n with h0 | h0
        · exact (ih_le h0).trans (Nat.le_succ n)
        · rw [ih0 h0]; exact hge
  have hk_le : ∀ n, N 0 ≤ n → N (k_of n) ≤ n := fun n hn ↦ (hk_inv n).2.1 hn
  have hK_le_k : ∀ K n, N K ≤ n → K ≤ k_of n := fun K n hKn ↦ by
    have hlt : N K < N (k_of n + 1) := lt_of_le_of_lt hKn (hk_inv n).2.2
    exact Nat.lt_succ_iff.mp (hN_strict.lt_iff_lt.mp hlt)
  let tol : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))
  have hV_ex : ∀ n, ∃ Vn : Set X, MeasurableSet[m] Vn ∧ Vn ⊆ F ∧
      (N 0 ≤ n →
        μ (F \ Vn) < tol (k_of n) ∧
        essSupInvRestrict μ Vn (iterCondWeight hm μ φ u n) ≤ tol (k_of n) ∧
        essSupRestrict μ Vn (fun x ↦ (rnDerivIterSub hm μ φ n x) ^ (1 / p.toReal) *
          iterCondWeight hm μ φ u n ((normalInverse μ φ)^[n] x)) ≤ tol (k_of n)) := fun n ↦ by
    rcases le_or_gt (N 0) n with h | h
    · obtain ⟨Vn, h1, h2, h3, h4, h5⟩ := hM (k_of n) n ((hN_ge (k_of n)).trans (hk_le n h))
      exact ⟨Vn, h1, h2, fun _ ↦ ⟨h3, h4, h5⟩⟩
    · exact ⟨F, hF_meas, subset_rfl, fun hge ↦ absurd hge (not_le_of_gt h)⟩
  choose V hV_meas hV_sub hV_spec using hV_ex
  have hk_tend : Tendsto k_of atTop atTop := tendsto_atTop_atTop.mpr fun K ↦
    ⟨N K, fun n hn ↦ hK_le_k K n hn⟩
  have htend_enn : Tendsto (fun n ↦ tol (k_of n)) atTop (nhds 0) := by
    have h1 : Tendsto tol atTop (nhds 0) := by
      simpa only [tol, Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    exact h1.comp hk_tend
  refine ⟨V, fun n ↦ ⟨hV_meas n, hV_sub n⟩, ?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_enn
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact (hV_spec n hn).1.le
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_enn
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact (hV_spec n hn).2.1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_enn
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact (hV_spec n hn).2.2

/-- **Corollary 2.7 (`(ii) ⇒ (i)`, sharp repair)** (`main.tex:726-757`, ): Under
$\varphi^{-1}(\mathcal{A}) = \mathcal{A}$ a.e., $L^p(\mathcal{A})$ nontrivial, and
$\sup_n \|h_n^\sharp\|_\infty < \infty$, the full-sequence $\mathbb{R}_{\ge 0}^\infty$ condition
implies that $T_u$ is subspace-topologically mixing on $L^p(\mathcal{A})$. -/
theorem corollary_2_7_mpr (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    [Nontrivial (lpMeas ℝ ℝ m p μ)]
    {φ : X → X} (hφ : IsNormalTransformation μ φ) (hφ_meas : Measurable[m, m] φ)
    (hsub : IsSubalgebraAeSurjective m μ φ)
    (hsharp : ∃ M : ℝ≥0, ∀ n : ℕ, Measure.map ((normalInverse μ φ)^[n]) μ ≤ (M : ℝ≥0∞) • μ)
    {u : X → ℝ} (hu : IsBoundedWeightedComp μ p φ u)
    (hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u)
    (hcond : ∀ F : Set X, MeasurableSet[m] F → 0 < μ F → μ F < ⊤ →
      ∃ V : ℕ → Set X,
        (∀ n, MeasurableSet[m] (V n) ∧ V n ⊆ F) ∧
        Tendsto (fun n ↦ μ (F \ V n)) atTop (nhds 0) ∧
        Tendsto (fun n ↦ essSupInvRestrict μ (V n) (iterCondWeight hm μ φ u n))
          atTop (nhds 0) ∧
        Tendsto (fun n ↦ essSupRestrict μ (V n) (fun x ↦
          (rnDerivIterSub hm μ φ n x) ^ (1 / p.toReal) *
            iterCondWeight hm μ φ u n ((normalInverse μ φ)^[n] x)))
          atTop (nhds 0)) :
    IsSubspaceTopologicallyMixing (condWeightedCompCLM hm μ p φ u hu) (lpMeas ℝ ℝ m p μ) := by
  let T := condWeightedCompCLM hm μ p φ u hu
  let M := lpMeas ℝ ℝ m p μ
  have hsharp_trim : ∃ C : ℝ≥0, ∀ n : ℕ,
      (Measure.map ((normalInverse μ φ)^[n]) μ).trim hm ≤ (C : ℝ≥0∞) • (μ.trim hm) := by
    rcases hsharp with ⟨C, hC⟩
    exact ⟨C, fun n ↦ trim_le_smul_of_le_smul hm (hC n)⟩
  refine isSubspaceTopologicallyMixing_iff.mpr
    ⟨isClosed_lpMeas hm μ p, inferInstance, fun U V hU ⟨y, hyU⟩ hV ⟨x, hxV⟩ ↦ ?_⟩
  rcases Metric.isOpen_iff.mp hU y hyU with ⟨εU, hεU, hballU⟩
  rcases Metric.isOpen_iff.mp hV x hxV with ⟨εV, hεV, hballV⟩
  obtain ⟨f, Ff, hFf_meas, hFf_fin, hf_meas, hf_bdd, hf_supp, hf_mem, hf_dist⟩ :=
    exists_bounded_memLp_subalgebra_dist_lt hm μ hp_top x (half_pos hεV)
  obtain ⟨g, Fg, hFg_meas, hFg_fin, hg_meas, hg_bdd, hg_supp, hg_mem, hg_dist⟩ :=
    exists_bounded_memLp_subalgebra_dist_lt hm μ hp_top y (half_pos hεU)
  obtain ⟨F₀, hF₀_meas, hF₀_pos, hF₀_fin⟩ :=
    exists_pos_measure_subalgebra_of_nontrivial hm μ p hp_top
  let F : Set X := Ff ∪ Fg ∪ F₀
  have hF_meas : MeasurableSet[m] F := (hFf_meas.union hFg_meas).union hF₀_meas
  have hF_pos : 0 < μ F := hF₀_pos.trans_le (measure_mono Set.subset_union_right)
  have hF_fin : μ F < ⊤ := (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
    ⟨(measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hFf_fin, hFg_fin⟩), hF₀_fin⟩)
  obtain ⟨Vs, hVs, hFV, hW_inv, hW_pull⟩ := hcond F hF_meas hF_pos hF_fin
  obtain ⟨w, hw_tend, hTw_tend⟩ := exists_seq_tendsto_and_pow_tendsto hm μ p hp_top hφ hφ_meas hsub
    hu hu_loc hsharp_trim hF_meas hF_fin hf_meas hg_meas hf_bdd hg_bdd
    (fun z hz ↦ hf_supp z fun h ↦ hz (Or.inl (Or.inl h)))
    (fun z hz ↦ hg_supp z fun h ↦ hz (Or.inl (Or.inr h)))
    hf_mem hg_mem hVs hFV hW_inv hW_pull (n := id)
  let S : ℕ → M → M := fun n z ↦
    ⟨(T ^ n) (z : Lp ℝ p μ), condWeightedCompCLM_pow_mem_lpMeas hm μ p φ u hu z.2 n⟩
  have hS_cont : ∀ n, Continuous (S n) := fun n ↦
    ((T ^ n).continuous.comp continuous_subtype_val).subtype_mk _
  have hev_w : ∀ᶠ n in atTop, w n ∈ V := by
    filter_upwards [hw_tend.eventually (Metric.ball_mem_nhds (hf_mem.toLp f) (half_pos hεV))]
      with n hn
    refine hballV ?_
    change dist (w n : Lp ℝ p μ) (x : Lp ℝ p μ) < εV
    exact (dist_triangle _ (hf_mem.toLp f) _).trans_lt (by linarith [hn, hf_dist])
  have hev_Tw : ∀ᶠ n in atTop, S n (w n) ∈ U := by
    filter_upwards [hTw_tend.eventually (Metric.ball_mem_nhds (hg_mem.toLp g) (half_pos hεU))]
      with n hn
    refine hballU ?_
    change dist ((T ^ n) (w n : Lp ℝ p μ)) (y : Lp ℝ p μ) < εU
    have hn' : dist ((T ^ n) (w n : Lp ℝ p μ)) (hg_mem.toLp g) < εU / 2 := hn
    exact (dist_triangle _ (hg_mem.toLp g) _).trans_lt (by linarith [hn', hg_dist])
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_w.and hev_Tw)
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hwnV, hSwnU⟩
  exact ⟨(S n) ⁻¹' U ∩ V, (hU.preimage (hS_cont n)).inter hV, ⟨w n, hSwnU, hwnV⟩,
    fun z ⟨hzU, hzV⟩ ↦ ⟨⟨S n z, hzU, rfl⟩, hzV⟩⟩

/-- **Corollary 2.7** (`main.tex:726-757`, , sharp repair combining `corollary_2_7_mp`
and `corollary_2_7_mpr`): Under $\varphi^{-1}(\mathcal{A}) = \mathcal{A}$ a.e. and
$L^p(\mathcal{A})$ nontrivial, subspace-topological mixing of $T_u$ on $L^p(\mathcal{A})$ is
equivalent to the full-sequence $\mathbb{R}_{\ge 0}^\infty$ condition. -/
theorem corollary_2_7_iff (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    [Nontrivial (lpMeas ℝ ℝ m p μ)]
    {φ : X → X} (hφ : IsNormalTransformation μ φ) (hφ_meas : Measurable[m, m] φ)
    (hφ_fnm : IsFinitelyNonMixing μ φ) (hsub : IsSubalgebraAeSurjective m μ φ)
    (hsharp : ∃ M : ℝ≥0, ∀ n : ℕ, Measure.map ((normalInverse μ φ)^[n]) μ ≤ (M : ℝ≥0∞) • μ)
    {u : X → ℝ} (hu : IsBoundedWeightedComp μ p φ u)
    (hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u)
    (hW_loc : ∀ n : ℕ, IsLocallyIntegrableOnSubalgebra (comap_iterate_le hm hφ_meas n) μ
      (iterCondWeight hm μ φ u n)) :
    IsSubspaceTopologicallyMixing (condWeightedCompCLM hm μ p φ u hu) (lpMeas ℝ ℝ m p μ) ↔
      ∀ F : Set X, MeasurableSet[m] F → 0 < μ F → μ F < ⊤ →
        ∃ V : ℕ → Set X,
          (∀ n, MeasurableSet[m] (V n) ∧ V n ⊆ F) ∧
          Tendsto (fun n ↦ μ (F \ V n)) atTop (nhds 0) ∧
          Tendsto (fun n ↦ essSupInvRestrict μ (V n) (iterCondWeight hm μ φ u n))
            atTop (nhds 0) ∧
          Tendsto (fun n ↦ essSupRestrict μ (V n) (fun x ↦
            (rnDerivIterSub hm μ φ n x) ^ (1 / p.toReal) *
              iterCondWeight hm μ φ u n ((normalInverse μ φ)^[n] x)))
            atTop (nhds 0) :=
  ⟨fun hmix _ hF_meas hF_pos hF_fin ↦
    corollary_2_7_mp hm μ p hp_top hφ hφ_meas hφ_fnm hu hu_loc hW_loc hmix hF_meas hF_pos hF_fin,
   fun hcond ↦
    corollary_2_7_mpr hm μ p hp_top hφ hφ_meas hsub hsharp hu hu_loc hcond⟩

end SufficientAndMixing

end Papers.arxiv_2211_07939
