module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Mihai Sîrbu, "Backward
   martingale transport and Fitzpatrick functions in pseudo-Euclidean spaces", arXiv:2209.04664,
   https://arxiv.org/abs/2209.04664, DOI: https://doi.org/10.1214/23-aap1998. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04664.Fitzpatrick
public import TauCeti.Analysis.Convex.Intrinsic

/-!
# Minimal Closed Convex Majorants and Theorem 13 (Appendix A)

Formalization of Appendix A (`\label{sec:basic-prop-fitzp}`, Claims 1–2 and Theorem 13) of Kramkov
and Sîrbu, *Backward martingale transport and Fitzpatrick functions in pseudo-Euclidean spaces*
(`arXiv:2209.04664`):

1. **Minimal closed convex majorants (`IsMinimalClosedConvexMajorant`,
   `exists_minimal_closedConvex_ge_half`, Claim 1)**: every closed convex function
   $g : \mathbb{R}^d \to \mathbb{R} \cup \{+\infty\}$ with
   $g(x) \ge \frac{1}{2} S(x, x)$ dominates a minimal element $h$ in the same class $\Psi$.
2. **Conjugate lower bound for minimal elements (`fenchelConj_ge_half_of_minimal`, Claim 2)**:
   every minimal element $h \in \Psi$ satisfies $h^*(Sx) \ge \frac{1}{2} S(x, x)$ for all
   $x \in \mathbb{R}^d$.
3. **Existence of an $S$-Fitzpatrick minorant (`tfae_forall_finSupp_ge_half_pseudoSq`,
   Theorem 13)**: for $f : \mathbb{R}^d \to \mathbb{R} \cup \{+\infty\}$, Jensen's quadratic
   inequality over finitely supported convex combinations is equivalent to
   $\mathrm{clconv}(f)(x) \ge \frac{1}{2} S(x, x)$ everywhere and to the existence of
   $G \in \mathfrak{M}(S)$ with $f \ge \psi_G$.

## Main declarations

- `Papers.«arxiv-2209.04664».IsMinimalClosedConvexMajorant`,
  `Papers.«arxiv-2209.04664».isMinimalClosedConvexMajorant_def`
- `Papers.«arxiv-2209.04664».exists_minimal_closedConvex_ge_half` (Claim 1)
- `Papers.«arxiv-2209.04664».fenchelConj_ge_half_of_minimal` (Claim 2)
- `Papers.«arxiv-2209.04664».tfae_forall_finSupp_ge_half_pseudoSq` (Theorem 13)

## Source correspondence

Corresponds to `bmt-plan.tex` (`arXiv:2209.04664`), Appendix A
(`\label{claim:1}`, `\label{claim:2}`, `\label{th:13}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2209_04664

/-! ### 1. Minimal elements of $\Psi$ and Claim 1 -/

section Claim1

variable {d : ℕ}

/-- A closed convex majorant $h \in \Psi$ of $\frac{1}{2} S(\cdot, \cdot)$ is *minimal* if no
strictly smaller element of $\Psi$ exists. -/
def IsMinimalClosedConvexMajorant (S : Matrix (Fin d) (Fin d) ℝ)
    (h : EuclideanSpace ℝ (Fin d) → EReal) : Prop :=
  IsClosedConvexMajorant S h ∧
  ∀ g : EuclideanSpace ℝ (Fin d) → EReal, IsClosedConvexMajorant S g → g ≤ h → g = h

theorem isMinimalClosedConvexMajorant_def (S : Matrix (Fin d) (Fin d) ℝ)
    (h : EuclideanSpace ℝ (Fin d) → EReal) :
    IsMinimalClosedConvexMajorant S h =
      (IsClosedConvexMajorant S h ∧
       ∀ g : EuclideanSpace ℝ (Fin d) → EReal, IsClosedConvexMajorant S g → g ≤ h → g = h) :=
  rfl

private lemma summable_half_pow_succ : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) := by
  have h : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  simpa [pow_succ'] using h.mul_left (1 / 2 : ℝ)

private lemma tsum_half_pow_succ : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
  have h : ∑' n : ℕ, (1 / 2 : ℝ) ^ n = 2 := by
    rw [tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  calc ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)
      = (1 / 2 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
          simp_rw [pow_succ', tsum_mul_left]
    _ = 1 := by rw [h]; norm_num

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, EReal.coe_add, ih]

private lemma affineSpan_intrinsicInterior_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Set E} (hA : Convex ℝ A) :
    affineSpan ℝ (intrinsicInterior ℝ A) = affineSpan ℝ A := by
  refine le_antisymm (affineSpan_mono ℝ intrinsicInterior_subset) ?_
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  obtain ⟨x₀, hx₀⟩ := hAne.intrinsicInterior hA
  refine affineSpan_le.mpr fun y hy ↦ ?_
  have hm : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • y ∈ intrinsicInterior ℝ A := by
    have hseg : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • y ∈ openSegment ℝ x₀ y :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    exact hA.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hx₀ (subset_intrinsicClosure hy) hseg
  have hline : AffineMap.lineMap x₀ ((1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • y) (2 : ℝ) ∈
      affineSpan ℝ (intrinsicInterior ℝ A) :=
    AffineMap.lineMap_mem (2 : ℝ) (subset_affineSpan ℝ _ hx₀) (subset_affineSpan ℝ _ hm)
  have hy_eq : AffineMap.lineMap x₀ ((1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • y) (2 : ℝ) = y := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_sub, smul_add, smul_smul, smul_smul]
    norm_num
    module
  rwa [hy_eq] at hline

private lemma closure_intrinsicInterior_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Set E} (hA : Convex ℝ A) :
    closure (intrinsicInterior ℝ A) = closure A := by
  refine subset_antisymm (closure_mono intrinsicInterior_subset)
    (closure_minimal (fun y hy ↦ ?_) isClosed_closure)
  have hAne : A.Nonempty := ⟨y, hy⟩
  obtain ⟨x₀, hx₀⟩ := hAne.intrinsicInterior hA
  have hcont : Continuous fun t : ℝ ↦ (1 - t) • y + t • x₀ := by fun_prop
  have htend : Tendsto (fun t : ℝ ↦ (1 - t) • y + t • x₀) (𝓝[>] (0 : ℝ))
      (𝓝 ((1 - (0 : ℝ)) • y + (0 : ℝ) • x₀)) :=
    hcont.continuousWithinAt
  simp only [sub_zero, one_smul, zero_smul, add_zero] at htend
  refine mem_closure_of_tendsto htend (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) ?_)
  intro t ht
  have hseg : (1 - t) • y + t • x₀ ∈ openSegment ℝ x₀ y :=
    ⟨t, 1 - t, ht.1, sub_pos.mpr ht.2, add_sub_cancel t 1, add_comm _ _⟩
  exact hA.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
    hx₀ (subset_intrinsicClosure hy) hseg

private lemma ri_ri_eq_ri {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Set E} (hA : Convex ℝ A) :
    intrinsicInterior ℝ (intrinsicInterior ℝ A) = intrinsicInterior ℝ A := by
  refine subset_antisymm
    (TauCeti.intrinsicInterior_mono_of_affineSpan_eq intrinsicInterior_subset
      (affineSpan_intrinsicInterior_eq hA)) ?_
  rintro x ⟨y, hy, rfl⟩
  have hspan : affineSpan ℝ (intrinsicInterior ℝ A) = affineSpan ℝ A :=
    affineSpan_intrinsicInterior_eq hA
  let y' : affineSpan ℝ (intrinsicInterior ℝ A) := ⟨(y : E), hspan.symm ▸ y.2⟩
  refine ⟨y', ?_, rfl⟩
  let U : Set (affineSpan ℝ (intrinsicInterior ℝ A)) :=
    {z | (⟨(z : E), hspan ▸ z.2⟩ : affineSpan ℝ A) ∈
      interior ((↑) ⁻¹' A : Set (affineSpan ℝ A))}
  have hU_open : IsOpen U :=
    isOpen_interior.preimage (Continuous.subtype_mk continuous_subtype_val _)
  have hU_sub : U ⊆ ((↑) ⁻¹' intrinsicInterior ℝ A : Set (affineSpan ℝ (intrinsicInterior ℝ A))) :=
    fun z hz ↦ ⟨⟨(z : E), hspan ▸ z.2⟩, hz, rfl⟩
  exact interior_maximal hU_sub hU_open hy

/-- Lower semicontinuous hull of the pointwise infimum of a decreasing sequence in $\Psi$ remains in
$\Psi$ and bounds every term of the sequence from below. -/
private lemma exists_lscConvex_inf_of_antitone {S : Matrix (Fin d) (Fin d) ℝ}
    {hseq : ℕ → EuclideanSpace ℝ (Fin d) → EReal}
    (hmem : ∀ n, IsClosedConvexMajorant S (hseq n)) (hant : Antitone hseq) :
    ∃ h : EuclideanSpace ℝ (Fin d) → EReal,
      IsClosedConvexMajorant S h ∧ ∀ n, h ≤ hseq n := by
  let hinf : EuclideanSpace ℝ (Fin d) → EReal := fun x ↦ ⨅ n, hseq n x
  have hinf_le : ∀ n, hinf ≤ hseq n := fun n x ↦ iInf_le (fun m ↦ hseq m x) n
  have hinf_ge : ∀ x, (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) ≤ hinf x := fun x ↦
    le_iInf fun n ↦ (hmem n).2.2.2 x
  have hinf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | hinf p.1 ≤ p.2} := by
    rintro ⟨x₁, r₁⟩ hr₁ ⟨x₂, r₂⟩ hr₂ a b ha hb hab
    change hinf (a • x₁ + b • x₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hr₂
    rcases hb.eq_or_lt with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simpa using hr₁
    have hlt_eps : ∀ ε : ℝ, 0 < ε →
        hinf (a • x₁ + b • x₂) ≤ ((a * r₁ + b * r₂ + ε : ℝ) : EReal) := by
      intro ε hε
      have h1 : hinf x₁ < ((r₁ + ε : ℝ) : EReal) :=
        lt_of_le_of_lt hr₁ (EReal.coe_lt_coe_iff.mpr (by linarith))
      have h2 : hinf x₂ < ((r₂ + ε : ℝ) : EReal) :=
        lt_of_le_of_lt hr₂ (EReal.coe_lt_coe_iff.mpr (by linarith))
      obtain ⟨n₁, hn₁⟩ := iInf_lt_iff.mp h1
      obtain ⟨n₂, hn₂⟩ := iInf_lt_iff.mp h2
      let N := max n₁ n₂
      have hN1 : (x₁, r₁ + ε) ∈ {p : EuclideanSpace ℝ (Fin d) × ℝ | hseq N p.1 ≤ p.2} :=
        (hant (le_max_left n₁ n₂) x₁).trans hn₁.le
      have hN2 : (x₂, r₂ + ε) ∈ {p : EuclideanSpace ℝ (Fin d) × ℝ | hseq N p.1 ≤ p.2} :=
        (hant (le_max_right n₁ n₂) x₂).trans hn₂.le
      have hc := (hmem N).1 hN1 hN2 ha hb hab
      change hseq N (a • x₁ + b • x₂) ≤ ((a * (r₁ + ε) + b * (r₂ + ε) : ℝ) : EReal) at hc
      refine (hinf_le N (a • x₁ + b • x₂)).trans (hc.trans (EReal.coe_le_coe_iff.mpr ?_))
      have hsum : a * ε + b * ε = ε := by linear_combination ε * hab
      linarith
    induction hval : hinf (a • x₁ + b • x₂) with
    | bot => exact bot_le
    | top =>
      have h1 := hlt_eps 1 one_pos
      rw [hval] at h1
      exact absurd (top_le_iff.mp h1) (EReal.coe_ne_top _)
    | coe s =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h1 := hlt_eps ε hε
      rw [hval, EReal.coe_le_coe_iff] at h1
      exact h1
  let h : EuclideanSpace ℝ (Fin d) → EReal := ConvexAnalysis.lscHull hinf
  have hquad_cont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * pseudoSq S x :=
    continuous_const.mul (continuous_pseudoSq S)
  have h_ge : ∀ x, (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) ≤ h x :=
    ConvexAnalysis.le_lscHull (continuous_coe_real_ereal.comp hquad_cont).lowerSemicontinuous
      hinf_ge
  have h_bot : ∀ x, h x ≠ ⊥ := fun x hb ↦
    EReal.coe_ne_bot _ (le_bot_iff.mp (hb ▸ h_ge x))
  refine ⟨h, ⟨ConvexAnalysis.convex_epigraph_lscHull hinf_conv,
    ConvexAnalysis.lowerSemicontinuous_lscHull hinf,
    h_bot, h_ge⟩, fun n ↦ (ConvexAnalysis.lscHull_le hinf).trans (hinf_le n)⟩

/-- Greedy halving sequence in a down-closed family `Ψ(g₀)` for a bounded superadditive
discrepancy `w : F → F → ℝ` with `0 ≤ w h₁ h₂ ≤ 1` whenever `h₂ ≤ h₁ ≤ g₀`. -/
private lemma exists_greedy_zero_discrepancy {S : Matrix (Fin d) (Fin d) ℝ}
    {g₀ : EuclideanSpace ℝ (Fin d) → EReal} (hg₀ : IsClosedConvexMajorant S g₀)
    (w : (EuclideanSpace ℝ (Fin d) → EReal) → (EuclideanSpace ℝ (Fin d) → EReal) → ℝ)
    (hw_nonneg : ∀ h₁ h₂, IsClosedConvexMajorant S h₁ → IsClosedConvexMajorant S h₂ →
      h₁ ≤ g₀ → h₂ ≤ h₁ → 0 ≤ w h₁ h₂)
    (hw_le_one : ∀ h₁ h₂, IsClosedConvexMajorant S h₁ → IsClosedConvexMajorant S h₂ →
      h₁ ≤ g₀ → h₂ ≤ h₁ → w h₁ h₂ ≤ 1)
    (hw_super : ∀ h₁ h₂ h₃, IsClosedConvexMajorant S h₁ → IsClosedConvexMajorant S h₂ →
      IsClosedConvexMajorant S h₃ → h₁ ≤ g₀ → h₃ ≤ h₂ → h₂ ≤ h₁ →
      w h₁ h₂ + w h₂ h₃ ≤ w h₁ h₃) :
    ∃ g : EuclideanSpace ℝ (Fin d) → EReal,
      IsClosedConvexMajorant S g ∧ g ≤ g₀ ∧
      ∀ h : EuclideanSpace ℝ (Fin d) → EReal,
        IsClosedConvexMajorant S h → h ≤ g → w g h = 0 := by
  let α : (EuclideanSpace ℝ (Fin d) → EReal) → ℝ := fun h ↦
    ⨆ h' : {h' // IsClosedConvexMajorant S h' ∧ h' ≤ h}, w h h'.1
  have hnonempty : ∀ h, IsClosedConvexMajorant S h →
      Nonempty {h' // IsClosedConvexMajorant S h' ∧ h' ≤ h} := fun h hh ↦ ⟨⟨h, hh, le_rfl⟩⟩
  have hα_bdd : ∀ h, IsClosedConvexMajorant S h → h ≤ g₀ →
      BddAbove (range fun h' : {h' // IsClosedConvexMajorant S h' ∧ h' ≤ h} ↦ w h h'.1) := by
    intro h hh hle₀
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨h', hh', hle⟩, rfl⟩
    exact hw_le_one h h' hh hh' hle₀ hle
  have hα_nonneg : ∀ h, IsClosedConvexMajorant S h → h ≤ g₀ → 0 ≤ α h := by
    intro h hh hle₀
    let selfSub : {h' // IsClosedConvexMajorant S h' ∧ h' ≤ h} := ⟨h, hh, le_rfl⟩
    exact (hw_nonneg h h hh hh hle₀ le_rfl).trans (le_ciSup (hα_bdd h hh hle₀) selfSub)
  have hstep : ∀ (s : {h // IsClosedConvexMajorant S h ∧ h ≤ g₀}),
      ∃ h', IsClosedConvexMajorant S h' ∧ h' ≤ s.1 ∧ α s.1 / 2 ≤ w s.1 h' := by
    intro ⟨h, hh, hle₀⟩
    have : Nonempty {h' // IsClosedConvexMajorant S h' ∧ h' ≤ h} := hnonempty h hh
    by_cases h0 : α h = 0
    · exact ⟨h, hh, le_rfl, by rw [h0, zero_div]; exact hw_nonneg h h hh hh hle₀ le_rfl⟩
    · have hpos : 0 < α h := lt_of_le_of_ne (hα_nonneg h hh hle₀) (Ne.symm h0)
      have hlt : α h / 2 < α h := half_lt_self hpos
      rw [lt_ciSup_iff (hα_bdd h hh hle₀)] at hlt
      obtain ⟨⟨h', hh', hle⟩, hw⟩ := hlt
      exact ⟨h', hh', hle, hw.le⟩
  let step : {h // IsClosedConvexMajorant S h ∧ h ≤ g₀} →
      {h // IsClosedConvexMajorant S h ∧ h ≤ g₀} :=
    fun s ↦ ⟨Classical.choose (hstep s),
      (Classical.choose_spec (hstep s)).1,
      (Classical.choose_spec (hstep s)).2.1.trans s.2.2⟩
  let seq : ℕ → {h // IsClosedConvexMajorant S h ∧ h ≤ g₀} :=
    Nat.rec ⟨g₀, hg₀, le_rfl⟩ (fun _ s ↦ step s)
  have hseq_le : ∀ n, (seq (n + 1)).1 ≤ (seq n).1 := fun n ↦
    (Classical.choose_spec (hstep (seq n))).2.1
  have hseq_w : ∀ n, α (seq n).1 / 2 ≤ w (seq n).1 (seq (n + 1)).1 := fun n ↦
    (Classical.choose_spec (hstep (seq n))).2.2
  have hant : Antitone fun n ↦ (seq n).1 := antitone_nat_of_succ_le hseq_le
  have hα_decay : ∀ n, α (seq (n + 1)).1 ≤ α (seq n).1 / 2 := by
    intro n
    have : Nonempty {h' // IsClosedConvexMajorant S h' ∧ h' ≤ (seq (n + 1)).1} :=
      hnonempty (seq (n + 1)).1 (seq (n + 1)).2.1
    refine ciSup_le fun ⟨h', hh', hle⟩ ↦ ?_
    set fn := (seq n).1
    set fn1 := (seq (n + 1)).1
    have hsup_tri : w fn fn1 + w fn1 h' ≤ w fn h' :=
      hw_super fn fn1 h' (seq n).2.1 (seq (n + 1)).2.1 hh' (seq n).2.2 hle (hseq_le n)
    have hle_α : w fn h' ≤ α fn :=
      le_ciSup (hα_bdd fn (seq n).2.1 (seq n).2.2) ⟨h', hh', hle.trans (hseq_le n)⟩
    have hw_n : α fn / 2 ≤ w fn fn1 := hseq_w n
    change w fn1 h' ≤ α fn / 2
    linarith
  have hα_geom : ∀ n, α (seq n).1 ≤ (1 / 2 : ℝ) ^ n * α g₀ := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ k ih =>
      calc α (seq (k + 1)).1
          ≤ α (seq k).1 / 2 := hα_decay k
        _ ≤ ((1 / 2 : ℝ) ^ k * α g₀) / 2 := by linarith
        _ = (1 / 2 : ℝ) ^ (k + 1) * α g₀ := by ring
  obtain ⟨g, hg_mem, hg_le⟩ := exists_lscConvex_inf_of_antitone (fun n ↦ (seq n).2.1) hant
  have hg_le_g₀ : g ≤ g₀ := hg_le 0
  have hα_g_zero : α g = 0 := by
    have : Nonempty {h' // IsClosedConvexMajorant S h' ∧ h' ≤ g} := hnonempty g hg_mem
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (hα_nonneg g hg_mem hg_le_g₀)
    rw [zero_add]
    have ht : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * α g₀) atTop (𝓝 (0 * α g₀)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
    rw [zero_mul] at ht
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht ε hε
    have hN' := hN N le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (by positivity) (hα_nonneg g₀ hg₀ le_rfl))] at hN'
    have hmono : α g ≤ α (seq N).1 := by
      refine ciSup_le fun ⟨h', hh', hle⟩ ↦ ?_
      set fN := (seq N).1
      have hsup_tri : w fN g + w g h' ≤ w fN h' :=
        hw_super fN g h' (seq N).2.1 hg_mem hh' (seq N).2.2 hle (hg_le N)
      have hw_nonneg' : 0 ≤ w fN g :=
        hw_nonneg fN g (seq N).2.1 hg_mem (seq N).2.2 (hg_le N)
      have hle_N : w fN h' ≤ α fN :=
        le_ciSup (hα_bdd fN (seq N).2.1 (seq N).2.2) ⟨h', hh', hle.trans (hg_le N)⟩
      change w g h' ≤ α fN
      linarith
    exact hmono.trans ((hα_geom N).trans hN'.le)
  refine ⟨g, hg_mem, hg_le_g₀, fun h hh hle ↦ ?_⟩
  refine le_antisymm ?_ (hw_nonneg g h hg_mem hh hg_le_g₀ hle)
  rw [← hα_g_zero]
  exact le_ciSup (hα_bdd g hg_mem hg_le_g₀) ⟨h, hh, hle⟩

/-- **Claim 1 (`\label{claim:1}`)**: For every $S \in \mathcal{S}^d_m$ and every closed convex
function $g_0 : \mathbb{R}^d \to \mathbb{R} \cup \{+\infty\}$ with
$g_0(x) \ge \frac{1}{2} S(x, x)$ everywhere, there exists a minimal closed convex majorant
$h \le g_0$. -/
theorem exists_minimal_closedConvex_ge_half {S : Matrix (Fin d) (Fin d) ℝ}
    {g₀ : EuclideanSpace ℝ (Fin d) → EReal} (hg₀ : IsClosedConvexMajorant S g₀) :
    ∃ h : EuclideanSpace ℝ (Fin d) → EReal,
      IsMinimalClosedConvexMajorant S h ∧ h ≤ g₀ := by
  classical
  -- Step 0: Check whether any element of `Ψ(g₀)` has a nonempty effective domain
  by_cases hex_dom : ∃ g₁ : EuclideanSpace ℝ (Fin d) → EReal,
      IsClosedConvexMajorant S g₁ ∧ g₁ ≤ g₀ ∧ {x | g₁ x ≠ ⊤}.Nonempty
  swap
  · push Not at hex_dom
    refine ⟨g₀, ⟨hg₀, fun h hh hle ↦ ?_⟩, le_rfl⟩
    ext x
    have h1 : h x = ⊤ := by
      by_contra hne
      have hmem : x ∈ ({x | h x ≠ ⊤} : Set _) := hne
      rw [hex_dom h hh hle] at hmem
      exact hmem
    have h2 : g₀ x = ⊤ := by
      by_contra hne
      have hmem : x ∈ ({x | g₀ x ≠ ⊤} : Set _) := hne
      rw [hex_dom g₀ hg₀ le_rfl] at hmem
      exact hmem
    rw [h1, h2]
  obtain ⟨g₁, hg₁, hg₁_le, hg₁_ne⟩ := hex_dom
  -- Step 1: Maximize the dimension of `affineSpan ℝ {x | h x ≠ ⊤}` over `Ψ(g₁)`
  let dimSet : Set ℕ :=
    {k | ∃ h, IsClosedConvexMajorant S h ∧ h ≤ g₁ ∧
      Module.finrank ℝ (affineSpan ℝ {x | h x ≠ ⊤}).direction = k}
  have hdim_ne : dimSet.Nonempty := ⟨_, g₁, hg₁, le_rfl, rfl⟩
  have hdim_bdd : BddAbove dimSet := by
    refine ⟨Module.finrank ℝ (EuclideanSpace ℝ (Fin d)), ?_⟩
    rintro k ⟨h, _, _, rfl⟩
    exact Submodule.finrank_le _
  let kMax := sSup dimSet
  have hkMax_mem : kMax ∈ dimSet := Nat.sSup_mem hdim_ne hdim_bdd
  obtain ⟨g₂, hg₂, hg₂_le, hg₂_dim⟩ := hkMax_mem
  let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := affineSpan ℝ {x | g₂ x ≠ ⊤}
  have hg₂_ne : {x | g₂ x ≠ ⊤}.Nonempty := by
    obtain ⟨x, hx⟩ := hg₁_ne
    exact ⟨x, fun htop ↦ hx (top_le_iff.mp (htop ▸ hg₂_le x))⟩
  have hL_stable : ∀ h, IsClosedConvexMajorant S h → h ≤ g₂ →
      affineSpan ℝ {x | h x ≠ ⊤} = L := by
    intro h hh hle
    have hdom_sub : {x | g₂ x ≠ ⊤} ⊆ {x | h x ≠ ⊤} := fun x hx htop ↦
      hx (top_le_iff.mp (htop ▸ hle x))
    have hspan_le : L ≤ affineSpan ℝ {x | h x ≠ ⊤} := affineSpan_mono ℝ hdom_sub
    have hdir_le : L.direction ≤ (affineSpan ℝ {x | h x ≠ ⊤}).direction :=
      AffineSubspace.direction_le hspan_le
    have hfin_le : Module.finrank ℝ (affineSpan ℝ {x | h x ≠ ⊤}).direction ≤ kMax :=
      le_csSup hdim_bdd ⟨h, hh, hle.trans hg₂_le, rfl⟩
    have hfin_ge : Module.finrank ℝ L.direction ≤
        Module.finrank ℝ (affineSpan ℝ {x | h x ≠ ⊤}).direction :=
      Submodule.finrank_mono hdir_le
    have hdir_eq : L.direction = (affineSpan ℝ {x | h x ≠ ⊤}).direction :=
      Submodule.eq_of_le_of_finrank_eq hdir_le (by linarith [hg₂_dim])
    obtain ⟨x₀, hx₀⟩ := hg₂_ne
    exact AffineSubspace.ext_of_direction_eq hdir_eq.symm
      ⟨x₀, subset_affineSpan ℝ _ (hdom_sub hx₀), subset_affineSpan ℝ _ hx₀⟩
  -- Step 2: Stabilize the relative interior of the effective domain via a dense sequence in `L`
  have : Nonempty L := ⟨⟨hg₂_ne.some, subset_affineSpan ℝ _ hg₂_ne.some_mem⟩⟩
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq L
  let wDom : (EuclideanSpace ℝ (Fin d) → EReal) → (EuclideanSpace ℝ (Fin d) → EReal) → ℝ :=
    fun h₁ h₂ ↦ ∑' n : ℕ,
      if (q n : EuclideanSpace ℝ (Fin d)) ∈ {x | h₂ x ≠ ⊤} \ {x | h₁ x ≠ ⊤}
      then (1 / 2 : ℝ) ^ (n + 1) else 0
  have hwDom_summable : ∀ (h₁ h₂ : EuclideanSpace ℝ (Fin d) → EReal), Summable fun n : ℕ ↦
      if (q n : EuclideanSpace ℝ (Fin d)) ∈ {x | h₂ x ≠ ⊤} \ {x | h₁ x ≠ ⊤}
      then (1 / 2 : ℝ) ^ (n + 1) else 0 := by
    intro h₁ h₂
    exact Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
      (fun n ↦ by split_ifs <;> simp) summable_half_pow_succ
  have hwDom_le_one : ∀ h₁ h₂, wDom h₁ h₂ ≤ 1 := by
    intro h₁ h₂
    rw [← tsum_half_pow_succ]
    exact (hwDom_summable h₁ h₂).tsum_le_tsum (fun n ↦ by split_ifs <;> simp) summable_half_pow_succ
  obtain ⟨g₃, hg₃, hg₃_le, hg₃_dom⟩ := exists_greedy_zero_discrepancy hg₂ wDom
    (fun h₁ h₂ _ _ _ _ ↦ tsum_nonneg fun n ↦ by split_ifs <;> positivity)
    (fun h₁ h₂ _ _ _ _ ↦ hwDom_le_one h₁ h₂)
    (fun h₁ h₂ h₃ _ _ _ _ h32 h21 ↦ by
      rw [← (hwDom_summable h₁ h₂).tsum_add (hwDom_summable h₂ h₃)]
      refine ((hwDom_summable h₁ h₂).add (hwDom_summable h₂ h₃)).tsum_le_tsum (fun n ↦ ?_)
        (hwDom_summable h₁ h₃)
      have hsub12 : {x | h₁ x ≠ ⊤} ⊆ {x | h₂ x ≠ ⊤} := fun x hx ht ↦
        hx (top_le_iff.mp (ht ▸ h21 x))
      have hsub23 : {x | h₂ x ≠ ⊤} ⊆ {x | h₃ x ≠ ⊤} := fun x hx ht ↦
        hx (top_le_iff.mp (ht ▸ h32 x))
      by_cases h1 : (q n : EuclideanSpace ℝ (Fin d)) ∈ {x | h₁ x ≠ ⊤}
      · simp [h1, hsub12 h1, hsub23 (hsub12 h1)]
      · by_cases h2 : (q n : EuclideanSpace ℝ (Fin d)) ∈ {x | h₂ x ≠ ⊤}
        · simp [h1, h2, hsub23 h2]
        · by_cases h3 : (q n : EuclideanSpace ℝ (Fin d)) ∈ {x | h₃ x ≠ ⊤}
          · simp [h1, h2, h3]
          · simp [h1, h2, h3])
  let D : Set (EuclideanSpace ℝ (Fin d)) := intrinsicInterior ℝ {x | g₃ x ≠ ⊤}
  have hg₃_dom_conv : Convex ℝ {x | g₃ x ≠ ⊤} := TauCeti.convex_setOf_ne_top hg₃.1
  have hg₃_ne : {x | g₃ x ≠ ⊤}.Nonempty := by
    obtain ⟨x, hx⟩ := hg₂_ne
    exact ⟨x, fun ht ↦ hx (top_le_iff.mp (ht ▸ hg₃_le x))⟩
  have hD_ne : D.Nonempty := hg₃_ne.intrinsicInterior hg₃_dom_conv
  have hD_stable : ∀ h, IsClosedConvexMajorant S h → h ≤ g₃ →
      intrinsicInterior ℝ {x | h x ≠ ⊤} = D := by
    intro h hh hle
    have hdom_sub : {x | g₃ x ≠ ⊤} ⊆ {x | h x ≠ ⊤} := fun x hx ht ↦
      hx (top_le_iff.mp (ht ▸ hle x))
    have hspan_h : affineSpan ℝ {x | h x ≠ ⊤} = L := hL_stable h hh (hle.trans hg₃_le)
    have hspan_g₃ : affineSpan ℝ {x | g₃ x ≠ ⊤} = L := hL_stable g₃ hg₃ hg₃_le
    have hD_sub : D ⊆ intrinsicInterior ℝ {x | h x ≠ ⊤} :=
      TauCeti.intrinsicInterior_mono_of_affineSpan_eq hdom_sub (hspan_g₃.trans hspan_h.symm)
    have hri_sub_cl : intrinsicInterior ℝ {x | h x ≠ ⊤} ⊆ closure {x | g₃ x ≠ ⊤} := by
      intro y hy
      by_contra hy_ncl
      obtain ⟨yL, hyL_int, hyL_eq⟩ := mem_intrinsicInterior.mp hy
      have hy_in_L : y ∈ L := by
        rw [← hspan_h, ← hyL_eq]
        exact yL.2
      let ySub : L := ⟨y, hy_in_L⟩
      let U : Set L := ((↑) ⁻¹' intrinsicInterior ℝ {x | h x ≠ ⊤}) ∩
        ((↑) ⁻¹' (closure {x | g₃ x ≠ ⊤})ᶜ)
      have hU_open : IsOpen U := by
        refine IsOpen.inter ?_ (isClosed_closure.isOpen_compl.preimage continuous_subtype_val)
        have heq_set : ((↑) ⁻¹' intrinsicInterior ℝ {x | h x ≠ ⊤} : Set L) =
            {z : L | (⟨(z : EuclideanSpace ℝ (Fin d)), hspan_h.symm ▸ z.2⟩ :
              affineSpan ℝ {x | h x ≠ ⊤}) ∈
              interior ((↑) ⁻¹' {x | h x ≠ ⊤} : Set (affineSpan ℝ {x | h x ≠ ⊤}))} := by
          ext z
          simp only [mem_preimage, mem_intrinsicInterior, mem_ofPred_eq]
          constructor
          · rintro ⟨w, hw, hweq⟩
            have hw_eq : (⟨(z : EuclideanSpace ℝ (Fin d)), hspan_h.symm ▸ z.2⟩ :
                affineSpan ℝ {x | h x ≠ ⊤}) = w := Subtype.ext hweq.symm
            rwa [hw_eq]
          · intro hz
            exact ⟨_, hz, rfl⟩
        rw [heq_set]
        exact isOpen_interior.preimage (Continuous.subtype_mk continuous_subtype_val _)
      have hySub_mem : ySub ∈ U := ⟨hy, hy_ncl⟩
      obtain ⟨n, hqn⟩ := hq_dense.exists_mem_open hU_open ⟨ySub, hySub_mem⟩
      have hw0 := hg₃_dom h hh hle
      have hterm_le : (if (q n : EuclideanSpace ℝ (Fin d)) ∈ {x | h x ≠ ⊤} \ {x | g₃ x ≠ ⊤}
          then (1 / 2 : ℝ) ^ (n + 1) else 0) ≤ 0 := by
        have hle_tsum := (hwDom_summable g₃ h).le_tsum n (fun k _ ↦ by split_ifs <;> positivity)
        exact hle_tsum.trans hw0.le
      have hnot_diff : (q n : EuclideanSpace ℝ (Fin d)) ∉ {x | h x ≠ ⊤} \ {x | g₃ x ≠ ⊤} := by
        intro hmem
        simp [hmem] at hterm_le
        linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (n + 1)]
      exact hnot_diff ⟨intrinsicInterior_subset hqn.1, fun hmem ↦ hqn.2 (subset_closure hmem)⟩
    have hri_cl_eq : intrinsicInterior ℝ (closure {x | g₃ x ≠ ⊤}) = D := by
      have heq := ConvexAnalysis.intrinsicInterior_closure_eq_intrinsicInterior_convexHull
        (F := {x | g₃ x ≠ ⊤}) hg₃_dom_conv.closure
      rwa [hg₃_dom_conv.convexHull_eq] at heq
    refine subset_antisymm ?_ hD_sub
    rw [← hri_cl_eq]
    have hspan_cl : affineSpan ℝ (closure {x | g₃ x ≠ ⊤}) = affineSpan ℝ {x | h x ≠ ⊤} := by
      rw [hspan_h, ← hspan_g₃]
      refine le_antisymm (affineSpan_le.mpr (closure_minimal (subset_affineSpan ℝ _)
        (affineSpan ℝ {x | g₃ x ≠ ⊤}).isClosed_of_finiteDimensional))
        (affineSpan_mono ℝ subset_closure)
    rw [← ri_ri_eq_ri (TauCeti.convex_setOf_ne_top hh.1)]
    exact TauCeti.intrinsicInterior_mono_of_affineSpan_eq hri_sub_cl (by
      rw [affineSpan_intrinsicInterior_eq (TauCeti.convex_setOf_ne_top hh.1), hspan_cl])
  -- Step 3: Stabilize values on a countable dense subset of `D`
  have : Nonempty D := hD_ne.to_subtype
  obtain ⟨p, hp_dense⟩ := TopologicalSpace.exists_dense_seq D
  let scale : ℕ → ℝ := fun n ↦
    max 1 ((g₃ (p n)).toReal - (1 / 2 : ℝ) * pseudoSq S (p n))
  have hscale_pos : ∀ n, 0 < scale n := fun n ↦
    lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hp_fin_g₃ : ∀ n, g₃ (p n) ≠ ⊤ := fun n ↦ intrinsicInterior_subset (p n).2
  have hp_bound : ∀ (h : EuclideanSpace ℝ (Fin d) → EReal),
      IsClosedConvexMajorant S h → h ≤ g₃ → ∀ n,
      (1 / 2 : ℝ) * pseudoSq S (p n) ≤ (h (p n)).toReal ∧
        (h (p n)).toReal ≤ (g₃ (p n)).toReal := by
    intro h hh hle n
    refine ⟨?_, EReal.toReal_le_toReal (hle (p n)) (hh.2.2.1 (p n)) (hp_fin_g₃ n)⟩
    have h1 := hh.2.2.2 (p n)
    have hp_fin_h : h (p n) ≠ ⊤ := ne_top_of_le_ne_top (hp_fin_g₃ n) (hle (p n))
    rw [← EReal.coe_toReal hp_fin_h (hh.2.2.1 (p n)), EReal.coe_le_coe_iff] at h1
    exact h1
  let wVal : (EuclideanSpace ℝ (Fin d) → EReal) → (EuclideanSpace ℝ (Fin d) → EReal) → ℝ :=
    fun h₁ h₂ ↦ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) *
      (((h₁ (p n)).toReal - (h₂ (p n)).toReal) / scale n)
  have hwVal_term_bounds : ∀ h₁ h₂,
      IsClosedConvexMajorant S h₁ → IsClosedConvexMajorant S h₂ →
      h₁ ≤ g₃ → h₂ ≤ h₁ → ∀ n,
      0 ≤ ((h₁ (p n)).toReal - (h₂ (p n)).toReal) / scale n ∧
        ((h₁ (p n)).toReal - (h₂ (p n)).toReal) / scale n ≤ 1 := by
    intro h₁ h₂ hh₁ hh₂ hle₁ h21 n
    have hb₁ := hp_bound h₁ hh₁ hle₁ n
    have hb₂ := hp_bound h₂ hh₂ (h21.trans hle₁) n
    have hle_real : (h₂ (p n)).toReal ≤ (h₁ (p n)).toReal :=
      EReal.toReal_le_toReal (h21 (p n)) (hh₂.2.2.1 (p n))
        (ne_top_of_le_ne_top (hp_fin_g₃ n) (hle₁ (p n)))
    refine ⟨div_nonneg (sub_nonneg.mpr hle_real) (hscale_pos n).le, ?_⟩
    rw [div_le_one (hscale_pos n)]
    exact (sub_le_sub hb₁.2 hb₂.1).trans (le_max_right 1 _)
  have hwVal_summable : ∀ h₁ h₂,
      IsClosedConvexMajorant S h₁ → IsClosedConvexMajorant S h₂ →
      h₁ ≤ g₃ → h₂ ≤ h₁ →
      Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) *
        (((h₁ (p n)).toReal - (h₂ (p n)).toReal) / scale n) := by
    intro h₁ h₂ hh₁ hh₂ hle₁ h21
    exact Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (by positivity) (hwVal_term_bounds h₁ h₂ hh₁ hh₂ hle₁ h21 n).1)
      (fun n ↦ mul_le_of_le_one_right (by positivity)
        (hwVal_term_bounds h₁ h₂ hh₁ hh₂ hle₁ h21 n).2)
      summable_half_pow_succ
  obtain ⟨g₄, hg₄, hg₄_le, hg₄_val⟩ := exists_greedy_zero_discrepancy hg₃ wVal
    (fun h₁ h₂ hh₁ hh₂ hle₁ h21 ↦
      tsum_nonneg fun n ↦
        mul_nonneg (by positivity) (hwVal_term_bounds h₁ h₂ hh₁ hh₂ hle₁ h21 n).1)
    (fun h₁ h₂ hh₁ hh₂ hle₁ h21 ↦ by
      rw [← tsum_half_pow_succ]
      exact (hwVal_summable h₁ h₂ hh₁ hh₂ hle₁ h21).tsum_le_tsum
        (fun n ↦ mul_le_of_le_one_right (by positivity)
          (hwVal_term_bounds h₁ h₂ hh₁ hh₂ hle₁ h21 n).2)
        summable_half_pow_succ)
    (fun h₁ h₂ h₃ hh₁ hh₂ hh₃ hle₁ h32 h21 ↦ by
      have hs12 := hwVal_summable h₁ h₂ hh₁ hh₂ hle₁ h21
      have hs23 := hwVal_summable h₂ h₃ hh₂ hh₃ (h21.trans hle₁) h32
      have hs13 := hwVal_summable h₁ h₃ hh₁ hh₃ hle₁ (h32.trans h21)
      rw [← hs12.tsum_add hs23]
      refine le_of_eq (tsum_congr fun n ↦ ?_)
      ring)
  -- Conclude minimality of `g₄` by dense agreement on `closure D` and `⊤` outside `closure D`
  refine ⟨g₄, ⟨hg₄, fun h hh hle ↦ ?_⟩, hg₄_le.trans (hg₃_le.trans (hg₂_le.trans hg₁_le))⟩
  have hD_g₄ : intrinsicInterior ℝ {x | g₄ x ≠ ⊤} = D := hD_stable g₄ hg₄ hg₄_le
  have hD_h : intrinsicInterior ℝ {x | h x ≠ ⊤} = D := hD_stable h hh (hle.trans hg₄_le)
  have hp_eq : ∀ n : ℕ, h (p n) = g₄ (p n) := by
    intro n
    have hfin_g₄ : g₄ (p n) ≠ ⊤ := by
      have hp' : (p n : EuclideanSpace ℝ (Fin d)) ∈ intrinsicInterior ℝ {x | g₄ x ≠ ⊤} := by
        rw [hD_g₄]
        exact (p n).2
      exact intrinsicInterior_subset hp'
    have hfin_h : h (p n) ≠ ⊤ := by
      have hp' : (p n : EuclideanSpace ℝ (Fin d)) ∈ intrinsicInterior ℝ {x | h x ≠ ⊤} := by
        rw [hD_h]
        exact (p n).2
      exact intrinsicInterior_subset hp'
    have hw0 := hg₄_val h hh hle
    have hb := hwVal_term_bounds g₄ h hg₄ hh hg₄_le hle n
    have hsum_w := hwVal_summable g₄ h hg₄ hh hg₄_le hle
    have hterm_nonneg : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) *
        (((g₄ (p n)).toReal - (h (p n)).toReal) / scale n) :=
      mul_nonneg (by positivity) hb.1
    have hterm0 : (1 / 2 : ℝ) ^ (n + 1) *
        (((g₄ (p n)).toReal - (h (p n)).toReal) / scale n) = 0 :=
      le_antisymm ((hsum_w.le_tsum n fun k _ ↦ mul_nonneg (by positivity)
        (hwVal_term_bounds g₄ h hg₄ hh hg₄_le hle k).1).trans hw0.le) hterm_nonneg
    have hdiv0 : ((g₄ (p n)).toReal - (h (p n)).toReal) / scale n = 0 :=
      (mul_eq_zero.mp hterm0).resolve_left (by positivity)
    have hdiff0 : (g₄ (p n)).toReal - (h (p n)).toReal = 0 :=
      (div_eq_zero_iff.mp hdiv0).resolve_right (hscale_pos n).ne'
    have hreal_eq : (h (p n)).toReal = (g₄ (p n)).toReal := by linarith
    rw [← EReal.coe_toReal hfin_h (hh.2.2.1 (p n)),
      ← EReal.coe_toReal hfin_g₄ (hg₄.2.2.1 (p n)), hreal_eq]
  let F : Set (EuclideanSpace ℝ (Fin d)) :=
    range fun n : ℕ ↦ (p n : EuclideanSpace ℝ (Fin d))
  have hcl_F : closure F = closure D := by
    have hF_eq : F = ((↑) : D → EuclideanSpace ℝ (Fin d)) '' range p := by
      ext x
      simp [F]
    have hD_sub : D ⊆ closure F := by
      rw [hF_eq]
      have h1 := image_closure_subset_closure_image (f := ((↑) : D → EuclideanSpace ℝ (Fin d)))
        continuous_subtype_val (s := range p)
      rw [hp_dense.closure_eq, image_univ, Subtype.range_coe] at h1
      exact h1
    exact subset_antisymm (closure_mono fun _ ⟨n, hn⟩ ↦ hn ▸ (p n).2)
      (closure_minimal hD_sub isClosed_closure)
  have hg₄_dom_conv : Convex ℝ {x | g₄ x ≠ ⊤} := TauCeti.convex_setOf_ne_top hg₄.1
  have hh_dom_conv : Convex ℝ {x | h x ≠ ⊤} := TauCeti.convex_setOf_ne_top hh.1
  have hcl_g₄ : closure {x | g₄ x ≠ ⊤} = closure D := by
    rw [← hD_g₄]
    exact (closure_intrinsicInterior_eq hg₄_dom_conv).symm
  have hcl_h : closure {x | h x ≠ ⊤} = closure D := by
    rw [← hD_h]
    exact (closure_intrinsicInterior_eq hh_dom_conv).symm
  have hcl_D_conv : Convex ℝ (closure D) := by
    rw [← hcl_g₄]
    exact hg₄_dom_conv.closure
  have heq_cl : ∀ y ∈ closure D, h y = g₄ y := by
    rw [← hcl_F]
    refine ConvexAnalysis.eqOn_of_eqOn_dense_convex hh.1 hg₄.1 hh.2.1 hg₄.2.1 hh.2.2.1 hg₄.2.2.1
      (hcl_F ▸ hcl_D_conv) ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨hp_eq n, ?_⟩
    have hp' : (p n : EuclideanSpace ℝ (Fin d)) ∈ intrinsicInterior ℝ {x | h x ≠ ⊤} := by
      have hp_mem : (p n : EuclideanSpace ℝ (Fin d)) ∈ D := (p n).2
      rwa [hD_h]
    exact intrinsicInterior_subset hp'
  ext y
  by_cases hy : y ∈ closure D
  · exact heq_cl y hy
  · have hy_h : h y = ⊤ := by
      by_contra hne
      exact hy (hcl_h ▸ subset_closure hne)
    have hy_g₄ : g₄ y = ⊤ := by
      by_contra hne
      exact hy (hcl_g₄ ▸ subset_closure hne)
    rw [hy_h, hy_g₄]

end Claim1

/-! ### 2. Claim 2 and Theorem 13 -/

section Claim2AndTheorem13

variable {d : ℕ}

private lemma ereal_sub_le_iff_le_add {x : EReal} {r s : ℝ} :
    x - (r : EReal) ≤ (s : EReal) ↔ x ≤ ((s + r : ℝ) : EReal) := by
  induction x with
  | bot => simp
  | top => simp
  | coe a =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact sub_le_iff_le_add

private lemma ereal_le_sub_iff_add_le {x : EReal} {r s : ℝ} :
    (s : EReal) ≤ x - (r : EReal) ↔ ((s + r : ℝ) : EReal) ≤ x := by
  induction x with
  | bot => simp
  | top => simp
  | coe a =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact le_sub_iff_add_le

private lemma ereal_add_le_iff_le_sub {x : EReal} {r s : ℝ} :
    x + (r : EReal) ≤ (s : EReal) ↔ x ≤ ((s - r : ℝ) : EReal) := by
  induction x with
  | bot => simp
  | top =>
    rw [EReal.top_add_coe]
    exact ⟨fun h ↦ absurd (top_le_iff.mp h) (EReal.coe_ne_top _),
      fun h ↦ absurd (top_le_iff.mp h) (EReal.coe_ne_top _)⟩
  | coe a =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact le_sub_iff_add_le.symm

private lemma ereal_coe_mul_le_mul {w : ℝ} (hw : 0 ≤ w) {a b : EReal} (hab : a ≤ b) :
    (w : EReal) * a ≤ (w : EReal) * b := by
  rcases hw.eq_or_lt with rfl | hpos
  · simp
  · induction a with
    | bot =>
      rw [EReal.coe_mul_bot_of_pos hpos]
      exact bot_le
    | top =>
      rw [top_le_iff.mp hab]
    | coe x =>
      induction b with
      | bot => exact absurd hab (not_le_of_gt (EReal.bot_lt_coe x))
      | top =>
        rw [EReal.coe_mul_top_of_pos hpos]
        exact le_top
      | coe y =>
        rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hab) hw

private lemma lowerSemicontinuous_add_coe_real {E : Type*} [TopologicalSpace E]
    {g : E → EReal} (hg : LowerSemicontinuous g) (hbot : ∀ x, g x ≠ ⊥)
    {φ : E → ℝ} (hφ : Continuous φ) :
    LowerSemicontinuous fun x ↦ g x + (φ x : EReal) := by
  intro x₀ a ha
  dsimp only at ha
  have hlt : a - (φ x₀ : EReal) < g x₀ := by
    induction a with
    | bot =>
      rw [EReal.bot_sub]
      exact Ne.bot_lt (hbot x₀)
    | top =>
      exact absurd ha not_top_lt
    | coe r =>
      rw [← EReal.coe_sub]
      induction hg0 : g x₀ with
      | bot => exact absurd hg0 (hbot x₀)
      | top => exact EReal.coe_lt_top _
      | coe s =>
        rw [hg0] at ha
        change ((r : ℝ) : EReal) < ((s : ℝ) : EReal) + ((φ x₀ : ℝ) : EReal) at ha
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at ha
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
  obtain ⟨s, hs1, hs2⟩ := EReal.exists_between_coe_real hlt
  have h1 : ∀ᶠ x in 𝓝 x₀, (s : EReal) < g x := hg x₀ (s : EReal) hs2
  have h2 : ∀ᶠ x in 𝓝 x₀, a < (s : EReal) + (φ x : EReal) := by
    induction a with
    | bot =>
      refine Eventually.of_forall fun x ↦ ?_
      rw [← EReal.coe_add]
      exact EReal.bot_lt_coe _
    | top =>
      rw [EReal.top_sub_coe] at hs1
      exact absurd hs1 not_top_lt
    | coe r =>
      rw [← EReal.coe_sub, EReal.coe_lt_coe_iff] at hs1
      have hopen : IsOpen {x : E | r < s + φ x} :=
        isOpen_lt continuous_const (continuous_const.add hφ)
      filter_upwards [hopen.mem_nhds (by linarith : r < s + φ x₀)] with x hx
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
      exact hx
  filter_upwards [h1, h2] with x hx1 hx2
  exact hx2.trans_le (add_le_add_left hx1.le _)

/-- Zero-point base case of Claim 2: if $h$ is minimal in $\Psi$, then $h^*(0) \ge 0$. -/
private lemma fenchelConj_zero_nonneg_of_minimal {S : Matrix (Fin d) (Fin d) ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EReal} (hmin : IsMinimalClosedConvexMajorant S h) :
    (0 : EReal) ≤ fenchelConj h 0 := by
  by_contra hlt
  push Not at hlt
  have hh_pos : ∀ y, ((0 : ℝ) : EReal) < h y := by
    intro y
    have hle : ((⟪y, (0 : EuclideanSpace ℝ (Fin d))⟫_ℝ : EReal) - h y) ≤ fenchelConj h 0 := by
      rw [fenchelConj_apply]
      exact le_iSup (fun z ↦ ((⟪z, (0 : EuclideanSpace ℝ (Fin d))⟫_ℝ : EReal) - h z)) y
    have hsup := lt_of_le_of_lt hle hlt
    simp only [inner_zero_right, EReal.coe_zero, zero_sub] at hsup
    induction hval : h y with
    | bot => exact absurd hval (hmin.1.2.2.1 y)
    | top => exact EReal.coe_lt_top 0
    | coe r =>
      rw [hval, ← EReal.coe_neg, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hsup
      rw [EReal.coe_lt_coe_iff]
      linarith
  let u : EuclideanSpace ℝ (Fin d) → EReal := fun x ↦ if x = 0 then (0 : EReal) else h x
  have hu_le_h : u ≤ h := fun x ↦ by
    dsimp [u]
    split_ifs with hx
    · exact (hh_pos x).le
    · exact le_rfl
  have hcomb : ∀ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (y : Fin n → EuclideanSpace ℝ (Fin d)),
      (∀ i, 0 < w i) → ∑ i, w i = 1 →
      (((1 / 2 : ℝ) * pseudoSq S (∑ i, w i • y i) : ℝ) : EReal) ≤
        ∑ i, (w i : EReal) * u (y i) := by
    intro n hn w y hw hsum
    let s₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ y i = 0
    let s₁ : Finset (Fin n) := Finset.univ.filter fun i ↦ y i ≠ 0
    have hdisj : Disjoint s₀ s₁ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : s₀ ∪ s₁ = Finset.univ := Finset.filter_union_filter_not_eq _ _
    have hsum_split : ∑ i, (w i : EReal) * u (y i) = ∑ i ∈ s₁, (w i : EReal) * h (y i) := by
      rw [← hunion, Finset.sum_union hdisj]
      have hs₀ : ∑ i ∈ s₀, (w i : EReal) * u (y i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hyi : y i = 0 := (Finset.mem_filter.mp hi).2
        simp [u, hyi]
      have hs₁ : ∑ i ∈ s₁, (w i : EReal) * u (y i) = ∑ i ∈ s₁, (w i : EReal) * h (y i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hyi : y i ≠ 0 := (Finset.mem_filter.mp hi).2
        simp [u, hyi]
      rw [hs₀, zero_add, hs₁]
    by_cases hs₁_empty : s₁ = ∅
    · have hvec0 : ∑ i, w i • y i = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hyi : y i = 0 := by
          by_contra hne
          have : i ∈ s₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
          rw [hs₁_empty] at this
          exact Finset.notMem_empty i this
        rw [hyi, smul_zero]
      rw [hvec0, pseudoSq_zero, mul_zero, hsum_split, hs₁_empty, Finset.sum_empty]
      exact le_rfl
    have hs₁_ne : s₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs₁_empty
    set r : ℝ := ∑ i ∈ s₁, w i
    have hr_pos : 0 < r := Finset.sum_pos (fun i _ ↦ hw i) hs₁_ne
    have hr_le_one : r ≤ 1 := by
      rw [← hsum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ ↦ (hw i).le)
    let v : EuclideanSpace ℝ (Fin d) := (1 / r) • ∑ i ∈ s₁, w i • y i
    have hvec_eq : ∑ i, w i • y i = r • v := by
      have hsplit_v : ∑ i, w i • y i = ∑ i ∈ s₁, w i • y i := by
        rw [← hunion, Finset.sum_union hdisj]
        have hs₀ : ∑ i ∈ s₀, w i • y i = 0 := Finset.sum_eq_zero fun i hi ↦ by
          rw [(Finset.mem_filter.mp hi).2, smul_zero]
        rw [hs₀, zero_add]
      rw [hsplit_v]
      dsimp [v]
      rw [smul_smul, mul_one_div_cancel hr_pos.ne', one_smul]
    have hv_comb : ∑ i ∈ s₁, (w i / r) • y i = v := by
      dsimp [v]
      simp_rw [div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
      simp
    have hw_norm_sum : ∑ i ∈ s₁, w i / r = 1 := by
      rw [← Finset.sum_div, div_self hr_pos.ne']
    have hh_jensen : h v ≤ ∑ i ∈ s₁, ((w i / r : ℝ) : EReal) * h (y i) := by
      by_cases htop_ex : ∃ j ∈ s₁, h (y j) = ⊤
      · obtain ⟨j, hj_mem, hj⟩ := htop_ex
        have hsum_top : ∑ k ∈ s₁, ((w k / r : ℝ) : EReal) * h (y k) = ⊤ := by
          rw [← Finset.add_sum_erase _ _ hj_mem, hj,
            EReal.coe_mul_top_of_pos (div_pos (hw j) hr_pos)]
          refine EReal.top_add_of_ne_bot ?_
          clear hj
          generalize hs_er : s₁.erase j = s_er
          clear hs_er
          induction s_er using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            refine EReal.add_ne_bot_iff.mpr ⟨?_, ih⟩
            rcases eq_or_ne (h (y a)) ⊤ with hta | hta
            · rw [hta, EReal.coe_mul_top_of_pos (div_pos (hw a) hr_pos)]; exact top_ne_bot
            · rw [← EReal.coe_toReal hta (hmin.1.2.2.1 (y a)), ← EReal.coe_mul]
              exact EReal.coe_ne_bot _
        rw [hsum_top]
        exact le_top
      push Not at htop_ex
      have hcomb_epi := hmin.1.1.sum_mem (t := s₁)
        (fun k _ ↦ div_nonneg (hw k).le hr_pos.le) hw_norm_sum
        (fun k hk ↦ show (y k, (h (y k)).toReal) ∈ _ from
          le_of_eq (EReal.coe_toReal (htop_ex k hk) (hmin.1.2.2.1 (y k))).symm)
      simp only [Prod.smul_mk, Prod.fst_sum, Prod.snd_sum, smul_eq_mul, mem_ofPred_eq, hv_comb]
        at hcomb_epi
      refine hcomb_epi.trans (le_of_eq ?_)
      rw [ereal_coe_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [EReal.coe_mul, EReal.coe_toReal (htop_ex k hk) (hmin.1.2.2.1 (y k))]
    have hlow_v : (((1 / 2 : ℝ) * max 0 (pseudoSq S v) : ℝ) : EReal) ≤ h v := by
      rcases le_total 0 (pseudoSq S v) with hpos | hneg
      · rw [max_eq_right hpos]
        exact hmin.1.2.2.2 v
      · rw [max_eq_left hneg, mul_zero]
        exact (hh_pos v).le
    have hmul_r : ((r * ((1 / 2 : ℝ) * max 0 (pseudoSq S v)) : ℝ) : EReal) ≤
        ∑ i ∈ s₁, (w i : EReal) * h (y i) := by
      have hstep1 := ereal_coe_mul_le_mul hr_pos.le (hlow_v.trans hh_jensen)
      rw [← EReal.coe_mul] at hstep1
      refine hstep1.trans (le_of_eq ?_)
      induction s₁ using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hr_pos.le)
            (EReal.coe_ne_top _), ih]
        congr 1
        rw [div_eq_mul_inv, ← mul_assoc, ← EReal.coe_mul,
          mul_comm (w a) r⁻¹, ← mul_assoc r r⁻¹ (w a),
          mul_inv_cancel₀ hr_pos.ne', one_mul]
    rw [hsum_split, hvec_eq]
    refine (EReal.coe_le_coe_iff.mpr ?_).trans hmul_r
    have hsq_r : pseudoSq S (r • v) = r * (r * pseudoSq S v) := by
      rw [pseudoSq_def, pseudoInner_smul_left, pseudoInner_smul_right, ← pseudoSq_def]
    rw [hsq_r]
    rcases le_total 0 (pseudoSq S v) with hpos | hneg
    · rw [max_eq_right hpos]
      nlinarith [mul_nonneg hr_pos.le hpos]
    · rw [max_eq_left hneg, mul_zero, mul_zero]
      have h1 : r * (r * pseudoSq S v) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hr_pos.le (mul_nonpos_of_nonneg_of_nonpos hr_pos.le hneg)
      linarith
  have hquad_cont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * pseudoSq S x :=
    continuous_const.mul (continuous_pseudoSq S)
  have hcl_ge : ∀ x, (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) ≤ ConvexAnalysis.clconvFun u x :=
    ConvexAnalysis.coe_le_clconvFun_of_le_convexHullFun_of_continuous hquad_cont
      (ConvexAnalysis.le_convexHullFun_of_forall_finiteDiscrete hcomb)
  have hcl_bot : ∀ x, ConvexAnalysis.clconvFun u x ≠ ⊥ := fun x hb ↦
    EReal.coe_ne_bot _ (le_bot_iff.mp (hb ▸ hcl_ge x))
  have hcl_mem : IsClosedConvexMajorant S (ConvexAnalysis.clconvFun u) :=
    ⟨ConvexAnalysis.convex_epigraph_clconvFun u, ConvexAnalysis.lowerSemicontinuous_clconvFun u,
      hcl_bot, hcl_ge⟩
  have hcl_eq_h : ConvexAnalysis.clconvFun u = h :=
    hmin.2 (ConvexAnalysis.clconvFun u) hcl_mem ((ConvexAnalysis.clconvFun_le u).trans hu_le_h)
  have h0_le : h 0 ≤ (0 : EReal) := by
    rw [← hcl_eq_h]
    exact (ConvexAnalysis.clconvFun_le u 0).trans (by simp [u])
  exact not_lt_of_ge h0_le (hh_pos 0)

/-- **Claim 2 (`\label{claim:2}`)**: Every minimal closed convex majorant $h \in \Psi$ satisfies
$h^*(Sx) \ge \frac{1}{2} S(x, x)$ for all $x \in \mathbb{R}^d$. -/
theorem fenchelConj_ge_half_of_minimal {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {h : EuclideanSpace ℝ (Fin d) → EReal} (hmin : IsMinimalClosedConvexMajorant S h)
    (z : EuclideanSpace ℝ (Fin d)) :
    (((1 / 2 : ℝ) * pseudoSq S z : ℝ) : EReal) ≤ fenchelConj h (S.toEuclideanLin z) := by
  let shift : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    pseudoInner S x z + (1 / 2 : ℝ) * pseudoSq S z
  let f : EuclideanSpace ℝ (Fin d) → EReal := fun x ↦ h (x + z) - (shift x : EReal)
  have hshift_cont : Continuous shift :=
    ((continuous_pseudoInner S).comp (continuous_id.prodMk continuous_const)).add continuous_const
  have hshift_eq : ∀ x, shift (x - z) = pseudoInner S x z - (1 / 2 : ℝ) * pseudoSq S z := by
    intro x
    dsimp [shift]
    rw [pseudoInner_sub_left, pseudoSq_def]
    ring
  have hf_ge : ∀ x, (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) ≤ f x := by
    intro x
    dsimp [f, shift]
    have h1 := hmin.1.2.2.2 (x + z)
    rw [pseudoSq_add hS] at h1
    refine ereal_le_sub_iff_add_le.mpr ?_
    refine (EReal.coe_le_coe_iff.mpr ?_).trans h1
    linarith
  have hf_bot : ∀ x, f x ≠ ⊥ := fun x hb ↦
    EReal.coe_ne_bot _ (le_bot_iff.mp (hb ▸ hf_ge x))
  have hf_lsc : LowerSemicontinuous f := by
    have heq : f = fun x ↦ h (x + z) + ((-shift x : ℝ) : EReal) := by
      ext x
      dsimp [f]
      rw [sub_eq_add_neg, ← EReal.coe_neg]
    rw [heq]
    exact lowerSemicontinuous_add_coe_real
      (hmin.1.2.1.comp (continuous_id.add continuous_const)) (fun x ↦ hmin.1.2.2.1 (x + z))
      hshift_cont.neg
  have hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2} := by
    rintro ⟨x₁, r₁⟩ hr₁ ⟨x₂, r₂⟩ hr₂ a b ha hb hab
    have h1 : (x₁ + z, r₁ + shift x₁) ∈ {p : EuclideanSpace ℝ (Fin d) × ℝ | h p.1 ≤ p.2} :=
      ereal_sub_le_iff_le_add.mp hr₁
    have h2 : (x₂ + z, r₂ + shift x₂) ∈ {p : EuclideanSpace ℝ (Fin d) × ℝ | h p.1 ≤ p.2} :=
      ereal_sub_le_iff_le_add.mp hr₂
    have hc := hmin.1.1 h1 h2 ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hc
    have hpt : a • (x₁ + z) + b • (x₂ + z) = (a • x₁ + b • x₂) + z := by
      calc a • (x₁ + z) + b • (x₂ + z)
          = (a • x₁ + b • x₂) + (a + b) • z := by module
        _ = (a • x₁ + b • x₂) + z := by rw [hab, one_smul]
    have hval : a * (r₁ + shift x₁) + b * (r₂ + shift x₂) =
        (a * r₁ + b * r₂) + shift (a • x₁ + b • x₂) := by
      dsimp [shift]
      rw [pseudoInner_add_left, pseudoInner_smul_left, pseudoInner_smul_left]
      linear_combination ((1 / 2 : ℝ) * pseudoSq S z) * hab
    rw [hpt, hval] at hc
    exact ereal_sub_le_iff_le_add.mpr hc
  have hf_min : IsMinimalClosedConvexMajorant S f := by
    refine ⟨⟨hf_conv, hf_lsc, hf_bot, hf_ge⟩, fun g hg hgf ↦ ?_⟩
    let h' : EuclideanSpace ℝ (Fin d) → EReal := fun y ↦ g (y - z) + (shift (y - z) : EReal)
    have hh'_le : h' ≤ h := by
      intro y
      dsimp [h']
      have h1 : g (y - z) ≤ h y - (shift (y - z) : EReal) := by
        have h0 := hgf (y - z)
        dsimp [f] at h0
        rwa [sub_add_cancel] at h0
      induction hy : h y with
      | bot => exact absurd hy (hmin.1.2.2.1 y)
      | top => exact le_top
      | coe r =>
        rw [hy, ← EReal.coe_sub] at h1
        exact ereal_add_le_iff_le_sub.mpr h1
    have hh'_ge : ∀ y, (((1 / 2 : ℝ) * pseudoSq S y : ℝ) : EReal) ≤ h' y := by
      intro y
      dsimp [h']
      have h1 := hg.2.2.2 (y - z)
      have hsub_sq : pseudoSq S (y - z) =
          pseudoSq S y - 2 * pseudoInner S y z + pseudoSq S z := by
        have h2 := pseudoSq_add hS (y - z) z
        rw [sub_add_cancel, pseudoInner_sub_left, ← pseudoSq_def] at h2
        linarith
      rw [hshift_eq y]
      have h1' : (((1 / 2 : ℝ) * pseudoSq S (y - z) +
          (pseudoInner S y z - (1 / 2 : ℝ) * pseudoSq S z) : ℝ) : EReal) ≤
          g (y - z) + ((pseudoInner S y z - (1 / 2 : ℝ) * pseudoSq S z : ℝ) : EReal) := by
        rw [EReal.coe_add]
        exact add_le_add_left h1 _
      refine (EReal.coe_le_coe_iff.mpr ?_).trans h1'
      linarith
    have hh'_bot : ∀ y, h' y ≠ ⊥ := fun y hb ↦
      EReal.coe_ne_bot _ (le_bot_iff.mp (hb ▸ hh'_ge y))
    have hh'_lsc : LowerSemicontinuous h' :=
      lowerSemicontinuous_add_coe_real
        (hg.2.1.comp (continuous_id.sub continuous_const)) (fun y ↦ hg.2.2.1 (y - z))
        (hshift_cont.comp (continuous_id.sub continuous_const))
    have hh'_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | h' p.1 ≤ p.2} := by
      rintro ⟨y₁, r₁⟩ hr₁ ⟨y₂, r₂⟩ hr₂ a b ha hb hab
      dsimp [h'] at hr₁ hr₂
      have h1 : (y₁ - z, r₁ - shift (y₁ - z)) ∈
          {p : EuclideanSpace ℝ (Fin d) × ℝ | g p.1 ≤ p.2} :=
        ereal_add_le_iff_le_sub.mp hr₁
      have h2 : (y₂ - z, r₂ - shift (y₂ - z)) ∈
          {p : EuclideanSpace ℝ (Fin d) × ℝ | g p.1 ≤ p.2} :=
        ereal_add_le_iff_le_sub.mp hr₂
      have hc := hg.1 h1 h2 ha hb hab
      simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] at hc
      have hpt : a • (y₁ - z) + b • (y₂ - z) = (a • y₁ + b • y₂) - z := by
        calc a • (y₁ - z) + b • (y₂ - z)
            = (a • y₁ + b • y₂) - (a + b) • z := by module
          _ = (a • y₁ + b • y₂) - z := by rw [hab, one_smul]
      have hval : a * (r₁ - shift (y₁ - z)) + b * (r₂ - shift (y₂ - z)) =
          (a * r₁ + b * r₂) - shift ((a • y₁ + b • y₂) - z) := by
        rw [hshift_eq, hshift_eq, hshift_eq, pseudoInner_add_left, pseudoInner_smul_left,
          pseudoInner_smul_left]
        linear_combination ((1 / 2 : ℝ) * pseudoSq S z) * hab
      rw [hpt, hval] at hc
      have hsum_le := ereal_add_le_iff_le_sub.mpr hc
      change g ((a • y₁ + b • y₂) - z) + (shift ((a • y₁ + b • y₂) - z) : EReal) ≤
        ((a * r₁ + b * r₂ : ℝ) : EReal)
      exact hsum_le
    have hh'_eq : h' = h := hmin.2 h' ⟨hh'_conv, hh'_lsc, hh'_bot, hh'_ge⟩ hh'_le
    ext x
    have hx := congrFun hh'_eq (x + z)
    dsimp [h'] at hx
    rw [add_sub_cancel_right] at hx
    dsimp [f]
    rw [← hx, EReal.add_sub_cancel_right]
  have hf0 := fenchelConj_zero_nonneg_of_minimal hf_min
  have hle_conj : fenchelConj f 0 ≤
      fenchelConj h (S.toEuclideanLin z) - (((1 / 2 : ℝ) * pseudoSq S z : ℝ) : EReal) := by
    rw [fenchelConj_apply, fenchelConj_toEuclideanLin_eq hS]
    refine iSup_le fun x ↦ ?_
    simp only [inner_zero_right, EReal.coe_zero, zero_sub, f, shift]
    have hsup := le_iSup (fun y ↦ (((pseudoInner S z y : ℝ) : EReal) - h y)) (x + z)
    induction hval : h (x + z) with
    | bot => exact absurd hval (hmin.1.2.2.1 (x + z))
    | top =>
      rw [EReal.top_sub_coe, EReal.neg_top]
      exact bot_le
    | coe r =>
      rw [hval, ← EReal.coe_sub] at hsup
      refine ereal_le_sub_iff_add_le.mpr (le_trans ?_ hsup)
      rw [EReal.coe_le_coe_iff, pseudoInner_add_right, pseudoSq_def, pseudoInner_symm hS z x]
      dsimp only
      linarith
  have hfinal := ereal_le_sub_iff_add_le.mp (hf0.trans hle_conj)
  rwa [zero_add] at hfinal

/-- **Theorem 13 (`\label{th:13}`)**: For $S \in \mathcal{S}^d_m$ and
$f : \mathbb{R}^d \to \mathbb{R} \cup \{+\infty\}$, the following are equivalent:
1. $f$ never attains $-\infty$ and $\sum_{i=1}^n w_i f(z_i) \ge \frac{1}{2} S(\bar{z}, \bar{z})$
   for every positive convex combination $\bar{z} = \sum_{i=1}^n w_i z_i$;
2. $\mathrm{clconv}(f)(x) \ge \frac{1}{2} S(x, x)$ for all $x \in \mathbb{R}^d$;
3. There exists $G \in \mathfrak{M}(S)$ such that $f \ge \psi_G$. -/
theorem tfae_forall_finSupp_ge_half_pseudoSq {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hS : IsPseudoEuclideanMatrix S m) (f : EuclideanSpace ℝ (Fin d) → EReal) :
    List.TFAE [
      (∀ x, f x ≠ ⊥) ∧
        ∀ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d)),
          (∀ i, 0 < w i) → ∑ i, w i = 1 →
          (((1 / 2 : ℝ) * pseudoSq S (∑ i, w i • z i) : ℝ) : EReal) ≤
            ∑ i, (w i : EReal) * f (z i),
      ∀ x, (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) ≤ ConvexAnalysis.clconvFun f x,
      ∃ G : Set (EuclideanSpace ℝ (Fin d)),
        IsMaximalSMonotone S G ∧ ∀ x, fitzpatrickS S G x ≤ f x
    ] := by
  tfae_have 3 → 1 := by
    rintro ⟨G, hG, hle_f⟩
    obtain ⟨⟨hconv, _, hbot_ψ, hge_ψ⟩, _, _⟩ := fitzpatrickS_closed_convex_and_sandwich hS hG
    generalize hψ_eq : fitzpatrickS S G = ψ at hconv hbot_ψ hge_ψ hle_f
    refine ⟨fun x hb ↦ hbot_ψ x (le_bot_iff.mp (hb ▸ hle_f x)), fun n hn w z hw hsum ↦ ?_⟩
    have hmono_sum : ∑ i, (w i : EReal) * ψ (z i) ≤ ∑ i, (w i : EReal) * f (z i) :=
      Finset.sum_le_sum fun i _ ↦ ereal_coe_mul_le_mul (hw i).le (hle_f (z i))
    refine (hge_ψ (∑ i, w i • z i)).trans (le_trans ?_ hmono_sum)
    by_cases htop_ex : ∃ i, ψ (z i) = ⊤
    · obtain ⟨i, hi⟩ := htop_ex
      have hsum_top : ∑ j, (w j : EReal) * ψ (z j) = ⊤ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi,
          EReal.coe_mul_top_of_pos (hw i)]
        refine EReal.top_add_of_ne_bot ?_
        clear hi
        generalize hs_er : Finset.univ.erase i = s_er
        clear hs_er
        induction s_er using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          refine EReal.add_ne_bot_iff.mpr ⟨?_, ih⟩
          rcases eq_or_ne (ψ (z a)) ⊤ with hta | hta
          · rw [hta, EReal.coe_mul_top_of_pos (hw a)]; exact top_ne_bot
          · rw [← EReal.coe_toReal hta (hbot_ψ (z a)), ← EReal.coe_mul]
            exact EReal.coe_ne_bot _
      rw [hsum_top]
      exact le_top
    push Not at htop_ex
    have hcomb_epi := hconv.sum_mem (t := Finset.univ)
      (fun k _ ↦ (hw k).le) hsum
      (fun k _ ↦ show (z k, (ψ (z k)).toReal) ∈ _ from
        le_of_eq (EReal.coe_toReal (htop_ex k) (hbot_ψ (z k))).symm)
    simp only [Prod.smul_mk, Prod.fst_sum, Prod.snd_sum, smul_eq_mul, mem_ofPred_eq] at hcomb_epi
    refine hcomb_epi.trans (le_of_eq ?_)
    rw [ereal_coe_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [EReal.coe_mul, EReal.coe_toReal (htop_ex k) (hbot_ψ (z k))]
  tfae_have 1 → 2 := by
    rintro ⟨_, hcomb⟩
    have hquad_cont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * pseudoSq S x :=
      continuous_const.mul (continuous_pseudoSq S)
    exact ConvexAnalysis.coe_le_clconvFun_of_le_convexHullFun_of_continuous hquad_cont
      (ConvexAnalysis.le_convexHullFun_of_forall_finiteDiscrete hcomb)
  tfae_have 2 → 3 := by
    intro hcl_ge
    let g₀ : EuclideanSpace ℝ (Fin d) → EReal := ConvexAnalysis.clconvFun f
    have hg₀_bot : ∀ x, g₀ x ≠ ⊥ := by
      intro x hb
      have h1 := hcl_ge x
      change (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) ≤ g₀ x at h1
      rw [hb, le_bot_iff] at h1
      exact EReal.coe_ne_bot _ h1
    have hg₀_mem : IsClosedConvexMajorant S g₀ :=
      ⟨ConvexAnalysis.convex_epigraph_clconvFun f, ConvexAnalysis.lowerSemicontinuous_clconvFun f,
        hg₀_bot, hcl_ge⟩
    obtain ⟨h, hmin, hh_le_g₀⟩ := exists_minimal_closedConvex_ge_half hg₀_mem
    have hh_conj_ge : ∀ x, (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) ≤
        fenchelConj h (S.toEuclideanLin x) :=
      fenchelConj_ge_half_of_minimal hS.isSymm hmin
    have h11 := isMaximalSMonotone_subdifferential_of_min_ge hS hmin.1.1 hmin.1.2.1 hmin.1.2.2.1
      (fun x ↦ le_min (hmin.1.2.2.2 x) (hh_conj_ge x))
    let G : Set (EuclideanSpace ℝ (Fin d)) :=
      {x | fenchelConj h (S.toEuclideanLin x) = (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal)}
    have hG_max : IsMaximalSMonotone S G := by
      have heq : {x | S.toEuclideanLin x ∈ subdiff h x} = G := h11.2.2
      rw [← heq]
      exact h11.1
    have hbiconj : fenchelConj (fenchelConj h) = h :=
      TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hmin.1.1 hmin.1.2.1 hmin.1.2.2.1
    have hψ_le_h : ∀ x, fitzpatrickS S G x ≤ h x := by
      intro x
      rw [fitzpatrickS_def]
      refine iSup_le fun y ↦ iSup_le fun hyG ↦ ?_
      have hy_val : fenchelConj h (S.toEuclideanLin y) =
          (((1 / 2 : ℝ) * pseudoSq S y : ℝ) : EReal) := hyG
      have hh_eq : h x = fenchelConj (fenchelConj h) x := congrFun hbiconj.symm x
      rw [hh_eq, fenchelConj_apply]
      have hterm : ((pseudoInner S y x - (1 / 2 : ℝ) * pseudoSq S y : ℝ) : EReal) =
          ((⟪S.toEuclideanLin y, x⟫_ℝ : EReal) - fenchelConj h (S.toEuclideanLin y)) := by
        rw [hy_val, ← EReal.coe_sub, EReal.coe_eq_coe_iff, real_inner_comm,
          ← pseudoInner_eq_inner_toEuclideanLin, pseudoInner_symm hS.isSymm x y]
      rw [hterm]
      exact le_iSup (fun z ↦ ((⟪z, x⟫_ℝ : EReal) - fenchelConj h z)) (S.toEuclideanLin y)
    exact ⟨G, hG_max,
      fun x ↦ (hψ_le_h x).trans ((hh_le_g₀ x).trans (ConvexAnalysis.clconvFun_le f x))⟩
  tfae_finish

end Claim2AndTheorem13

end Papers.arxiv_2209_04664
