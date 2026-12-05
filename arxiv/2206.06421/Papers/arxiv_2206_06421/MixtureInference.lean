module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min-ge Xie, Peng Wang, "Repro Samples
   Method for Finite- and Large-Sample Inferences", arXiv:2206.06421 (v1),
   https://arxiv.org/abs/2206.06421. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06421.Defs
public import Papers.arxiv_2206_06421.NuisanceCandidate
public import Papers.arxiv_2206_06421.MixtureGeometry
public import PaperLib.Statistics.LinearModel.GaussianProjection
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
/-! # Normal Mixture Sufficiency, Ancillarity, and Inference (`arXiv:2206.06421v1`, Sec. 4)
Formalizes Sections 4.1–4.2 and Appendix I-C. -/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2206_06421
open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix RealInnerProductSpace Topology
local notation:max "Euc(" n ")" => EuclideanSpace ℝ (Fin n)
local notation:max "stdG(" n ")" => stdGaussian (EuclideanSpace ℝ (Fin n))
local notation:max "MA(" n ", " τ ")" => MembershipAssignment n τ
/-! ### Section 4.1: Identifiability and minimal component count -/
/-- Minimal-component identifiability: `σ₀ > 0` and no `τ' < τ₀` reproduces `(M₀ μ₀, M₀ σ₀)`. -/
structure IsMinimalMixtureParam {n τ₀ : ℕ} (M₀ : MA(n, τ₀)) (μ₀ σ₀ : Fin τ₀ → ℝ) : Prop where
  /-- Strictly positive component standard deviations. -/ sigma_pos : ∀ k, 0 < σ₀ k
  /-- Minimality of `τ₀`: no fewer components yield identical mean and scale vectors. -/
  minimal : ∀ {τ'} (M' : MA(n, τ')) (μ' σ'), M'.expandClusterVec μ' = M₀.expandClusterVec μ₀ →
    M'.expandClusterVec σ' = M₀.expandClusterVec σ₀ → τ₀ ≤ τ'
/-- Minimality holds iff `∀ k, 0 < σ₀ k` and `k ↦ (μ₀ k, σ₀ k)` is injective. -/
theorem isMinimalMixtureParam_iff_injective {n τ₀} (M₀ : MA(n, τ₀)) (μ₀ σ₀ : Fin τ₀ → ℝ) :
    IsMinimalMixtureParam M₀ μ₀ σ₀ ↔ (∀ k, 0 < σ₀ k) ∧ Function.Injective fun k ↦ (μ₀ k, σ₀ k) := by
  refine ⟨fun h ↦ ⟨h.sigma_pos, fun k₁ k₂ hpair ↦ ?_⟩,
    fun ⟨hσ, hi⟩ ↦ ⟨hσ, fun M' μ' σ' hμ hσ' ↦ ?_⟩⟩
  · by_contra hne; let S : Finset (Fin τ₀) := Finset.univ.erase k₂
    let p : Fin τ₀ → S := fun k ↦ if hk : k = k₂ then ⟨k₁, Finset.mem_erase.mpr ⟨hne, by simp⟩⟩
      else ⟨k, Finset.mem_erase.mpr ⟨hk, by simp⟩⟩
    have hps : Function.Surjective p := fun s ↦ ⟨s.1, by simp [p, (Finset.mem_erase.mp s.2).1]⟩
    let M' : MA(n, S.card) :=
      ⟨S.equivFin ∘ p ∘ M₀.assign, S.equivFin.surjective.comp (hps.comp M₀.surjective)⟩
    have hp : ∀ k, (μ₀ (p k).1, σ₀ (p k).1) = (μ₀ k, σ₀ k) := fun k ↦
      if hk : k = k₂ then by subst hk; simpa [p] using hpair else by simp [p, hk]
    have hle := h.minimal M' (fun m ↦ μ₀ (S.equivFin.symm m).1) (fun m ↦ σ₀ (S.equivFin.symm m).1)
      (by ext i; simpa [M'] using congrArg Prod.fst (hp (M₀.assign i)))
      (by ext i; simpa [M'] using congrArg Prod.snd (hp (M₀.assign i)))
    have := Fin.pos k₁; simp [S] at hle; omega
  · let f : Fin τ₀ → _ := fun k ↦ M'.assign (Classical.choose (M₀.surjective k))
    have hv : ∀ {g : Fin τ₀ → ℝ} {g'} {k₁ k₂}, f k₁ = f k₂ → M'.expandClusterVec g' =
        M₀.expandClusterVec g → g k₁ = g k₂ := fun {g g' k₁ k₂} hfk hg ↦ by
      have h1 := congrArg (· (Classical.choose (M₀.surjective k₁))) hg
      have h2 := congrArg (· (Classical.choose (M₀.surjective k₂))) hg
      simp only [MembershipAssignment.expandClusterVec_apply,
        Classical.choose_spec (M₀.surjective _)] at h1 h2; rw [← h1, ← h2]; exact congrArg g' hfk
    simpa using Fintype.card_le_of_injective f fun _ _ h ↦ hi (Prod.ext (hv h hμ) (hv h hσ'))
/-- A minimal mixture parameter with `1 ≤ τ₀` admits bounds `0 < σ_min ≤ σ₀ k ≤ σ_max`. -/
theorem IsMinimalMixtureParam.exists_sigma_bounds {n τ₀} {M₀ : MA(n, τ₀)} {μ₀ σ₀ : Fin τ₀ → ℝ}
    (hmin : IsMinimalMixtureParam M₀ μ₀ σ₀) (hτ₀ : 1 ≤ τ₀) :
    ∃ s₁ s₂ : ℝ, 0 < s₁ ∧ s₁ ≤ s₂ ∧ ∀ k, s₁ ≤ σ₀ k ∧ σ₀ k ≤ s₂ :=
  have hne : (Finset.univ : Finset (Fin τ₀)).Nonempty := ⟨⟨0, hτ₀⟩, Finset.mem_univ _⟩
  ⟨Finset.univ.inf' hne σ₀, Finset.univ.sup' hne σ₀, (Finset.lt_inf'_iff hne).mpr fun k _ ↦
    hmin.sigma_pos k, (Finset.inf'_le _ (Finset.mem_univ _)).trans (Finset.le_sup' _
    (Finset.mem_univ ⟨0, hτ₀⟩)), fun k ↦ ⟨Finset.inf'_le _ (Finset.mem_univ k),
    Finset.le_sup' _ (Finset.mem_univ k)⟩⟩
/-- Uniqueness of minimal mixture parameters at `τ₀` up to cluster label permutation `e`. -/
theorem IsMinimalMixtureParam.exists_equiv_of_expand_eq {n τ₀} {M₀ : MA(n, τ₀)} {μ₀ σ₀ : Fin τ₀ → ℝ}
    (hmin : IsMinimalMixtureParam M₀ μ₀ σ₀) (M' : MA(n, τ₀)) (μ' σ' : Fin τ₀ → ℝ)
    (hμ : M'.expandClusterVec μ' = M₀.expandClusterVec μ₀)
    (hσ : M'.expandClusterVec σ' = M₀.expandClusterVec σ₀) :
    ∃ e : Fin τ₀ ≃ Fin τ₀, M' = M₀.reindex e ∧ (∀ k, μ' (e k) = μ₀ k) ∧ ∀ k, σ' (e k) = σ₀ k := by
  have hinj := ((isMinimalMixtureParam_iff_injective M₀ μ₀ σ₀).mp hmin).2
  let f : Fin τ₀ → Fin τ₀ := fun k ↦ M'.assign (Classical.choose (M₀.surjective k))
  have hp : ∀ k, (μ' (f k), σ' (f k)) = (μ₀ k, σ₀ k) := fun k ↦ by
    let i := Classical.choose (M₀.surjective k); have hi := Classical.choose_spec (M₀.surjective k)
    exact Prod.ext ((congrArg (· i) hμ).trans (congrArg μ₀ hi))
      ((congrArg (· i) hσ).trans (congrArg σ₀ hi))
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun k₁ k₂ hfk ↦ hinj (by dsimp; rw [← hp k₁, ← hp k₂, hfk]), rfl⟩)
  refine ⟨e, MembershipAssignment.ext (funext fun i ↦ ?_),
    fun k ↦ congrArg Prod.fst (hp k), fun k ↦ congrArg Prod.snd (hp k)⟩
  have hinj' : Function.Injective (fun j ↦ (μ' j, σ' j)) := fun j₁ j₂ hj ↦ by
    obtain ⟨k₁, rfl⟩ := e.surjective j₁; obtain ⟨k₂, rfl⟩ := e.surjective j₂
    dsimp only at hj; exact congrArg e (hinj (by dsimp; rwa [← hp k₁, ← hp k₂]))
  exact hinj' ((Prod.ext (congrArg (· i) hμ) (congrArg (· i) hσ)).trans (hp (M₀.assign i)).symm)
/-- Under strict lexicographic order of `(μ₀ k, σ₀ k)`, a minimal representation is unique. -/
theorem IsMinimalMixtureParam.eq_of_strictMono {n τ₀} {M₀ : MA(n, τ₀)} {μ₀ σ₀ : Fin τ₀ → ℝ}
    (hmin : IsMinimalMixtureParam M₀ μ₀ σ₀) (hm₀ : StrictMono fun k ↦ (μ₀ k, σ₀ k))
    {M' : MA(n, τ₀)} {μ' σ'} (hm' : StrictMono fun k ↦ (μ' k, σ' k))
    (hμ : M'.expandClusterVec μ' = M₀.expandClusterVec μ₀)
    (hσ : M'.expandClusterVec σ' = M₀.expandClusterVec σ₀) : M' = M₀ ∧ μ' = μ₀ ∧ σ' = σ₀ := by
  obtain ⟨e, hM, hμe, hσe⟩ := hmin.exists_equiv_of_expand_eq M' μ' σ' hμ hσ
  have he : StrictMono e := fun a b hab ↦
    hm'.lt_iff_lt.mp (by rw [hμe a, hσe a, hμe b, hσe b]; exact hm₀ hab)
  have hid : e = Equiv.refl _ := Equiv.ext fun k ↦ Fin.ext
    ((Finset.sum_eq_sum_iff_of_le fun j _ ↦ Fin.le_iff_val_le_val.mp (he.id_le j)).mp
      (Equiv.sum_comp e fun j : Fin τ₀ ↦ (j : ℕ)).symm k (Finset.mem_univ k)).symm
  subst hid; exact ⟨hM.trans (MembershipAssignment.ext rfl), funext hμe, funext hσe⟩
/-! ### Section 4.2: Cluster sufficient statistics `(𝔸_τ, 𝔹_τ)` and ancillary residual `ℂ_τ` -/
private lemma clusterSet_eq_filter {n τ : ℕ} (M : MA(n, τ)) (k : Fin τ) :
    M.clusterSet k = Finset.univ.filter (M.assign · = k) := by ext i; simp [M.mem_clusterSet]
private lemma card_clusterSet_ne_zero {n τ} (M : MA(n, τ)) (k) : ((M.clusterSet k).card : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (M.clusterSet_nonempty k))
/-- Cluster sample-mean vector `𝔸_τ(y) = (M_τᵀ M_τ)⁻¹ M_τᵀ y` for component `k : Fin τ`. -/
def mixtureA {n τ} (M : MA(n, τ)) (y : Euc(n)) (k : Fin τ) : ℝ :=
  (∑ i ∈ M.clusterSet k, y i) / (M.clusterSet k).card
/-- Lifted cluster sample-mean vector `M_τ 𝔸_τ(y)` equals the orthogonal hat projection `H_τ y`. -/
theorem expandClusterVec_mixtureA {n τ : ℕ} (M : MA(n, τ)) (y : Euc(n)) :
    M.expandClusterVec (mixtureA M y) = M.hatProj y := by ext i; exact (M.hatProj_apply y i).symm
/-- Normal-equation identity `(M_τᵀ M_τ) 𝔸_τ(y) = M_τᵀ y`. -/
theorem transpose_mul_membershipMatrix_mulVec_mixtureA {n τ : ℕ} (M : MA(n, τ)) (y : Euc(n)) :
    (M.membershipMatrixᵀ * M.membershipMatrix).mulVec (mixtureA M y) =
      M.membershipMatrixᵀ.mulVec y.ofLp := by
  ext k; rw [M.transpose_mul_membershipMatrix, Matrix.mulVec_diagonal, mixtureA,
    mul_div_cancel₀ _ (card_clusterSet_ne_zero M k), clusterSet_eq_filter]
  simp [Matrix.mulVec, dotProduct, MembershipAssignment.membershipMatrix_apply, Finset.sum_filter]
/-- Cluster-mean transformation `𝔸_τ(M_τ μ + diag(M_τ σ) u) k = μ k + σ k * 𝔸_τ(u) k`. -/
@[simp] theorem mixtureA_mixtureDataVec {n τ} (M : MA(n, τ)) (μ σ) (u : Euc(n)) (k : Fin τ) :
    mixtureA M (M.mixtureDataVec μ σ u) k = μ k + σ k * mixtureA M u k := by
  simp only [mixtureA, MembershipAssignment.mixtureDataVec_apply]
  rw [Finset.sum_add_distrib, Finset.sum_congr rfl fun i hi ↦ by rw [(M.mem_clusterSet k i).mp hi],
    Finset.sum_const, nsmul_eq_mul, Finset.sum_congr rfl fun i hi ↦ by
      rw [(M.mem_clusterSet k i).mp hi], ← Finset.mul_sum, add_div,
    mul_div_cancel_left₀ _ (card_clusterSet_ne_zero M k), mul_div_assoc]
/-- Within-cluster residual vector `(I - H_τ^{(k)}) y^{(k)}` in `EuclideanSpace ℝ (Fin n)`. -/
def clusterResidVec {n τ} (M : MA(n, τ)) (k : Fin τ) (y : Euc(n)) : Euc(n) :=
  WithLp.toLp 2 fun i ↦ if M.assign i = k then y i - mixtureA M y k else 0
/-- Coordinate evaluation of `clusterResidVec`. -/
@[simp, grind =] theorem clusterResidVec_apply {n τ} (M : MA(n, τ)) (k : Fin τ) (y : Euc(n)) (i) :
    clusterResidVec M k y i = if M.assign i = k then y i - mixtureA M y k else 0 := rfl
/-- Distinct cluster residual vectors are mutually orthogonal in `EuclideanSpace ℝ (Fin n)`. -/
theorem inner_clusterResidVec_eq_zero_of_ne {n τ} (M : MA(n, τ)) {k₁ k₂} (hk : k₁ ≠ k₂) (y) :
    ⟪clusterResidVec M k₁ y, clusterResidVec M k₂ y⟫ = 0 := by
  rw [PiLp.inner_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by by_cases h1 : M.assign i = k₁ <;> simp [h1, hk]
/-- The cluster residual vectors sum to the total orthogonal residual `M.residProj y`. -/
theorem sum_clusterResidVec {n τ : ℕ} (M : MA(n, τ)) (y : Euc(n)) :
    ∑ k : Fin τ, clusterResidVec M k y = M.residProj y := by
  refine add_left_cancel ((?_ : M.hatProj y + _ = y).trans (M.hatProj_add_residProj y).symm)
  ext i; rw [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [clusterResidVec_apply]; rw [Finset.sum_ite_eq]; simp [M.hatProj_apply, mixtureA]
/-- Within-cluster residual vector scales homogenously by `σ k` under `mixtureDataVec`. -/
@[simp] theorem clusterResidVec_mixtureDataVec {n τ} (M : MA(n, τ)) (μ σ) (u : Euc(n)) (k) :
    clusterResidVec M k (M.mixtureDataVec μ σ u) = σ k • clusterResidVec M k u := by
  ext i; by_cases hi : M.assign i = k <;> simp [hi, MembershipAssignment.mixtureDataVec_apply]; ring
/-- Cluster residual norm vector `𝔹_τ(y)` with `k`-th entry `‖(I - H_τ^{(k)}) y^{(k)}‖`. -/
def mixtureB {n τ : ℕ} (M : MA(n, τ)) (y : Euc(n)) : Fin τ → ℝ := fun k ↦ ‖clusterResidVec M k y‖
/-- Under `σ > 0`, `𝔹_τ(M_τ μ + diag(M_τ σ) u) k = σ k * 𝔹_τ(u) k`. -/
@[simp] theorem mixtureB_mixtureDataVec {n τ} (M : MA(n, τ)) (μ) {σ} (hσ : ∀ k, 0 < σ k) (u) (k) :
    mixtureB M (M.mixtureDataVec μ σ u) k = σ k * mixtureB M u k := by
  simp only [mixtureB, clusterResidVec_mixtureDataVec, norm_smul, Real.norm_of_nonneg (hσ k).le]
/-- If `mixtureB M y k = 0`, every observation in cluster `k` equals `mixtureA M y k`. -/
theorem eq_mixtureA_of_mixtureB_eq_zero {n τ} (M : MA(n, τ)) {y k} (hb : mixtureB M y k = 0) {i}
    (hi : M.assign i = k) : y i = mixtureA M y k := by
  simpa [clusterResidVec_apply, hi, sub_eq_zero] using congrArg (· i) (norm_eq_zero.mp hb)
/-- Ancillary normalized within-cluster residual vector `ℂ_τ(y)`. -/
def mixtureC {n τ} (M : MA(n, τ)) (y : Euc(n)) : Euc(n) :=
  WithLp.toLp 2 fun i ↦ (y i - mixtureA M y (M.assign i)) / mixtureB M y (M.assign i)
/-- Coordinate evaluation of `mixtureC`. -/
@[simp, grind =] theorem mixtureC_apply {n τ} (M : MA(n, τ)) (y : Euc(n)) (i : Fin n) :
    mixtureC M y i = (y i - mixtureA M y (M.assign i)) / mixtureB M y (M.assign i) := rfl
/-- Exact data reconstruction `M_τ a + diag(M_τ b) c` from `(a, b, c)`. -/
def mixtureReconstruct {n τ} (M : MA(n, τ)) (a b : Fin τ → ℝ) (c : Euc(n)) : Euc(n) :=
  WithLp.toLp 2 fun i ↦ a (M.assign i) + b (M.assign i) * c i
/-- Coordinate evaluation of `mixtureReconstruct`. -/
@[simp, grind =] theorem mixtureReconstruct_apply {n τ} (M : MA(n, τ)) (a b) (c : Euc(n)) (i) :
    mixtureReconstruct M a b c i = a (M.assign i) + b (M.assign i) * c i := rfl
/-- Exact unconditional factorization `y = M_τ 𝔸_τ(y) + diag(M_τ 𝔹_τ(y)) ℂ_τ(y)` for every `y`. -/
@[simp] theorem mixtureReconstruct_mixtureABC {n τ : ℕ} (M : MA(n, τ)) (y : Euc(n)) :
    mixtureReconstruct M (mixtureA M y) (mixtureB M y) (mixtureC M y) = y := by
  ext i; by_cases hb : mixtureB M y (M.assign i) = 0
  · simp [hb, eq_mixtureA_of_mixtureB_eq_zero M hb rfl]
  · simp [mul_div_cancel₀ _ hb]
/-- Exact invariance `ℂ_τ(M_τ μ + diag(M_τ σ) u) = ℂ_τ(u)` everywhere whenever `∀ k, 0 < σ k`. -/
@[simp] theorem mixtureC_mixtureDataVec_eq {n τ} (M : MA(n, τ)) {μ σ} (hσ : ∀ k, 0 < σ k) (u) :
    mixtureC M (M.mixtureDataVec μ σ u) = mixtureC M u := by
  ext i; set k := M.assign i; simp only [mixtureC_apply, MembershipAssignment.mixtureDataVec_apply,
    mixtureA_mixtureDataVec, mixtureB_mixtureDataVec M μ hσ]
  rw [show μ k + σ k * u i - (μ k + σ k * mixtureA M u k) = σ k * (u i - mixtureA M u k) by ring,
    mul_div_mul_left _ _ (hσ k).ne']
/-! ### Basu-type independence `(𝔸_τ(Y'), 𝔹_τ(Y')) ⊥ ℂ_τ(Y')` -/
private def clusterSub {n τ : ℕ} (M : MA(n, τ)) (k : Fin τ) : Submodule ℝ Euc(n) where
  carrier := {x | ∀ i, M.assign i ≠ k → x i = 0}; zero_mem' _ _ := rfl
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  smul_mem' _ _ hx i hi := by simp [hx i hi]
private def clusterOne {n τ : ℕ} (M : MA(n, τ)) (k : Fin τ) : clusterSub M k :=
  ⟨WithLp.toLp 2 (fun i ↦ if M.assign i = k then (1 : ℝ) else 0), fun i hi ↦ by simp [hi]⟩
private def clusterNormResid {n τ : ℕ} (M : MA(n, τ)) (k : Fin τ) (y : Euc(n)) : Euc(n) :=
  (mixtureB M y k)⁻¹ • clusterResidVec M k y
private lemma coe_starProj_orth {n τ} (M : MA(n, τ)) (k : Fin τ) (z : clusterSub M k) :
    (((ℝ ∙ clusterOne M k)ᗮ.starProjection z : clusterSub M k) : Euc(n)) = clusterResidVec M k z ∧
    (ℝ ∙ clusterOne M k).starProjection z = (mixtureA M z k) • clusterOne M k ∧
    ⟪clusterOne M k, clusterOne M k⟫ = (M.clusterSet k).card := by
  have h1 : ⟪clusterOne M k, clusterOne M k⟫ = ((M.clusterSet k).card : ℝ) := by
    rw [Submodule.coe_inner, PiLp.inner_apply, clusterSet_eq_filter, ← Finset.sum_boole]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : M.assign i = k <;> simp [clusterOne, hi]
  have hproj : (ℝ ∙ clusterOne M k).starProjection z = (mixtureA M z k) • clusterOne M k := by
    have hleft : ⟪clusterOne M k, z⟫ = ((M.clusterSet k).card : ℝ) * mixtureA M z k := by
      rw [Submodule.coe_inner, PiLp.inner_apply, mixtureA,
        mul_div_cancel₀ _ (card_clusterSet_ne_zero M k), clusterSet_eq_filter, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : M.assign i = k <;> simp [clusterOne, hi]
    refine Submodule.eq_starProjection_of_mem_orthogonal
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      ((Submodule.mem_orthogonal _ _).mpr fun w hw ↦ ?_)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right, h1, hleft]; ring
  refine ⟨?_, hproj, h1⟩; rw [Submodule.starProjection_orthogonal_val, Submodule.coe_sub, hproj]
  ext i; by_cases hi : M.assign i = k <;> simp [clusterOne, hi, z.2 i]
@[fun_prop] private lemma continuous_mixtureReconstruct {n τ} (M : MA(n, τ)) :
    Continuous fun q : (Fin τ → ℝ) × (Fin τ → ℝ) × Euc(n) ↦ mixtureReconstruct M q.1 q.2.1 q.2.2 :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ by fun_prop)
@[fun_prop] private lemma measurable_mixtureA {n τ} (M : MA(n, τ)) :
    Measurable (mixtureA M) := by unfold mixtureA; fun_prop
private lemma measurable_clusterResid {n τ} (M : MA(n, τ)) (k) : Measurable (clusterResidVec M k) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i ↦ by
    by_cases hi : M.assign i = k <;> simp only [hi, ↓reduceIte] <;> fun_prop)
@[fun_prop] private lemma measurable_mixtureB {n τ : ℕ} (M : MA(n, τ)) : Measurable (mixtureB M) :=
  Measurable.of_eval fun k ↦ continuous_norm.measurable.comp (measurable_clusterResid M k)
@[fun_prop] private lemma measurable_mixtureC {n τ : ℕ} (M : MA(n, τ)) : Measurable (mixtureC M) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun _ ↦ by fun_prop)
private lemma indepFun_clusterBlock {n τ} (M : MA(n, τ)) (k : Fin τ) {Ω} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → clusterSub M k} (hZ : HasLaw Z (stdGaussian (clusterSub M k)) P)
    (m s : ℝ) (hs : 0 < s) : let V : Ω → clusterSub M k := fun ω ↦ m • clusterOne M k + s • Z ω
    IndepFun (fun ω ↦ (mixtureA M (V ω) k, mixtureB M (V ω) k))
      (fun ω ↦ clusterNormResid M k (V ω)) P := by
  intro V; let _ := hZ.isProbabilityMeasure
  let L : Submodule ℝ (clusterSub M k) := ℝ ∙ clusterOne M k; let W := Lᗮ
  by_cases hnt : Nontrivial W
  · obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
    let e : sphere (0 : W) 1 := ⟨‖w₀‖⁻¹ • w₀, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hw₀)⟩
    let φ := fun p : clusterSub M k × ℝ ↦ (⟪clusterOne M k, p.1⟫ / (M.clusterSet k).card, p.2)
    let ψ : sphere (0 : W) 1 → Euc(n) := fun d ↦ (((d : W) : clusterSub M k) : Euc(n))
    have hcomp := (hZ.indepFun_starProjection_norm_sphereDirection_linearModel L e
      (Submodule.mem_span_singleton.mpr ⟨m, rfl⟩) hs).comp (by fun_prop : Measurable φ)
      (by fun_prop : Measurable ψ)
    rw [show (φ ∘ fun ω ↦ (L.starProjection (V ω), ‖W.starProjection (V ω)‖)) =
        fun ω ↦ (mixtureA M (V ω) k, mixtureB M (V ω) k) by
      ext ω; · change ⟪clusterOne M k, L.starProjection (V ω)⟫ / _ = _
               rw [(coe_starProj_orth M k (V ω)).2.1, real_inner_smul_right,
                 (coe_starProj_orth M k (V ω)).2.2,
                 mul_div_cancel_right₀ _ (card_clusterSet_ne_zero M k)]
      · rw [Function.comp_apply, ← Submodule.norm_coe, (coe_starProj_orth M k (V ω)).1]; rfl]
      at hcomp
    have hZW := hZ.orthogonalProjectionOnto_stdGaussian W
    have hZW_ne : ∀ᵐ ω ∂P, W.orthogonalProjectionOnto (Z ω) ≠ 0 := by
      rw [ae_iff]; simp only [not_not]
      change P ((fun ω ↦ W.orthogonalProjectionOnto (Z ω)) ⁻¹' {0}) = 0
      rw [← Measure.map_apply_of_aemeasurable hZW.aemeasurable (measurableSet_singleton 0),
        hZW.map_eq, stdGaussian_eq_withDensity_norm W, withDensity_apply _
        (measurableSet_singleton 0), setLIntegral_measure_zero _ _ (measure_singleton (0 : W))]
    refine hcomp.congr EventuallyEq.rfl ?_; filter_upwards [hZW_ne] with ω hZW0
    have hVW : W.orthogonalProjectionOnto (V ω) ≠ 0 := by
      rw [show W.orthogonalProjectionOnto (V ω) = s • W.orthogonalProjectionOnto (Z ω) by
        simp [V, W, L.orthogonalProjectionOnto_orthogonal_apply_eq_zero
          (Submodule.mem_span_singleton_self (clusterOne M k))]]; exact smul_ne_zero hs.ne' hZW0
    have hsd : (sphereDirection e (W.orthogonalProjectionOnto (V ω)) : W) =
        ‖W.orthogonalProjectionOnto (V ω)‖⁻¹ • W.orthogonalProjectionOnto (V ω) :=
      (inv_smul_smul₀ (norm_ne_zero_iff.mpr hVW) _).symm.trans
        (congrArg (‖W.orthogonalProjectionOnto (V ω)‖⁻¹ • ·) (norm_smul_sphereDirection (e := e) _))
    dsimp only [Function.comp_apply, ψ, clusterNormResid, mixtureB]
    rw [hsd, Submodule.coe_smul, Submodule.coe_smul, ← (coe_starProj_orth M k (V ω)).1,
      ← Submodule.norm_coe, ← Submodule.norm_coe, Submodule.starProjection_apply]
  · have _ := not_nontrivial_iff_subsingleton.mp hnt
    rw [show (fun ω ↦ clusterNormResid M k (V ω)) = fun _ ↦ (0 : Euc(n)) by
      ext ω; have hw : W.starProjection (V ω) = 0 := (W.starProjection_apply (V ω)).trans
        (Subsingleton.elim (W.orthogonalProjectionOnto (V ω)) 0 ▸ rfl)
      simp [clusterNormResid, (coe_starProj_orth M k (V ω)).1.symm.trans (congrArg Subtype.val hw)]]
    exact indepFun_const_right _ _
/-- Basu-type independence: for `U ~ N(0, I_n)` and `σ > 0`, `(𝔸_τ(Y'), 𝔹_τ(Y')) ⊥ ℂ_τ(Y')`. -/
theorem indepFun_mixtureAB_mixtureC {n τ} (M : MA(n, τ)) {μ σ} (hσ : ∀ k, 0 < σ k) {Ω}
    [MeasurableSpace Ω] {P : Measure Ω} {U_rv : Ω → Euc(n)} (hU : HasLaw U_rv stdG(n) P) :
    IndepFun (fun ω ↦ (mixtureA M (M.mixtureDataVec μ σ (U_rv ω)),
      mixtureB M (M.mixtureDataVec μ σ (U_rv ω))))
      (fun ω ↦ mixtureC M (M.mixtureDataVec μ σ (U_rv ω))) P := by
  let _ := hU.isProbabilityMeasure; let U₀ := hU.aemeasurable.mk U_rv
  have hU₀_ae : U_rv =ᵐ[P] U₀ := hU.aemeasurable.ae_eq_mk
  have hU₀_law : HasLaw U₀ stdG(n) P := hU.congr hU₀_ae.symm
  let Y₀ := fun ω ↦ M.mixtureDataVec μ σ (U₀ ω)
  let Z := fun (k : Fin τ) ω ↦ (clusterSub M k).orthogonalProjectionOnto (U₀ ω)
  have hZ_indep := hU₀_law.iIndepFun_orthogonalProjectionOnto_stdGaussian (clusterSub M)
    fun k₁ k₂ hk x hx y hy ↦ by
      rw [PiLp.inner_apply]; exact Finset.sum_eq_zero fun i _ ↦ by
        by_cases h1 : M.assign i = k₁; · simp [hy i fun h2 ↦ hk (h1.symm.trans h2)]
        · simp [hx i h1]
  let Φ : ∀ k : Fin τ, clusterSub M k → Bool → (ℝ × ℝ) × Euc(n) := fun k z b ↦
    let v : Euc(n) := (μ k • clusterOne M k + σ k • z : clusterSub M k)
    if b then ((mixtureA M v k, mixtureB M v k), 0) else ((0, 0), clusterNormResid M k v)
  have hΦ_m : ∀ k, Measurable (Φ k) := fun k ↦ Measurable.of_eval fun b ↦ by
    have hl : Measurable fun z : clusterSub M k ↦
        ((μ k • clusterOne M k + σ k • z : clusterSub M k) : Euc(n)) := by fun_prop
    have hcnr : Measurable (clusterNormResid M k) := (((measurable_pi_apply k).comp
      (measurable_mixtureB M)).inv).smul (measurable_clusterResid M k)
    cases b; exacts [measurable_const.prodMk (hcnr.comp hl),
      (((measurable_pi_apply k).comp ((measurable_mixtureA M).comp hl)).prodMk
        ((measurable_pi_apply k).comp ((measurable_mixtureB M).comp hl))).prodMk measurable_const]
  let X : Fin τ → Bool → Ω → (ℝ × ℝ) × Euc(n) := fun k b ω ↦ Φ k (Z k ω) b
  have hX_meas : ∀ k b, Measurable (X k b) := fun k b ↦ (measurable_pi_apply b).comp ((hΦ_m k).comp
    ((clusterSub M k).orthogonalProjectionOnto.continuous.measurable.comp
      hU.aemeasurable.measurable_mk))
  have hX_pair : ∀ k, iIndepFun (X k) P := fun k ↦ by
    have hind : IndepFun (X k true) (X k false) P := (indepFun_clusterBlock M k
      (hU₀_law.orthogonalProjectionOnto_stdGaussian _) (μ k) (σ k) (hσ k)).comp
      (φ := fun p ↦ (p, (0 : Euc(n)))) (ψ := Prod.mk ((0 : ℝ), (0 : ℝ)))
      (measurable_id.prodMk measurable_const) (measurable_const.prodMk measurable_id)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hS
    by_cases ht : true ∈ S <;> by_cases hf : false ∈ S
    · have hS_eq : S = {true, false} := by ext b; cases b <;> simp [ht, hf]
      have hi : (⋂ i ∈ S, X k i ⁻¹' sets i) = X k true ⁻¹' sets true ∩ X k false ⁻¹' sets false :=
        by ext ω; simp [hS_eq, Bool.forall_bool, inter_comm]
      rw [hi, hS_eq, Finset.prod_pair (by decide)]
      exact hind.measure_inter_preimage_eq_mul (sets true) (sets false) (hS _ ht) (hS _ hf)
    · simp [show S = {true} by ext b; cases b <;> simp [ht, hf]]
    · simp [show S = {false} by ext b; cases b <;> simp [ht, hf]]
    · simp [show S = ∅ by ext b; cases b <;> simp [ht, hf]]
  have hjoint := ((iIndepFun_uncurry' hX_meas (hZ_indep.comp Φ hΦ_m) hX_pair).indepFun_set
    {p : Fin τ × Bool | p.2 = true} {p : Fin τ × Bool | p.2 = false}
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp_all) (fun p ↦ hX_meas p.1 p.2)).comp
    (φ := fun (f : {p : Fin τ × Bool | p.2 = true} → (ℝ × ℝ) × Euc(n)) ↦
      (fun k ↦ (f ⟨(k, true), rfl⟩).1.1, fun k ↦ (f ⟨(k, true), rfl⟩).1.2))
    (ψ := fun (f : {p : Fin τ × Bool | p.2 = false} → (ℝ × ℝ) × Euc(n)) ↦
      ∑ k : Fin τ, (f ⟨(k, false), rfl⟩).2) (by fun_prop) (by fun_prop)
  let restr : ∀ k : Fin τ, Euc(n) → clusterSub M k := fun k x ↦
    ⟨WithLp.toLp 2 (fun i ↦ if M.assign i = k then x i else 0), fun i hi ↦ by simp [hi]⟩
  have hst : ∀ k (y : Euc(n)), mixtureA M (restr k y) k = mixtureA M y k ∧
      clusterResidVec M k (restr k y) = clusterResidVec M k y := fun k y ↦ by
    have hA : mixtureA M (restr k y) k = mixtureA M y k := congrArg (· / _)
      (Finset.sum_congr rfl fun i hi ↦ by simp [restr, (M.mem_clusterSet k i).mp hi])
    refine ⟨hA, PiLp.ext fun i ↦ ?_⟩; by_cases hi : M.assign i = k
    · simp only [clusterResidVec_apply, hi, ↓reduceIte, hA]; simp [restr, hi]
    · simp [clusterResidVec, restr, hi]
  have hV_coe : ∀ k ω, ((μ k • clusterOne M k + σ k • Z k ω : clusterSub M k) : Euc(n)) =
      restr k (Y₀ ω) := fun k ω ↦ by
    have hproj : Z k ω = restr k (U₀ ω) := Subtype.ext <| by
      rw [← Submodule.starProjection_apply]
      refine Submodule.eq_starProjection_of_mem_orthogonal (restr k (U₀ ω)).2
        ((Submodule.mem_orthogonal _ _).mpr fun w hw ↦ ?_)
      rw [PiLp.inner_apply]; exact Finset.sum_eq_zero fun i _ ↦ by
        by_cases hi : M.assign i = k; · simp [restr, hi]
        · simp [restr, hi, hw i hi]
    ext i; have hZi := congrArg (· i) (congrArg Subtype.val hproj)
    by_cases hi : M.assign i = k <;> simp [clusterOne, restr, Y₀, hi, hZi]
  refine hjoint.congr ?_ ?_ <;> filter_upwards [hU₀_ae] with ω hω
  · ext k <;> simp only [Function.comp_apply, X, Φ, ↓reduceIte, hV_coe, Y₀, hω]
    exacts [(hst k _).1, by simp [mixtureB, (hst k _).2]]
  · ext i; dsimp only [Function.comp_apply, X, Φ]; rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [Bool.false_eq_true, ↓reduceIte, hV_coe, clusterNormResid, mixtureB, (hst _ (Y₀ ω)).2,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, clusterResidVec_apply, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte, mixtureC_apply, hω]
    exact inv_mul_eq_div _ _
private lemma hasLaw_mixtureAB_mixtureC {n τ} (M : MA(n, τ)) {μ σ} (hσ : ∀ k, 0 < σ k) {Ω}
    [MeasurableSpace Ω] {P : Measure Ω} {U_rv : Ω → Euc(n)} (hU : HasLaw U_rv stdG(n) P) :
    let Y := fun ω ↦ M.mixtureDataVec μ σ (U_rv ω)
    let AB := fun ω ↦ (mixtureA M (Y ω), mixtureB M (Y ω))
    HasLaw (fun ω ↦ (AB ω, mixtureC M (Y ω))) ((P.map AB).prod ((stdG(n)).map (mixtureC M))) P := by
  intro Y AB; let _ := hU.isProbabilityMeasure
  have hY : AEMeasurable Y P := by
    rw [show Y = (fun u ↦ M.expandClusterVec μ + M.mixtureNoiseVec σ u) ∘ U_rv from
      funext fun ω ↦ M.mixtureDataVec_eq_add μ σ (U_rv ω)]
    exact (measurable_const.add (M.continuous_mixtureNoiseVec σ).measurable).comp_aemeasurable
      hU.aemeasurable
  have hC : HasLaw (fun ω ↦ mixtureC M (Y ω)) ((stdG(n)).map (mixtureC M)) P := by
    rw [show (fun ω ↦ mixtureC M (Y ω)) = mixtureC M ∘ U_rv from
      funext fun ω ↦ mixtureC_mixtureDataVec_eq M hσ (U_rv ω)]
    exact (HasLaw.mk (measurable_mixtureC M).aemeasurable rfl).comp hU
  exact (indepFun_iff_hasLaw_prodMk_prod ⟨((measurable_mixtureA M).prodMk
    (measurable_mixtureB M)).comp_aemeasurable hY, rfl⟩ hC).mp (indepFun_mixtureAB_mixtureC M hσ hU)
/-! ### Conditional law `𝒫(k | a, b)`, tail `ℱ`, Lemma 5, Theorem 4, Corollary 4 & Lemma 6 -/
/-- Conditional probability `𝒫(k | a, b) = P{τ_hat(M_τ a + diag(M_τ b) ℂ_τ(U)) = k}`. -/
def condTauProb {n τ} (M : MA(n, τ)) (τ_hat : Euc(n) → ℕ) (a b : Fin τ → ℝ) (k : ℕ) : ℝ :=
  (stdG(n)).real {u | τ_hat (mixtureReconstruct M a b (mixtureC M u)) = k}
/-- Tail probability mass `ℱ_{(τ, M_τ)}(w | a, b) = ∑_{𝒫(k | a, b) > 𝒫(w | a, b)} 𝒫(k | a, b)`. -/
def mixtureTailF {n τ} (M : MA(n, τ)) (τ_hat : Euc(n) → ℕ) (a b : Fin τ → ℝ) (w : ℕ) : ℝ :=
  ∑' k, if condTauProb M τ_hat a b w < condTauProb M τ_hat a b k
    then condTauProb M τ_hat a b k else 0
/-- Parameterized tail probability mass `ℱ_θ(w | a, b)` for fixed `(μ, σ)`. -/
def paramMixtureTailF {n τ} (M : MA(n, τ)) (τ_hat : Euc(n) → ℕ) (μ σ a b : Fin τ → ℝ) (w : ℕ) : ℝ :=
  let p := fun k ↦ (stdG(n)).real
    {u | τ_hat (mixtureReconstruct M a b (mixtureC M (M.mixtureDataVec μ σ u))) = k}
  ∑' k : ℕ, if p w < p k then p k else 0
/-- Parameter-freeness of `mixtureTailF`: `ℱ_θ(w | a, b) = ℱ_{(τ, M_τ)}(w | a, b)` for `σ > 0`. -/
theorem lemma5_mixtureTailF_free_of_mu_sigma {n τ} (M : MA(n, τ)) (τ_hat : Euc(n) → ℕ) {μ σ}
    (hσ : ∀ k, 0 < σ k) (a b : Fin τ → ℝ) (w : ℕ) :
    paramMixtureTailF M τ_hat μ σ a b w = mixtureTailF M τ_hat a b w := by
  unfold paramMixtureTailF mixtureTailF condTauProb; dsimp
  simp_rw [mixtureC_mixtureDataVec_eq M hσ]
/-- Joint fiber law for synthetic normal mixture copies under `U_rv, U_s ~ N(0, I_n)`, `σ > 0`. -/
theorem lemma_Y_s_mixture {n τ} (M : MA(n, τ)) {μ σ} (hσ : ∀ k, 0 < σ k) {Ω Ω'}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {U_rv : Ω → Euc(n)}
    (hU : HasLaw U_rv stdG(n) P) {U_s : Ω' → Euc(n)} (hUs : HasLaw U_s stdG(n) P') :
    let Y := fun ω ↦ M.mixtureDataVec μ σ (U_rv ω)
    let AB := fun ω ↦ (mixtureA M (Y ω), mixtureB M (Y ω))
    HasLaw (fun ω ↦ (AB ω, Y ω)) (((P.map AB).prod P').map fun q ↦
      (q.1, mixtureReconstruct M q.1.1 q.1.2 (mixtureC M (U_s q.2)))) P := by
  intro Y AB; let _ := hU.isProbabilityMeasure; let _ := hUs.isProbabilityMeasure
  have hCs : HasLaw (fun ω' ↦ mixtureC M (U_s ω')) ((stdG(n)).map (mixtureC M)) P' :=
    (HasLaw.mk (measurable_mixtureC M).aemeasurable rfl).comp hUs
  let Φ : ((Fin τ → ℝ) × (Fin τ → ℝ)) × Euc(n) → ((Fin τ → ℝ) × (Fin τ → ℝ)) × Euc(n) :=
    fun p ↦ (p.1, mixtureReconstruct M p.1.1 p.1.2 p.2); have hΦ : Measurable Φ := by fun_prop
  have hjoint : HasLaw (fun ω ↦ (AB ω, Y ω))
      (((P.map AB).prod ((stdG(n)).map (mixtureC M))).map Φ) P := by
    rw [show (fun ω ↦ (AB ω, Y ω)) = Φ ∘ (fun ω ↦ (AB ω, mixtureC M (Y ω))) by
      ext ω : 1; simp only [Function.comp_apply, Φ, AB, mixtureReconstruct_mixtureABC]]
    exact (HasLaw.mk hΦ.aemeasurable rfl).comp (hasLaw_mixtureAB_mixtureC M (μ := μ) hσ hU)
  rwa [show (((P.map AB).prod P').map fun q ↦
        (q.1, mixtureReconstruct M q.1.1 q.1.2 (mixtureC M (U_s q.2)))) =
      ((P.map AB).prod ((stdG(n)).map (mixtureC M))).map Φ by
    change ((P.map AB).prod P').map (Φ ∘ Prod.map id (fun ω' ↦ mixtureC M (U_s ω'))) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable
      (aemeasurable_id.prodMap hCs.aemeasurable),
      ← Measure.map_prod_map_of_aemeasurable (P.map AB) P' aemeasurable_id hCs.aemeasurable,
      Measure.map_id, hCs.map_eq]]
private lemma summable_ite_zero {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hsum : Summable p)
    (q : ℕ → Prop) [DecidablePred q] : Summable (fun k ↦ if q k then p k else 0) :=
  hsum.of_nonneg_of_le (fun k ↦ by split_ifs <;> simp [hp0 k]) fun k ↦ by split_ifs <;> simp [hp0 k]
private lemma condTauProb_pmf {n τ} (M : MA(n, τ)) {τ_hat} (hτ_hat : Measurable τ_hat) (a b) :
    Summable (condTauProb M τ_hat a b) ∧ ∑' k, condTauProb M τ_hat a b k = 1 ∧
      ∀ (S : Set ℕ) [DecidablePred (· ∈ S)],
        HasSum (fun k ↦ if k ∈ S then condTauProb M τ_hat a b k else 0)
          (((stdG(n)).map (fun u ↦ τ_hat (mixtureReconstruct M a b (mixtureC M u)))).real S) := by
  let ν := (stdG(n)).map (fun u ↦ τ_hat (mixtureReconstruct M a b (mixtureC M u)))
  have hmap : ∀ k, condTauProb M τ_hat a b k = ν.real {k} := fun k ↦ by
    have hm : Measurable (fun u ↦ τ_hat (mixtureReconstruct M a b (mixtureC M u))) := by fun_prop
    rw [condTauProb, map_measureReal_apply hm (measurableSet_singleton k)]; rfl
  have hsum : Summable (condTauProb M τ_hat a b) := summable_of_sum_le (c := 1)
    (fun _ ↦ measureReal_nonneg) fun s ↦ by
      simp_rw [hmap, sum_measureReal_singleton]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hset : ∀ (S : Set ℕ) [DecidablePred (· ∈ S)],
      HasSum (fun k : ℕ ↦ if k ∈ S then condTauProb M τ_hat a b k else 0) (ν.real S) := by
    intro S _; suffices (∑' k : ℕ, if k ∈ S then condTauProb M τ_hat a b k else 0) = ν.real S from
      this ▸ (summable_ite_zero (fun _ ↦ measureReal_nonneg) hsum (· ∈ S)).hasSum
    have h1 : (∑' k : ℕ, ν (if k ∈ S then ({k} : Set ℕ) else ∅)).toReal = ν.real S := by
      rw [← measure_iUnion (fun i j hij ↦ by dsimp [Function.onFun]; split_ifs <;> simp [hij])
        (fun k ↦ by by_cases hk : k ∈ S <;> simp [hk]),
        show (⋃ k : ℕ, if k ∈ S then ({k} : Set ℕ) else ∅) = S by ext k; simp only [mem_iUnion]; (
          exact ⟨fun ⟨_, hj⟩ ↦ by split_ifs at hj <;> simp_all, fun h ↦ ⟨k, by simp [h]⟩⟩)]; rfl
    rw [ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top ν _)] at h1
    exact (tsum_congr fun k ↦ by split_ifs <;> simp_all [hmap k, measureReal_def]).trans h1
  exact ⟨hsum, by simpa only [mem_univ, ↓reduceIte, probReal_univ] using (hset univ).tsum_eq, hset⟩
/-- `mixtureTailF` is summable and takes values in `[0, 1]`. -/
theorem mixtureTailF_mem_Icc {n τ} (M : MA(n, τ)) {τ_hat} (hτ_hat : Measurable τ_hat) (a b) (w) :
    Summable (fun k ↦ if condTauProb M τ_hat a b w < condTauProb M τ_hat a b k
      then condTauProb M τ_hat a b k else 0) ∧ mixtureTailF M τ_hat a b w ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hsum_p, htsum_p, _⟩ := condTauProb_pmf M hτ_hat a b
  have hs := summable_ite_zero (fun _ ↦ measureReal_nonneg) hsum_p
    (condTauProb M τ_hat a b w < condTauProb M τ_hat a b ·)
  exact ⟨hs, tsum_nonneg fun _ ↦ by split_ifs <;> first | exact measureReal_nonneg | exact le_rfl,
    (hs.tsum_le_tsum (fun _ ↦ by split_ifs <;> first | exact measureReal_nonneg | exact le_rfl)
      hsum_p).trans_eq htsum_p⟩
/-- When `Set.range τ_hat ⊆ S`, `mixtureTailF` reduces to a finite sum over `S`. -/
theorem mixtureTailF_eq_finset_sum {n τ} (M : MA(n, τ)) (τ_hat) {S : Finset ℕ}
    (hS : ∀ y, τ_hat y ∈ S) (a b) (w : ℕ) : mixtureTailF M τ_hat a b w =
      ∑ k ∈ S, if condTauProb M τ_hat a b w < condTauProb M τ_hat a b k
        then condTauProb M τ_hat a b k else 0 := tsum_eq_sum fun k hkS ↦ by
  have he : {u | τ_hat (mixtureReconstruct M a b (mixtureC M u)) = k} = ∅ :=
    eq_empty_of_forall_notMem fun u (hu : _ = k) ↦ hkS (hu ▸ hS _); simp [condTauProb, he]
/-- Discrete PMF upper-tail coverage inequality for `0 ≤ p`, `∑' k, p k = 1`, and `α ≤ 1`. -/
theorem discrete_pmf_upperTail_le_mass_ge {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hpsum : Summable p)
    (hp1 : ∑' k, p k = 1) {α : ℝ} (hα : α ≤ 1) :
    α ≤ ∑' w : ℕ, if (∑' k : ℕ, if p w < p k then p k else 0) ≤ α then p w else 0 := by
  let F : ℕ → ℝ := fun w ↦ ∑' k : ℕ, if p w < p k then p k else 0
  have hsplit : (∑' w, if F w ≤ α then p w else 0) + (∑' w, if α < F w then p w else 0) = 1 := by
    rw [← (summable_ite_zero hp0 hpsum (F · ≤ α)).tsum_add (summable_ite_zero hp0 hpsum (α < F ·)),
      ← hp1]; congr 1 with w; by_cases hw : F w ≤ α <;> simp [hw, not_lt.mpr, lt_of_not_ge]
  suffices (∑' w, if α < F w then p w else 0) ≤ 1 - α by linarith
  refine Real.tsum_le_of_sum_le (fun _ ↦ by split_ifs <;> simp [hp0 _]) fun J ↦ ?_
  let J' : Finset ℕ := J.filter fun w ↦ α < F w ∧ 0 < p w
  have hJ : ∑ w ∈ J, (if α < F w then p w else 0) = ∑ w ∈ J', p w := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases h1 : α < F w <;> by_cases h2 : 0 < p w <;> simp only [h1, h2, and_self, and_false,
      false_and, ↓reduceIte]; exact le_antisymm (not_lt.mp h2) (hp0 w)
  rw [hJ]; rcases J'.eq_empty_or_nonempty with hJ0 | hJ'; · rw [hJ0]; simp; linarith
  · obtain ⟨w₀, hw₀, hmax⟩ := J'.exists_max_image p hJ'
    have htsum : (∑' k : ℕ, if k ∈ J' then p k else 0) = ∑ w ∈ J', p w :=
      (tsum_eq_sum (s := J') fun _ h ↦ by simp only [h, ↓reduceIte]).trans
        (Finset.sum_congr rfl fun w hw ↦ by simp only [hw, ↓reduceIte])
    have hle1 : (∑ w ∈ J', p w) + F w₀ ≤ 1 := by
      rw [← htsum, ← (summable_ite_zero hp0 hpsum (· ∈ J')).tsum_add
        (summable_ite_zero hp0 hpsum (p w₀ < p ·)), ← hp1]
      exact ((summable_ite_zero hp0 hpsum (· ∈ J')).add
        (summable_ite_zero hp0 hpsum (p w₀ < p ·))).tsum_le_tsum (fun k ↦
          if hk : k ∈ J' then by simp [hk, not_lt.mpr (hmax k hk)]
          else by split_ifs <;> simp [hp0 k]) hpsum
    linarith [(Finset.mem_filter.mp hw₀).2.1]
/-- Critical Borel region `{(a, b, c) | ℱ_{(τ, M_τ)}(τ_hat(M_τ a + diag(M_τ b) c) | a, b) ≤ α}`. -/
def mixtureBorelSet {n τ} (M : MA(n, τ)) (τ_hat : Euc(n) → ℕ) (α : ℝ) :
    Set ((Fin τ → ℝ) × (Fin τ → ℝ) × Euc(n)) :=
  {t | mixtureTailF M τ_hat t.1 t.2.1 (τ_hat (mixtureReconstruct M t.1 t.2.1 t.2.2)) ≤ α}
/-- Conditional coverage on every fiber `(a, b)`: `P{(a, b, ℂ_τ(U)) ∈ B_{(τ, M_τ)}(α)} ≥ α`. -/
theorem theorem_T_a_mixture_cond_ge {n τ} (M : MA(n, τ)) {τ_hat} (hτ_hat : Measurable τ_hat)
    (a b : Fin τ → ℝ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    α ≤ (stdG(n)).real {u | (a, b, mixtureC M u) ∈ mixtureBorelSet M τ_hat α} := by
  let S : Set ℕ := {w | mixtureTailF M τ_hat a b w ≤ α}
  have hm : Measurable (fun u ↦ τ_hat (mixtureReconstruct M a b (mixtureC M u))) := by fun_prop
  obtain ⟨hsum, htsum, hset⟩ := condTauProb_pmf M hτ_hat a b
  rw [show {u | (a, b, mixtureC M u) ∈ mixtureBorelSet M τ_hat α} =
      (fun u ↦ τ_hat (mixtureReconstruct M a b (mixtureC M u))) ⁻¹' S from rfl,
    ← map_measureReal_apply hm (Set.to_countable S).measurableSet, ← (hset S).tsum_eq]
  exact discrete_pmf_upperTail_le_mass_ge (fun _ ↦ measureReal_nonneg) hsum htsum hα.2
private lemma measurable_condTauProb {n τ} (M : MA(n, τ)) {τ_hat} (hτ_hat : Measurable τ_hat) (k) :
    Measurable fun p : (Fin τ → ℝ) × (Fin τ → ℝ) ↦ condTauProb M τ_hat p.1 p.2 k :=
  ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left ((hτ_hat.comp
    ((continuous_mixtureReconstruct M).measurable.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk ((measurable_mixtureC M).comp measurable_snd)))))
    (measurableSet_singleton k)))
private lemma measurable_mixtureTailF {n τ} (M : MA(n, τ)) {τ_hat} (hτ_hat : Measurable τ_hat) (w) :
    Measurable fun p : (Fin τ → ℝ) × (Fin τ → ℝ) ↦ mixtureTailF M τ_hat p.1 p.2 w :=
  Measurable.tsum fun k ↦ Measurable.ite
    (measurableSet_lt (measurable_condTauProb M hτ_hat w) (measurable_condTauProb M hτ_hat k))
    (measurable_condTauProb M hτ_hat k) measurable_const
private lemma measurableSet_mixtureBorelSet_prod {n τ} (M : MA(n, τ)) {τ_hat}
    (hτ_hat : Measurable τ_hat) (α : ℝ) : MeasurableSet {t : ((Fin τ → ℝ) × (Fin τ → ℝ)) × Euc(n) |
      (t.1.1, t.1.2, t.2) ∈ mixtureBorelSet M τ_hat α} := by
  have hψ : Measurable fun t : ((Fin τ → ℝ) × (Fin τ → ℝ)) × Euc(n) ↦
      τ_hat (mixtureReconstruct M t.1.1 t.1.2 t.2) := hτ_hat.comp
    ((continuous_mixtureReconstruct M).measurable.comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have heval : Measurable fun q : (ℕ → ℝ) × ℕ ↦ q.1 q.2 :=
    measurable_from_prod_countable_left fun w ↦ by simpa using measurable_pi_apply w
  exact (heval.comp ((Measurable.of_eval fun w ↦
    (measurable_mixtureTailF M hτ_hat w).comp measurable_fst).prodMk hψ)) measurableSet_Iic
/-- Unconditional finite-sample coverage: `P{(𝔸_τ(Y'), 𝔹_τ(Y'), ℂ_τ(Y')) ∈ B_{(τ, M_τ)}(α)} ≥ α`. -/
theorem theorem_T_a_mixture_ge {n τ} (M : MA(n, τ)) {τ_hat} (hτ_hat : Measurable τ_hat) {μ σ}
    (hσ : ∀ k, 0 < σ k) {Ω} [MeasurableSpace Ω] {P : Measure Ω} {U_rv : Ω → Euc(n)}
    (hU : HasLaw U_rv stdG(n) P) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    α ≤ P.real {ω | (mixtureA M (M.mixtureDataVec μ σ (U_rv ω)),
      mixtureB M (M.mixtureDataVec μ σ (U_rv ω)), mixtureC M (M.mixtureDataVec μ σ (U_rv ω))) ∈
      mixtureBorelSet M τ_hat α} := by
  let _ := hU.isProbabilityMeasure; let Y' := fun ω ↦ M.mixtureDataVec μ σ (U_rv ω)
  let AB : Ω → (Fin τ → ℝ) × (Fin τ → ℝ) := fun ω ↦ (mixtureA M (Y' ω), mixtureB M (Y' ω))
  let Φ : ((Fin τ → ℝ) × (Fin τ → ℝ)) × Euc(n) → _ := Prod.map id (mixtureC M)
  have hΦ : Measurable Φ := measurable_id.prodMap (measurable_mixtureC M)
  let B := {t : ((Fin τ → ℝ) × (Fin τ → ℝ)) × Euc(n) |
    (t.1.1, t.1.2, t.2) ∈ mixtureBorelSet M τ_hat α}
  have hB : MeasurableSet B := measurableSet_mixtureBorelSet_prod M hτ_hat α
  have hprod := hasLaw_mixtureAB_mixtureC M (μ := μ) hσ hU
  have hmap : ((P.map AB).prod stdG(n)).map Φ = (P.map AB).prod ((stdG(n)).map (mixtureC M)) := by
    rw [← Measure.map_prod_map (P.map AB) stdG(n) measurable_id (measurable_mixtureC M),
      Measure.map_id]
  change α ≤ P.real ((fun ω ↦ (AB ω, mixtureC M (Y' ω))) ⁻¹' B)
  rw [← map_measureReal_apply_of_aemeasurable hprod.aemeasurable hB, hprod.map_eq, ← hmap,
    map_measureReal_apply hΦ hB, measureReal_def, Measure.prod_apply (hΦ hB),
    ← integral_toReal (measurable_measure_prodMk_left (hΦ hB)).aemeasurable
      (Eventually.of_forall fun _ ↦ measure_lt_top _ _), show α = ∫ _, α ∂(P.map AB) by simp]
  exact integral_mono (integrable_const α) (Integrable.of_mem_Icc 0 1
      (ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left (hΦ hB))).aemeasurable
      (Eventually.of_forall fun _ ↦ ⟨measureReal_nonneg,
        (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩))
    fun ab ↦ theorem_T_a_mixture_cond_ge M hτ_hat ab.1 ab.2 hα
/-- Nuisance parameter bundle `(M_τ, μ_τ, σ_τ)` for a fixed component count `τ`. -/
structure MixtureNuisance (n : ℕ) where
  /-- Component count `τ`. -/ tau : ℕ
  /-- Surjective cluster membership assignment. -/ assignment : MA(n, tau)
  /-- Component mean vector. -/ mean : Fin tau → ℝ
  /-- Component standard deviation vector. -/ sd : Fin tau → ℝ
/-- Parameter space `Θ_mix` of valid normal mixture parameters `(τ, (τ, M_τ, μ_τ, σ_τ))`. -/
def mixtureParamSpace (n : ℕ) : Set (ℕ × MixtureNuisance n) :=
  {θ | 1 ≤ θ.1 ∧ θ.1 ≤ n ∧ θ.2.tau = θ.1 ∧ ∀ k, 0 < θ.2.sd k}
/-- Mixture data-generating map `G_z(θ, u) = M_τ μ_τ + diag(M_τ σ_τ) u`. -/
def mixtureGen (n : ℕ) (θ : ℕ × MixtureNuisance n) (u : Euc(n)) : Euc(n) :=
  θ.2.assignment.mixtureDataVec θ.2.mean θ.2.sd u
/-- Uniform target space `Σ τ, ℝ^τ × ℝ^τ × ℝ^n` for the normal mixture nuclear mapping. -/
abbrev MixtureNuclearSpace (n : ℕ) := Σ τ : ℕ, (Fin τ → ℝ) × (Fin τ → ℝ) × Euc(n)
/-- Nuclear mapping `T_a(u, θ) = (τ, (𝔸_τ(y'), 𝔹_τ(y'), ℂ_τ(y')))` for `y' = G_z(θ, u)`. -/
def mixtureNuclearMap (n : ℕ) (u : Euc(n)) (θ : ℕ × MixtureNuisance n) : MixtureNuclearSpace n :=
  let y' := mixtureGen n θ u
  ⟨θ.2.tau, (mixtureA θ.2.assignment y', mixtureB θ.2.assignment y', mixtureC θ.2.assignment y')⟩
/-- Level-`α` nuclear Borel region `B_θ(α)` for the normal mixture model. -/
def mixtureNuclearRegion (n) (τ_hat : Euc(n) → ℕ) (α : ℝ) (θ : ℕ × MixtureNuisance n) :
    Set (MixtureNuclearSpace n) := {s | ∃ h : s.1 = θ.2.tau,
  (h ▸ s.2 : (Fin θ.2.tau → ℝ) × _ × _) ∈ mixtureBorelSet θ.2.assignment τ_hat α}
/-- Profile-nuclear-mapping confidence set `Ξ_α(y_obs)` for the component count `τ`. -/
def mixtureProfileSet (n : ℕ) (τ_hat : Euc(n) → ℕ) (α : ℝ) (y_obs : Euc(n)) : Set ℕ :=
  nuisanceConfidenceSet (mixtureParamSpace n) univ (fun α' ↦ reproConfidenceSet
    (mixtureParamSpace n) univ (mixtureGen n) (mixtureNuclearMap n)
    (mixtureNuclearRegion n τ_hat α')) (mixtureGen n) α y_obs
/-- Simplified confidence set `{τ | ∃ M̃, ℱ_{(τ, M̃)}(τ_hat(y_obs) | 𝔸̃(y_obs), 𝔹̃(y_obs)) ≤ α}`. -/
def mixtureConfidenceSet (n : ℕ) (τ_hat : Euc(n) → ℕ) (α : ℝ) (y_obs : Euc(n)) : Set ℕ :=
  {τ | ∃ M : MA(n, τ), mixtureTailF M τ_hat (mixtureA M y_obs) (mixtureB M y_obs) (τ_hat y_obs) ≤ α}
/-- Equivalence of `mixtureProfileSet` and `mixtureConfidenceSet` for `1 ≤ n` and `τ_hat`. -/
theorem corollary4_mixtureConfidenceSet_eq {n} (hn : 1 ≤ n) {τ_hat} (hτ_hat : Measurable τ_hat)
    (α : ℝ) (y_obs : Euc(n)) :
    mixtureProfileSet n τ_hat α y_obs = mixtureConfidenceSet n τ_hat α y_obs := by
  let Γ := fun α' ↦ reproConfidenceSet (mixtureParamSpace n) univ (mixtureGen n)
    (mixtureNuclearMap n) (mixtureNuclearRegion n τ_hat α')
  have hmem : ∀ α' y (θ : ℕ × MixtureNuisance n), θ ∈ mixtureParamSpace n → (θ ∈ Γ α' y ↔
      mixtureTailF θ.2.assignment τ_hat (mixtureA θ.2.assignment y)
        (mixtureB θ.2.assignment y) (τ_hat y) ≤ α') := fun α' y θ hθ' ↦ by
    simp only [Γ, mem_reproConfidenceSet_iff, mem_univ, true_and, mixtureNuclearRegion,
      mixtureNuclearMap, mixtureBorelSet, mem_ofPred_eq, hθ']
    refine ⟨fun ⟨_, hy', _, hB⟩ ↦ by rwa [← hy', mixtureReconstruct_mixtureABC] at hB, fun _ ↦ ?_⟩
    let u' : Euc(n) := WithLp.toLp 2 fun i ↦
      (y i - θ.2.mean (θ.2.assignment.assign i)) / θ.2.sd (θ.2.assignment.assign i)
    have hy' : y = mixtureGen n θ u' := PiLp.ext fun i ↦ by
      simp [mixtureGen, u', mul_div_cancel₀ _ (hθ'.2.2.2 _).ne']
    exact ⟨u', hy', trivial, by rwa [← hy', mixtureReconstruct_mixtureABC]⟩
  ext τ; simp only [mixtureProfileSet, mem_nuisanceConfidenceSet_iff, mem_univ, true_and,
    mixtureConfidenceSet, mem_ofPred_eq]
  refine ⟨fun ⟨u, ξ, hθ, hy, hprof⟩ ↦ ?_, fun ⟨M_tilde, hM⟩ ↦ ?_⟩
  · subst hy; rw [profileNuclearMap_eq_sInf Γ (mixtureGen n) u ⟨ξ, hθ⟩] at hprof
    have htau₀ : ξ.tau = τ := hθ.2.2.1; let y := mixtureGen n (τ, ξ) u
    obtain ⟨M_min, _, hM_min⟩ := (Finset.univ : Finset MA(n, τ)).exists_min_image
      (fun M' ↦ mixtureTailF M' τ_hat (mixtureA M' y) (mixtureB M' y) (τ_hat y))
      (Finset.univ_nonempty_iff.mpr ⟨htau₀ ▸ ξ.assignment⟩)
    let S := {v | ∃ ξ', (τ, ξ') ∈ mixtureParamSpace n ∧ v = profileNu Γ (mixtureGen n) u τ ξ ξ'}
    refine ⟨M_min, (le_csInf (s := S) ⟨_, ξ, hθ, rfl⟩ fun v hv ↦ ?_).trans hprof⟩
    obtain ⟨⟨t', M', m', s'⟩, hξ', rfl⟩ := hv; have htau : t' = τ := hξ'.2.2.1; subst htau
    refine (hM_min M' (Finset.mem_univ _)).trans (le_csInf (insert_nonempty _ _) fun α' hα' ↦ ?_)
    rcases mem_insert_iff.mp hα' with rfl | ⟨_, hm⟩
    · exact (mixtureTailF_mem_Icc M' hτ_hat _ _ _).2.2
    · exact (hmem α' y (t', ⟨t', M', m', s'⟩) hξ').mp hm
  · have hτ1 : 1 ≤ τ := Nat.pos_of_ne_zero fun h0 ↦
      absurd (h0 ▸ M_tilde.assign ⟨0, hn⟩).isLt (by omega)
    let ξ : MixtureNuisance n := ⟨τ, M_tilde, fun _ ↦ 0, fun _ ↦ 1⟩
    have hθ : (τ, ξ) ∈ mixtureParamSpace n := ⟨hτ1, M_tilde.le_sample_size, rfl, fun _ ↦ one_pos⟩
    have hy : mixtureGen n (τ, ξ) y_obs = y_obs := by ext i; simp [mixtureGen, ξ]
    refine ⟨y_obs, ξ, hθ, hy.symm, ?_⟩
    rw [profileNuclearMap_eq_sInf Γ (mixtureGen n) y_obs ⟨ξ, hθ⟩]
    refine (csInf_le (⟨0, fun _ ⟨_, _, hv⟩ ↦ hv ▸ (profileNu_mem_Icc Γ _ _ _ _ _).1⟩ : BddBelow
      {v | ∃ ξ', (τ, ξ') ∈ mixtureParamSpace n ∧ v = profileNu Γ (mixtureGen n) y_obs τ ξ ξ'})
      ⟨ξ, hθ, rfl⟩).trans ?_
    rcases le_or_gt 1 α with h1α | hα1; · exact (profileNu_mem_Icc Γ _ y_obs τ ξ ξ).2.trans h1α
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_; let α' := (α + min 1 (α + ε)) / 2
      have h0v : 0 ≤ α := (mixtureTailF_mem_Icc M_tilde hτ_hat _ _ _).2.1.trans hM
      have hlt_m : α < min 1 (α + ε) := lt_min hα1 (lt_add_of_pos_right α hε)
      exact (reproMinLevel_le_of_mem ⟨by dsimp [α']; linarith,
        by dsimp [α']; linarith [min_le_left 1 (α + ε)]⟩
        ((hmem α' _ (τ, ξ) hθ).mpr (by rw [hy]; dsimp [α']; linarith))).trans_lt
        (by dsimp [α']; linarith [min_le_right 1 (α + ε)])
/-- Finite-sample coverage: `P{τ₀ ∈ mixtureConfidenceSet n τ_hat α (Y)} ≥ α` for `α ∈ [0, 1]`. -/
theorem corollary4_mixtureConfidenceSet_coverage {n τ₀} (M₀ : MA(n, τ₀)) {μ₀ σ₀}
    (hσ₀ : ∀ k, 0 < σ₀ k) {τ_hat} (hτ_hat : Measurable τ_hat) {Ω} [MeasurableSpace Ω]
    {P : Measure Ω} {U_rv : Ω → Euc(n)} (hU : HasLaw U_rv stdG(n) P) {α} (hα : α ∈ Icc (0 : ℝ) 1) :
    α ≤ P.real {ω | τ₀ ∈ mixtureConfidenceSet n τ_hat α (M₀.mixtureDataVec μ₀ σ₀ (U_rv ω))} := by
  let _ := hU.isProbabilityMeasure
  exact (theorem_T_a_mixture_ge M₀ hτ_hat hσ₀ hU hα).trans (measureReal_mono fun ω hω ↦
    ⟨M₀, by simpa only [mixtureBorelSet, mem_ofPred_eq, mixtureReconstruct_mixtureABC] using hω⟩)
/-! ### Monte-Carlo approximation `ℱ^s_{(τ, M̃_τ)} → ℱ_{(τ, M̃_τ)}` -/
/-- Monte-Carlo empirical conditional probability `𝒫_𝒱^s(k | a, b)` over `N` draws. -/
def mcCondTauProb {n τ} (M : MA(n, τ)) (τ_hat : Euc(n) → ℕ) {Ω} (U_seq : ℕ → Ω → Euc(n)) (N : ℕ)
    (ω : Ω) (a b : Fin τ → ℝ) (k : ℕ) : ℝ := (∑ j ∈ Finset.range N,
  if τ_hat (mixtureReconstruct M a b (mixtureC M (U_seq j ω))) = k then (1 : ℝ) else 0) / N
/-- Monte-Carlo empirical tail probability `ℱ^s_{(τ, M̃_τ)}(w | a, b)`. -/
def mcMixtureTailF {n τ} (M : MA(n, τ)) (τ_hat : Euc(n) → ℕ) {Ω} (U_seq : ℕ → Ω → Euc(n)) (N : ℕ)
    (ω : Ω) (a b : Fin τ → ℝ) (w : ℕ) : ℝ := ∑' k,
  if mcCondTauProb M τ_hat U_seq N ω a b w < mcCondTauProb M τ_hat U_seq N ω a b k
    then mcCondTauProb M τ_hat U_seq N ω a b k else 0
/-- Almost-sure convergence `mcCondTauProb → condTauProb` as `N → ∞` for each `k`. -/
theorem mcCondTauProb_tendsto_ae {n τ} (M : MA(n, τ)) {τ_hat} (hτ_hat : Measurable τ_hat) {Ω}
    [MeasurableSpace Ω] {P : Measure Ω} {U_seq : ℕ → Ω → Euc(n)}
    (hindep : Pairwise fun i j ↦ IndepFun (U_seq i) (U_seq j) P)
    (hlaw : ∀ j, HasLaw (U_seq j) stdG(n) P) (a b : Fin τ → ℝ) (k : ℕ) : ∀ᵐ ω ∂P,
      Tendsto (mcCondTauProb M τ_hat U_seq · ω a b k) atTop (𝓝 (condTauProb M τ_hat a b k)) := by
  let _ := (hlaw 0).isProbabilityMeasure
  let E_k : Set Euc(n) := {u | τ_hat (mixtureReconstruct M a b (mixtureC M u)) = k}
  have hE : MeasurableSet E_k := (hτ_hat.comp (by fun_prop)) (measurableSet_singleton k)
  let g := E_k.indicator fun _ ↦ (1 : ℝ); have hg : Measurable g := measurable_const.indicator hE
  have hslln := strong_law_ae_real (fun j ω ↦ g (U_seq j ω))
    (Integrable.of_mem_Icc 0 1 (hg.comp_aemeasurable (hlaw 0).aemeasurable)
      (Eventually.of_forall fun _ ↦ by dsimp [g, Set.indicator]; split_ifs <;> norm_num))
    (fun i j hij ↦ (hindep hij).comp hg hg) (fun j ↦ ((hlaw j).identDistrib (hlaw 0)).comp hg)
  have hmean : P[fun ω ↦ g (U_seq 0 ω)] = condTauProb M τ_hat a b k := by
    change ∫ ω, g (U_seq 0 ω) ∂P = condTauProb M τ_hat a b k
    rw [← integral_map (hlaw 0).aemeasurable hg.aestronglyMeasurable, (hlaw 0).map_eq,
      integral_indicator_const 1 hE, smul_eq_mul, mul_one]; rfl
  simpa only [hmean, show ∀ N ω, (∑ i ∈ Finset.range N, g (U_seq i ω)) / (N : ℝ) =
      mcCondTauProb M τ_hat U_seq N ω a b k from fun _ _ ↦ by
    dsimp [g, E_k, mcCondTauProb]; congr 1; simp [Set.indicator, Finset.sum_boole]] using hslln
/-- Almost-sure convergence `mcMixtureTailF → mixtureTailF` at every `w` without a positive tie. -/
theorem mcMixtureTailF_tendsto_ae {n τ} (M : MA(n, τ)) {τ_hat} (hτ_hat : Measurable τ_hat) {Ω}
    [MeasurableSpace Ω] {P : Measure Ω} {U_seq : ℕ → Ω → Euc(n)}
    (hindep : Pairwise fun i j ↦ IndepFun (U_seq i) (U_seq j) P)
    (hlaw : ∀ j, HasLaw (U_seq j) stdG(n) P) (a b : Fin τ → ℝ) (w : ℕ)
    (htie : ∀ k, k ≠ w → condTauProb M τ_hat a b k = condTauProb M τ_hat a b w →
      condTauProb M τ_hat a b w = 0) : ∀ᵐ ω ∂P,
      Tendsto (mcMixtureTailF M τ_hat U_seq · ω a b w) atTop (𝓝 (mixtureTailF M τ_hat a b w)) := by
  let _ := (hlaw 0).isProbabilityMeasure; set p := condTauProb M τ_hat a b
  let p_N := fun N ω k ↦ mcCondTauProb M τ_hat U_seq N ω a b k
  have hzero_all : ∀ᵐ ω ∂P, ∀ k, p k = 0 → ∀ N, p_N N ω k = 0 := ae_all_iff.mpr fun k ↦ by
    by_cases hk0 : p k = 0
    · let E_k : Set Euc(n) := {u | τ_hat (mixtureReconstruct M a b (mixtureC M u)) = k}
      have hE : MeasurableSet E_k := (hτ_hat.comp (by fun_prop)) (measurableSet_singleton k)
      have hae : ∀ᵐ ω ∂P, ∀ j, U_seq j ω ∉ E_k := ae_all_iff.mpr fun j ↦ by
        have hnull : P.real (U_seq j ⁻¹' E_k) = 0 :=
          (map_measureReal_apply_of_aemeasurable (hlaw j).aemeasurable hE).symm.trans
            (by rw [(hlaw j).map_eq]; exact hk0)
        rw [ae_iff]; convert (measureReal_eq_zero_iff).mp hnull using 2; ext; simp
      filter_upwards [hae] with ω hω _ N; simp only [p_N, mcCondTauProb, E_k, mem_ofPred_eq] at hω ⊢
      rw [Finset.sum_eq_zero (fun j _ ↦ by simp [hω j]), zero_div]
    · exact Eventually.of_forall fun _ h ↦ absurd h hk0
  filter_upwards [ae_all_iff.mpr fun k ↦ mcCondTauProb_tendsto_ae M hτ_hat hindep hlaw a b k,
    hzero_all] with ω hconv hzero
  rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨hp_sum, hp_one, _⟩ := condTauProb_pmf M hτ_hat a b
  let g : ℕ → ℝ := fun k ↦ if p w < p k then p k else 0
  have hg_sum := summable_ite_zero (fun _ ↦ measureReal_nonneg) hp_sum (p w < p ·)
  obtain ⟨K, hK_dist⟩ := Metric.tendsto_atTop.mp hp_sum.hasSum.tendsto_sum_nat (ε / 4) (by linarith)
  have hp_tail : (∑' i, p (i + K)) < ε / 4 := by
    have hK := hK_dist K le_rfl; rw [Real.dist_eq, abs_lt, hp_one] at hK
    linarith [hp_sum.sum_add_tsum_nat_add K, hK.1]
  have hg_tail : (∑' i, g (i + K)) < ε / 4 := ((hg_sum.comp_injective
    (add_left_injective K)).tsum_le_tsum (fun _ ↦ by dsimp [g]; split_ifs <;>
      first | exact measureReal_nonneg | exact le_rfl)
    (hp_sum.comp_injective (add_left_injective K))).trans_lt hp_tail
  have hlt_ev : ∀ {x y : ℝ} {u v : ℕ → ℝ}, x < y → Tendsto u atTop (𝓝 x) → Tendsto v atTop (𝓝 y) →
      ∀ᶠ N in atTop, u N < v N := fun hxy hu hv ↦
    ((hu.sub hv).eventually (gt_mem_nhds (sub_neg.mpr hxy))).mono fun _ ↦ sub_neg.mp
  let f : ℕ → ℕ → ℝ := fun k N ↦ if p_N N ω w < p_N N ω k then p_N N ω k else 0
  have hf_tend : ∀ k, Tendsto (f k) atTop (𝓝 (g k)) := fun k ↦ by
    by_cases hk0 : p k = 0
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun N ↦ ?_)
      have hnn : 0 ≤ p_N N ω w := by dsimp [p_N, mcCondTauProb]; positivity
      simp [f, g, hzero k hk0 N, hk0, not_lt.mpr hnn]
    · by_cases hkw : k = w; · subst hkw; simp [f, g]
      · rcases lt_or_gt_of_ne (fun h ↦ hk0 (h.trans (htie k hkw h))) with hlt | hgt
        · exact tendsto_const_nhds.congr' ((hlt_ev hlt (hconv k) (hconv w)).mono fun N hN ↦ by
            simp [f, g, p_N, not_lt.mpr hN.le, not_lt.mpr hlt.le])
        · rw [show g k = p k by simp [g, hgt]]; exact (hconv k).congr'
            ((hlt_ev hgt (hconv w) (hconv k)).mono fun N hN ↦ by simp only [f, p_N, hN, ↓reduceIte])
  have hsum_t : ∀ (u : ℕ → ℕ → ℝ) (v : ℕ → ℝ), (∀ k, Tendsto (u k) atTop (𝓝 (v k))) →
      Tendsto (fun N ↦ ∑ k ∈ Finset.range K, u k N) atTop (𝓝 (∑ k ∈ Finset.range K, v k)) :=
    fun u v huv ↦ Finset.induction_on (Finset.range K) (by simp)
      fun {a s} ha ih ↦ by simpa [Finset.sum_insert ha] using (huv a).add ih
  filter_upwards [Metric.tendsto_nhds.mp (hsum_t f g hf_tend) (ε / 4) (by linarith),
    Metric.tendsto_nhds.mp (hsum_t (fun k N ↦ p_N N ω k) p hconv) (ε / 4) (by linarith),
    eventually_ge_atTop 1] with N hfin hsd hN1
  have hpN_pmf : Summable (p_N N ω) ∧ ∑' k, p_N N ω k = 1 := by
    let F := (Finset.range N).image fun j ↦
      τ_hat (mixtureReconstruct M a b (mixtureC M (U_seq j ω)))
    have hz : ∀ k ∉ F, p_N N ω k = 0 := fun k hk ↦ by
      simp only [F, Finset.mem_image, Finset.mem_range, not_exists, not_and] at hk
      simp only [p_N, mcCondTauProb]
      rw [Finset.sum_eq_zero (fun j hj ↦ by simp [hk j (Finset.mem_range.mp hj)]), zero_div]
    refine ⟨summable_of_ne_finset_zero hz, (tsum_eq_sum hz).trans ?_⟩
    simp only [p_N, mcCondTauProb, ← Finset.sum_div]
    rw [div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (by omega)), Finset.sum_comm]
    have h1 : ∀ j ∈ Finset.range N, (∑ k ∈ F,
        if τ_hat (mixtureReconstruct M a b (mixtureC M (U_seq j ω))) = k then (1 : ℝ) else 0) = 1 :=
      fun j hj ↦ by rw [Finset.sum_ite_eq]; simp [F, Finset.mem_image.mpr ⟨j, hj, rfl⟩]
    rw [Finset.sum_congr rfl h1]; simp
  have hpN_nn : ∀ k, 0 ≤ p_N N ω k := fun _ ↦ by dsimp [p_N, mcCondTauProb]; positivity
  have hfN_sum := summable_ite_zero hpN_nn hpN_pmf.1 (p_N N ω w < p_N N ω ·)
  have hle_tail : (∑' i, f (i + K) N) ≤ ∑' i, p_N N ω (i + K) := (hfN_sum.comp_injective
    (add_left_injective K)).tsum_le_tsum (fun _ ↦ by dsimp [f]; split_ifs <;>
      first | exact hpN_nn _ | exact le_rfl) (hpN_pmf.1.comp_injective (add_left_injective K))
  have hmc_nn : (0 : ℝ) ≤ ∑' i, f (i + K) N := tsum_nonneg fun i ↦ by
    change 0 ≤ if p_N N ω w < p_N N ω (i + K) then p_N N ω (i + K) else 0
    split_ifs <;> simp [hpN_nn]
  have htr_nn : (0 : ℝ) ≤ ∑' i, g (i + K) := tsum_nonneg fun i ↦ by
    dsimp [g]; split_ifs <;> first | exact measureReal_nonneg | exact le_rfl
  have hf_sp : (∑' k, f k N) = (∑ k ∈ Finset.range K, f k N) + ∑' i, f (i + K) N :=
    (hfN_sum.sum_add_tsum_nat_add K).symm
  have hg_sp : (∑' k, g k) = (∑ k ∈ Finset.range K, g k) + ∑' i, g (i + K) :=
    (hg_sum.sum_add_tsum_nat_add K).symm
  have hpN_sp := hpN_pmf.2 ▸ (hpN_pmf.1.sum_add_tsum_nat_add K).symm
  have hp_sp := hp_one ▸ (hp_sum.sum_add_tsum_nat_add K).symm
  change dist (∑' k, f k N) (∑' k, g k) < ε; rw [Real.dist_eq, abs_lt] at hfin hsd ⊢
  constructor <;> linarith
/-! ### Non-vacuity witness for normal mixture inference -/
/-- Concrete `EuclideanSpace ℝ (Fin 4)` witness (`τ₀ = 2`, `μ₀ = ![0, 5]`, `σ₀ = ![1, 2]`). -/
theorem mixtureInference_fin_four_witness :
    let M₀ : MA(4, 2) := ⟨fun i ↦ if i.val < 2 then 0 else 1,
      fun k ↦ by fin_cases k; exacts [⟨⟨0, by omega⟩, by simp⟩, ⟨⟨2, by omega⟩, by simp⟩]⟩
    let μ₀ : Fin 2 → ℝ := ![0, 5]; let σ₀ : Fin 2 → ℝ := ![1, 2]
    IsMinimalMixtureParam M₀ μ₀ σ₀ ∧ (∃ s₁ s₂, 0 < s₁ ∧ s₁ ≤ s₂ ∧ ∀ k, s₁ ≤ σ₀ k ∧ σ₀ k ≤ s₂) ∧
      ∀ α ∈ Icc (0 : ℝ) 1, α ≤ (stdG(4)).real
        {u | 2 ∈ mixtureConfidenceSet 4 (fun _ ↦ 2) α (M₀.mixtureDataVec μ₀ σ₀ u)} := by
  intro M₀ μ₀ σ₀; have hmin := (isMinimalMixtureParam_iff_injective M₀ μ₀ σ₀).mpr
    ⟨fun k ↦ by fin_cases k <;> norm_num [σ₀],
      fun k₁ k₂ h ↦ by fin_cases k₁ <;> fin_cases k₂ <;> simp [μ₀, σ₀] at h ⊢⟩
  exact ⟨hmin, hmin.exists_sigma_bounds (by omega), fun α hα ↦
    corollary4_mixtureConfidenceSet_coverage M₀ (fun k ↦ by fin_cases k <;> norm_num [σ₀])
      measurable_const ⟨aemeasurable_id, Measure.map_id⟩ hα⟩
end Papers.arxiv_2206_06421
end
