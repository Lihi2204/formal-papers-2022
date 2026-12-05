module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Hassanlou, Ebrahim Abbasi, Mehdi
   Kanani Arpatapeh, Sepideh Nasresfahani, "Product-type operators between minimal M\"{o}bius
   invariant spaces and Zygmund type spaces", arXiv:2210.04336,
   https://arxiv.org/abs/2210.04336v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.CalkinAlgebra
public import Papers.arxiv_2210_04336.Boundedness
public import Papers.arxiv_2210_04336.RadialDilation

/-!
# Section 3: Boundary Limit Superiors and Essential-Norm Engines

This module develops the general machinery for Section 3 of Hassanlou, Abbasi, Kanani Arpatapeh,
and Nasresfahani, *"Product-type operators between minimal Möbius invariant spaces and Zygmund
type spaces"* (`arXiv:2210.04336v1`, `main.tex:318-410`):

* Boundary limit superior functionals `diskLimsup` ($\limsup_{|a| \to 1^-}$) and `phiLimsup`
  ($\limsup_{|\varphi(z)| \to 1^-}$), together with the paper's quantities `boundaryLimsupE`
  ($E_i$) and `boundaryLimsupCoeff` / `boundaryLimsupF` ($F_k$).
* Unconditional lower-bound engines `boundaryLimsupE_le_two_mul_normBound_mul_essentialNorm` and
  `boundaryLimsupCoeff_le_two_mul_interpNormBound_mul_essentialNorm`, proved for every compact
  operator $K : B_1 \to \mathcal{Z}_\alpha$ via a difference-subsequence compactness argument
  ($g_k - g_m$) that avoids assuming weak-null convergence of $f_{i,a}$ in $B_1$.
* Direct comparison `boundaryLimsupCoeff_le_sum_interpCoeff_mul_boundaryLimsupE` ($F_k \preceq
  \max E_j$).
* Upper-bound engine `essentialNorm_le_sum_lemma21Const_mul_boundaryLimsupCoeff` via the compact
  radial dilations $K_r : B_1 \to B_1$ from `RadialDilation.lean`.
-/

public section

namespace Papers.arxiv_2210_04336

open Complex Metric Set Filter Topology

noncomputable section

/-! ## Boundary Limit Superior Functionals on $\mathbb{D}$ -/

/-- Tail supremum $\sup \{ g(a) : a \in \mathbb{D},\, R < |a| \}$. -/
def diskTailSup (g : ℂ → ℝ) (R : ℝ) : ℝ :=
  sSup (g '' {a : ℂ | a ∈ ball (0 : ℂ) 1 ∧ R < ‖a‖})

/-- Boundary limit superior $\limsup_{|a| \to 1^-} g(a) = \inf_{R \in (0, 1)} \sup_{|a| > R} g(a)$.
-/
def diskLimsup (g : ℂ → ℝ) : ℝ :=
  sInf (diskTailSup g '' Ioo (0 : ℝ) 1)

/-- Tail supremum along $\varphi$:
$\sup \{ g(z) : z \in \mathbb{D},\, R < |\varphi(z)| \}$. -/
def phiTailSup (φ : ℂ → ℂ) (g : ℂ → ℝ) (R : ℝ) : ℝ :=
  sSup (g '' {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ R < ‖φ z‖})

/-- Boundary limit superior along $\varphi$:
$\limsup_{|\varphi(z)| \to 1^-} g(z) = \inf_{R \in (0, 1)} \sup_{|\varphi(z)| > R} g(z)$. -/
def phiLimsup (φ : ℂ → ℂ) (g : ℂ → ℝ) : ℝ :=
  sInf (phiTailSup φ g '' Ioo (0 : ℝ) 1)

theorem diskTailSup_def (g : ℂ → ℝ) (R : ℝ) :
    diskTailSup g R = sSup (g '' {a : ℂ | a ∈ ball (0 : ℂ) 1 ∧ R < ‖a‖}) := by
  rfl

theorem diskLimsup_def (g : ℂ → ℝ) :
    diskLimsup g = sInf (diskTailSup g '' Ioo (0 : ℝ) 1) := by
  rfl

theorem phiTailSup_def (φ : ℂ → ℂ) (g : ℂ → ℝ) (R : ℝ) :
    phiTailSup φ g R = sSup (g '' {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ R < ‖φ z‖}) := by
  rfl

theorem phiLimsup_def (φ : ℂ → ℂ) (g : ℂ → ℝ) :
    phiLimsup φ g = sInf (phiTailSup φ g '' Ioo (0 : ℝ) 1) := by
  rfl

private lemma exists_mem_ball_gt {R : ℝ} (hR : R < 1) :
    ∃ a : ℂ, a ∈ ball (0 : ℂ) 1 ∧ R < ‖a‖ := by
  let r : ℝ := max 0 ((R + 1) / 2)
  have hr0 : 0 ≤ r := le_max_left _ _
  have hr1 : r < 1 := max_lt zero_lt_one (by linarith)
  have hrR : R < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨(r : ℂ), ?_, ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0]
    exact hr1
  · rw [Complex.norm_of_nonneg hr0]
    exact hrR

theorem phiTailSup_nonneg (φ : ℂ → ℂ) {g : ℂ → ℝ}
    (hg0 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g z) (R : ℝ) :
    0 ≤ phiTailSup φ g R := by
  rw [phiTailSup_def]
  exact Real.sSup_nonneg (by rintro _ ⟨z, ⟨hz, _⟩, rfl⟩; exact hg0 z hz)

theorem phiTailSup_le {φ : ℂ → ℂ} {g : ℂ → ℝ} {R M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ z ∈ ball (0 : ℂ) 1, R < ‖φ z‖ → g z ≤ M) :
    phiTailSup φ g R ≤ M := by
  rw [phiTailSup_def]
  exact Real.sSup_le (by rintro _ ⟨z, ⟨hz, hφz⟩, rfl⟩; exact hM z hz hφz) hM0

theorem le_phiTailSup {φ : ℂ → ℂ} {g : ℂ → ℝ} {R : ℝ}
    (hbdd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, g z ≤ M)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hφz : R < ‖φ z‖) :
    g z ≤ phiTailSup φ g R := by
  rcases hbdd with ⟨M, hM⟩
  rw [phiTailSup_def]
  refine le_csSup ⟨M, ?_⟩ ⟨z, ⟨hz, hφz⟩, rfl⟩
  rintro _ ⟨w, ⟨hw, _⟩, rfl⟩
  exact hM w hw

theorem phiTailSup_anti (φ : ℂ → ℂ) {g : ℂ → ℝ}
    (hg0 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g z)
    (hbdd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, g z ≤ M)
    {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    phiTailSup φ g R₂ ≤ phiTailSup φ g R₁ := by
  refine phiTailSup_le (phiTailSup_nonneg φ hg0 R₁) fun z hz hφz ↦ ?_
  exact le_phiTailSup hbdd hz (lt_of_le_of_lt hR hφz)

theorem phiLimsup_nonneg (φ : ℂ → ℂ) {g : ℂ → ℝ}
    (hg0 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g z) :
    0 ≤ phiLimsup φ g := by
  rw [phiLimsup_def]
  exact Real.sInf_nonneg (by rintro _ ⟨R, -, rfl⟩; exact phiTailSup_nonneg φ hg0 R)

theorem phiLimsup_le_phiTailSup (φ : ℂ → ℂ) {g : ℂ → ℝ}
    (hg0 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g z) {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) 1) :
    phiLimsup φ g ≤ phiTailSup φ g R := by
  rw [phiLimsup_def]
  refine csInf_le ⟨0, ?_⟩ ⟨R, hR, rfl⟩
  rintro _ ⟨r, -, rfl⟩
  exact phiTailSup_nonneg φ hg0 r

theorem le_phiLimsup_of_forall_phiTailSup (φ : ℂ → ℂ) {g : ℂ → ℝ} {c : ℝ}
    (hc : ∀ R ∈ Ioo (0 : ℝ) 1, c ≤ phiTailSup φ g R) :
    c ≤ phiLimsup φ g := by
  rw [phiLimsup_def]
  have hne : (phiTailSup φ g '' Ioo (0 : ℝ) 1).Nonempty :=
    ⟨phiTailSup φ g (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  refine le_csInf hne ?_
  rintro _ ⟨R, hR, rfl⟩
  exact hc R hR

theorem phiLimsup_le_of_forall_lt_one (φ : ℂ → ℂ) {g : ℂ → ℝ}
    (hg0 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g z) {M : ℝ} (hM0 : 0 ≤ M)
    (h : ∃ R < 1, ∀ z ∈ ball (0 : ℂ) 1, R < ‖φ z‖ → g z ≤ M) :
    phiLimsup φ g ≤ M := by
  rcases h with ⟨R, hR1, hR⟩
  let R' : ℝ := max (1 / 2) ((R + 1) / 2)
  have hR'_mem : R' ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) (by linarith)⟩
  have hRR' : R < R' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  exact (phiLimsup_le_phiTailSup φ hg0 hR'_mem).trans
    (phiTailSup_le hM0 fun z hz hφz ↦ hR z hz (hRR'.trans hφz))

theorem exists_phiTailSup_lt (φ : ℂ → ℂ) {g : ℂ → ℝ}
    (hg0 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g z) {ε : ℝ} (hε : 0 < ε) :
    ∃ R ∈ Ioo (0 : ℝ) 1, phiTailSup φ g R < phiLimsup φ g + ε := by
  have hbdd : BddBelow (phiTailSup φ g '' Ioo (0 : ℝ) 1) :=
    ⟨0, by rintro _ ⟨R, -, rfl⟩; exact phiTailSup_nonneg φ hg0 R⟩
  have hne : (phiTailSup φ g '' Ioo (0 : ℝ) 1).Nonempty :=
    ⟨phiTailSup φ g (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hlt : phiLimsup φ g < phiLimsup φ g + ε := by linarith
  rw [phiLimsup_def] at hlt
  obtain ⟨y, ⟨R, hR, rfl⟩, hy⟩ := (csInf_lt_iff hbdd hne).mp hlt
  exact ⟨R, hR, hy⟩

theorem phiLimsup_mono (φ : ℂ → ℂ) {g₁ g₂ : ℂ → ℝ}
    (hg₁ : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g₁ z)
    (hg₂ : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g₂ z)
    (hbdd₂ : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, g₂ z ≤ M)
    (hle : ∀ z ∈ ball (0 : ℂ) 1, g₁ z ≤ g₂ z) :
    phiLimsup φ g₁ ≤ phiLimsup φ g₂ := by
  refine le_phiLimsup_of_forall_phiTailSup φ fun R hR ↦ ?_
  refine (phiLimsup_le_phiTailSup φ hg₁ hR).trans ?_
  refine phiTailSup_le (phiTailSup_nonneg φ hg₂ R) fun z hz hφz ↦ ?_
  exact (hle z hz).trans (le_phiTailSup hbdd₂ hz hφz)

theorem phiLimsup_const_mul (φ : ℂ → ℂ) {c : ℝ} (hc : 0 ≤ c) {g : ℂ → ℝ}
    (hg0 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g z)
    (hbdd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, g z ≤ M) :
    phiLimsup φ (fun z ↦ c * g z) = c * phiLimsup φ g := by
  have hcg0 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ c * g z := fun z hz ↦ mul_nonneg hc (hg0 z hz)
  rcases hbdd with ⟨M, hM⟩
  have hbdd_c : ∃ M' : ℝ, ∀ z ∈ ball (0 : ℂ) 1, c * g z ≤ M' :=
    ⟨c * M, fun z hz ↦ mul_le_mul_of_nonneg_left (hM z hz) hc⟩
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · have h0 : phiLimsup φ (fun _ ↦ (0 : ℝ)) ≤ 0 :=
        phiLimsup_le_of_forall_lt_one φ (fun _ _ ↦ le_refl 0) (le_refl 0)
          ⟨0, zero_lt_one, fun _ _ _ ↦ le_refl 0⟩
      simpa using h0.trans (by linarith)
    · obtain ⟨R, hR, hlt⟩ := exists_phiTailSup_lt φ hg0 (div_pos hε hc_pos)
      refine (phiLimsup_le_phiTailSup φ hcg0 hR).trans ?_
      have h1 : phiTailSup φ (fun z ↦ c * g z) R ≤ c * phiTailSup φ g R := by
        refine phiTailSup_le (mul_nonneg hc (phiTailSup_nonneg φ hg0 R)) fun z hz hφz ↦ ?_
        exact mul_le_mul_of_nonneg_left (le_phiTailSup ⟨M, hM⟩ hz hφz) hc
      calc
        phiTailSup φ (fun z ↦ c * g z) R ≤ c * phiTailSup φ g R := h1
        _ ≤ c * (phiLimsup φ g + ε / c) := mul_le_mul_of_nonneg_left hlt.le hc
        _ = c * phiLimsup φ g + ε := by field_simp [hc_pos.ne']
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · rw [zero_mul]
      exact phiLimsup_nonneg φ hcg0
    · refine le_phiLimsup_of_forall_phiTailSup φ fun R hR ↦ ?_
      rw [← le_div_iff₀' hc_pos]
      refine (phiLimsup_le_phiTailSup φ hg0 hR).trans ?_
      refine phiTailSup_le (div_nonneg (phiTailSup_nonneg φ hcg0 R) hc) fun z hz hφz ↦ ?_
      rw [le_div_iff₀' hc_pos]
      exact le_phiTailSup hbdd_c hz hφz

theorem phiLimsup_add_le (φ : ℂ → ℂ) {g₁ g₂ : ℂ → ℝ}
    (hg₁ : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g₁ z)
    (hg₂ : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g₂ z)
    (hbdd₁ : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, g₁ z ≤ M)
    (hbdd₂ : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, g₂ z ≤ M) :
    phiLimsup φ (fun z ↦ g₁ z + g₂ z) ≤ phiLimsup φ g₁ + phiLimsup φ g₂ := by
  have hg12 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g₁ z + g₂ z :=
    fun z hz ↦ add_nonneg (hg₁ z hz) (hg₂ z hz)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨R₁, hR₁, hlt₁⟩ := exists_phiTailSup_lt φ hg₁ (half_pos hε)
  obtain ⟨R₂, hR₂, hlt₂⟩ := exists_phiTailSup_lt φ hg₂ (half_pos hε)
  let R : ℝ := max R₁ R₂
  have hR_mem : R ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hR₁.1 (le_max_left _ _), max_lt hR₁.2 hR₂.2⟩
  refine (phiLimsup_le_phiTailSup φ hg12 hR_mem).trans ?_
  have h1 : phiTailSup φ g₁ R ≤ phiTailSup φ g₁ R₁ :=
    phiTailSup_anti φ hg₁ hbdd₁ (le_max_left _ _)
  have h2 : phiTailSup φ g₂ R ≤ phiTailSup φ g₂ R₂ :=
    phiTailSup_anti φ hg₂ hbdd₂ (le_max_right _ _)
  have hsum : phiTailSup φ (fun z ↦ g₁ z + g₂ z) R ≤ phiTailSup φ g₁ R + phiTailSup φ g₂ R := by
    refine phiTailSup_le (add_nonneg (phiTailSup_nonneg φ hg₁ R) (phiTailSup_nonneg φ hg₂ R))
      fun z hz hφz ↦ ?_
    exact add_le_add (le_phiTailSup hbdd₁ hz hφz) (le_phiTailSup hbdd₂ hz hφz)
  linarith

theorem phiLimsup_sum_le (φ : ℂ → ℂ) {ι : Type*} (s : Finset ι) (g : ι → ℂ → ℝ)
    (hg0 : ∀ i ∈ s, ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g i z)
    (hbdd : ∀ i ∈ s, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, g i z ≤ M) :
    phiLimsup φ (fun z ↦ ∑ i ∈ s, g i z) ≤ ∑ i ∈ s, phiLimsup φ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact phiLimsup_le_of_forall_lt_one φ (fun _ _ ↦ le_refl 0) (le_refl 0)
      ⟨0, zero_lt_one, fun _ _ _ ↦ le_refl 0⟩
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hgt0 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ ∑ i ∈ t, g i z := fun z hz ↦
      Finset.sum_nonneg fun i hi ↦ hg0 i (Finset.mem_insert_of_mem hi) z hz
    have hbdd_t : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ∑ i ∈ t, g i z ≤ M := by
      have hall : ∀ i : ι, ∃ M : ℝ, i ∈ t → ∀ z ∈ ball (0 : ℂ) 1, g i z ≤ M := fun i ↦
        if hi : i ∈ t then
          let ⟨M, hM⟩ := hbdd i (Finset.mem_insert_of_mem hi)
          ⟨M, fun _ ↦ hM⟩
        else ⟨0, fun h ↦ (hi h).elim⟩
      choose M hM using hall
      exact ⟨∑ i ∈ t, M i, fun z hz ↦ Finset.sum_le_sum fun i hi ↦ hM i hi z hz⟩
    have h1 := phiLimsup_add_le φ (hg0 a (Finset.mem_insert_self a t)) hgt0
      (hbdd a (Finset.mem_insert_self a t)) hbdd_t
    have h2 := ih (fun i hi ↦ hg0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hbdd i (Finset.mem_insert_of_mem hi))
    linarith

theorem phiLimsup_eq_zero_iff (φ : ℂ → ℂ) {g : ℂ → ℝ}
    (hg0 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g z)
    (hbdd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, g z ≤ M) :
    phiLimsup φ g = 0 ↔
      ∀ ε > 0, ∃ R < 1, ∀ z ∈ ball (0 : ℂ) 1, R < ‖φ z‖ → g z ≤ ε := by
  constructor
  · intro h0 ε hε
    obtain ⟨R, hR, hlt⟩ := exists_phiTailSup_lt φ hg0 hε
    rw [h0, zero_add] at hlt
    exact ⟨R, hR.2, fun z hz hφz ↦ (le_phiTailSup hbdd hz hφz).trans hlt.le⟩
  · intro h
    refine le_antisymm ?_ (phiLimsup_nonneg φ hg0)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    exact phiLimsup_le_of_forall_lt_one φ hg0 hε.le (h ε hε)

/-- Sequential realization of `phiLimsup φ g` when `0 < phiLimsup φ g`: there exists a sequence
$z_n \in \mathbb{D}$ with $|\varphi(z_n)| \to 1$ and $g(z_n) \to \limsup_{|\varphi(z)| \to 1} g(z)$.
-/
theorem exists_seq_tendsto_phiLimsup {φ : ℂ → ℂ}
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {g : ℂ → ℝ}
    (hg0 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g z)
    (hbdd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, g z ≤ M)
    (hpos : 0 < phiLimsup φ g) :
    ∃ z : ℕ → ℂ, (∀ n, z n ∈ ball (0 : ℂ) 1) ∧
      Tendsto (fun n ↦ ‖φ (z n)‖) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ g (z n)) atTop (𝓝 (phiLimsup φ g)) := by
  have hstep : ∀ n : ℕ, ∃ w : ℂ, w ∈ ball (0 : ℂ) 1 ∧
      1 - 1 / ((n : ℝ) + 2) < ‖φ w‖ ∧
      phiLimsup φ g - 1 / ((n : ℝ) + 2) < g w := by
    intro n
    let R : ℝ := 1 - 1 / ((n : ℝ) + 2)
    have hR_mem : R ∈ Ioo (0 : ℝ) 1 := by
      dsimp only [R]
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
      have hdiv_le : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
        exact one_div_le_one_div_of_le (by norm_num) hn
      exact ⟨by linarith, by linarith⟩
    have hle : phiLimsup φ g ≤ phiTailSup φ g R := phiLimsup_le_phiTailSup φ hg0 hR_mem
    have hlt_sSup : phiLimsup φ g - 1 / ((n : ℝ) + 2) <
        sSup (g '' {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ R < ‖φ z‖}) := by
      have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
      rw [← phiTailSup_def]
      linarith
    have hne : (g '' {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ R < ‖φ z‖}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hzero : phiTailSup φ g R = 0 := by rw [phiTailSup_def, hempty, Real.sSup_empty]
      linarith
    obtain ⟨y, ⟨w, ⟨hw, hφw⟩, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne hlt_sSup
    exact ⟨w, hw, hφw, hy⟩
  choose z hz_ball hz_φ hz_g using hstep
  refine ⟨z, hz_ball, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) (h := fun _ ↦ (1 : ℝ)) ?_ tendsto_const_nhds
      (Eventually.of_forall fun n ↦ (hz_φ n).le)
      (Eventually.of_forall fun n ↦ (mem_ball_zero_iff.mp (hφ_maps (hz_ball n))).le)
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1
    simpa using tendsto_const_nhds.sub hinv
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR_mem, hR_lt⟩ := exists_phiTailSup_lt φ hg0 hε
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / (1 - R))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / ε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hn1 : (N₁ : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
    have hn2 : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
    have h1R_pos : 0 < 1 - R := sub_pos.mpr hR_mem.2
    have hinv1 : 1 / ((n : ℝ) + 2) < 1 - R := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (N₁ : ℝ) * (1 - R) := (div_lt_iff₀ h1R_pos).mp hN₁
      nlinarith
    have hinv2 : 1 / ((n : ℝ) + 2) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h2 : 1 < (N₂ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₂
      nlinarith
    have hφ_gt : R < ‖φ (z n)‖ := by linarith [hz_φ n]
    have hupper : g (z n) < phiLimsup φ g + ε :=
      (le_phiTailSup hbdd (hz_ball n) hφ_gt).trans_lt hR_lt
    have hlower : phiLimsup φ g - ε < g (z n) := by linarith [hz_g n]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

theorem diskTailSup_eq_phiTailSup_id (g : ℂ → ℝ) (R : ℝ) :
    diskTailSup g R = phiTailSup id g R := by
  rfl

theorem diskLimsup_eq_phiLimsup_id (g : ℂ → ℝ) :
    diskLimsup g = phiLimsup id g := by
  rfl

theorem diskLimsup_nonneg {g : ℂ → ℝ} (hg0 : ∀ a ∈ ball (0 : ℂ) 1, 0 ≤ g a) :
    0 ≤ diskLimsup g :=
  phiLimsup_nonneg id hg0

theorem diskLimsup_eq_zero_iff {g : ℂ → ℝ}
    (hg0 : ∀ a ∈ ball (0 : ℂ) 1, 0 ≤ g a)
    (hbdd : ∃ M : ℝ, ∀ a ∈ ball (0 : ℂ) 1, g a ≤ M) :
    diskLimsup g = 0 ↔
      ∀ ε > 0, ∃ R < 1, ∀ a ∈ ball (0 : ℂ) 1, R < ‖a‖ → g a ≤ ε :=
  phiLimsup_eq_zero_iff id hg0 hbdd

/-! ## Section 3 Quantities $E_i$ and $F_k$ (`main.tex:324`) -/

/-- The test-function boundary limit superior
$E_i = \limsup_{|a| \to 1^-} \|T^m_{u,v,\varphi} f_{i,a}\|_{\mathcal{Z}_\alpha}$ (`main.tex:324`).
-/
def boundaryLimsupE (α : ℝ) (m : ℕ) (u v φ : ℂ → ℂ) (i : ℕ) : ℝ :=
  diskLimsup (fun a ↦ zygmundNorm α (genStevicSharmaFun m u v φ (testFun i a)))

/-- Generic coefficient boundary limit superior
$\limsup_{|\varphi(z)| \to 1^-} \frac{(1 - |z|^2)^\alpha |C_k(z)|}{(1 - |\varphi(z)|^2)^k}$. -/
def boundaryLimsupCoeff (α : ℝ) (φ : ℂ → ℂ) (C : ℕ → ℂ → ℂ) (k : ℕ) : ℝ :=
  phiLimsup φ (fun z ↦ (1 - ‖z‖ ^ 2) ^ α * ‖C k z‖ / (1 - ‖φ z‖ ^ 2) ^ k)

/-- The coefficient boundary limit superior
$F_k = \limsup_{|\varphi(z)| \to 1^-} \frac{(1 - |z|^2)^\alpha |I_k(z)|}{(1 - |\varphi(z)|^2)^k}$
(`main.tex:324`). -/
def boundaryLimsupF (α : ℝ) (m : ℕ) (u v φ : ℂ → ℂ) (k : ℕ) : ℝ :=
  boundaryLimsupCoeff α φ (coeffI m u v φ) k

theorem boundaryLimsupE_def (α : ℝ) (m : ℕ) (u v φ : ℂ → ℂ) (i : ℕ) :
    boundaryLimsupE α m u v φ i =
      diskLimsup (fun a ↦ zygmundNorm α (genStevicSharmaFun m u v φ (testFun i a))) := by
  rfl

theorem boundaryLimsupCoeff_def (α : ℝ) (φ : ℂ → ℂ) (C : ℕ → ℂ → ℂ) (k : ℕ) :
    boundaryLimsupCoeff α φ C k =
      phiLimsup φ (fun z ↦ (1 - ‖z‖ ^ 2) ^ α * ‖C k z‖ / (1 - ‖φ z‖ ^ 2) ^ k) := by
  rfl

theorem boundaryLimsupF_def (α : ℝ) (m : ℕ) (u v φ : ℂ → ℂ) (k : ℕ) :
    boundaryLimsupF α m u v φ k =
      boundaryLimsupCoeff α φ (coeffI m u v φ) k := by
  rfl

theorem boundaryLimsupE_nonneg (α : ℝ) (m : ℕ) (u v φ : ℂ → ℂ) (i : ℕ) :
    0 ≤ boundaryLimsupE α m u v φ i := by
  refine diskLimsup_nonneg fun a _ ↦ ?_
  rw [zygmundNorm_def]
  have hsemi : 0 ≤ zygmundSeminorm α (genStevicSharmaFun m u v φ (testFun i a)) := by
    rw [zygmundSeminorm_def]
    refine Real.iSup_nonneg fun w ↦ ?_
    have h1w : 0 ≤ 1 - ‖(w : ℂ)‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp w.2, norm_nonneg (w : ℂ)]
    exact mul_nonneg (Real.rpow_nonneg h1w α) (norm_nonneg _)
  linarith [norm_nonneg (genStevicSharmaFun m u v φ (testFun i a) 0),
    norm_nonneg (deriv (genStevicSharmaFun m u v φ (testFun i a)) 0)]

theorem boundaryLimsupCoeff_nonneg (α : ℝ) {φ : ℂ → ℂ}
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (C : ℕ → ℂ → ℂ) (k : ℕ) :
    0 ≤ boundaryLimsupCoeff α φ C k := by
  refine phiLimsup_nonneg φ fun z hz ↦ ?_
  have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have h1φ : 0 ≤ 1 - ‖φ z‖ ^ 2 := by
    nlinarith [mem_ball_zero_iff.mp (hφ_maps hz), norm_nonneg (φ z)]
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg h1z α) (norm_nonneg _)) (pow_nonneg h1φ k)

theorem boundaryLimsupF_nonneg (α : ℝ) (m : ℕ) {u v φ : ℂ → ℂ}
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (k : ℕ) :
    0 ≤ boundaryLimsupF α m u v φ k :=
  boundaryLimsupCoeff_nonneg α hφ_maps (coeffI m u v φ) k

theorem boundaryLimsupE_eq_diskLimsup_norm_clm {α : ℝ} {m : ℕ} {u v φ : ℂ → ℂ}
    (hT : IsBoundedGenStevicSharma α m u v φ) (i : ℕ) :
    boundaryLimsupE α m u v φ i =
      diskLimsup (fun a ↦ ‖genStevicSharmaCLM hT (testFun i a)‖) := by
  rw [boundaryLimsupE_def]
  congr 1
  funext a
  exact zygmundNorm_genStevicSharmaFun_eq_norm_clm hT (testFun i a)

/-! ## Pointwise Vanishing of $T^m_{u,v,\varphi}(f_{j,a})$ as $|a| \to 1^-$ -/

private lemma tendsto_iteratedDeriv_testFun_zero_at_point {j : ℕ} (hj : 0 < j) (k : ℕ)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) {a : ℕ → ℂ}
    (ha_ball : ∀ n, a n ∈ ball (0 : ℂ) 1)
    (ha_norm : Tendsto (fun n ↦ ‖a n‖) atTop (𝓝 1)) :
    Tendsto (fun n ↦ iteratedDeriv k (testFun j (a n)) w) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hw_cb : w ∈ closedBall (0 : ℂ) ‖w‖ := mem_closedBall_zero_iff.mpr (le_refl _)
  have h1w : 0 < (1 - ‖w‖) ^ (j + k) := pow_pos (sub_pos.mpr hw_lt) (j + k)
  refine squeeze_zero (fun n ↦ norm_nonneg _)
    (fun n ↦ norm_iteratedDeriv_testFun_le_of_mem_closedBall j k hw_lt (ha_ball n) hw_cb) ?_
  have h1a : Tendsto (fun n ↦ (1 - ‖a n‖ ^ 2) ^ j) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n ↦ 1 - ‖a n‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (ha_norm.pow 2)
    simpa [zero_pow hj.ne'] using hsq.pow j
  simpa using (h1a.const_mul ‖ascPochhammer j k‖).div_const ((1 - ‖w‖) ^ (j + k))

private lemma tendsto_genStevicSharmaFun_testFun_zero_at_zero {m j : ℕ} (hj : 0 < j)
    {u v φ : ℂ → ℂ} (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {a : ℕ → ℂ} (ha_ball : ∀ n, a n ∈ ball (0 : ℂ) 1)
    (ha_norm : Tendsto (fun n ↦ ‖a n‖) atTop (𝓝 1)) :
    Tendsto (fun n ↦ genStevicSharmaFun m u v φ (testFun j (a n)) 0) atTop (𝓝 0) := by
  have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hφ0 : φ 0 ∈ ball (0 : ℂ) 1 := hφ_maps hz0
  simp_rw [genStevicSharmaFun_apply_of_mem _ _ _ _ _ hz0]
  have h0 : Tendsto (fun n ↦ (testFun j (a n)) (φ 0)) atTop (𝓝 0) := by
    simpa [iteratedDeriv_zero] using
      tendsto_iteratedDeriv_testFun_zero_at_point hj 0 hφ0 ha_ball ha_norm
  have hm := tendsto_iteratedDeriv_testFun_zero_at_point hj m hφ0 ha_ball ha_norm
  simpa using (h0.const_mul (u 0)).add (hm.const_mul (v 0))

private lemma tendsto_deriv_genStevicSharmaFun_testFun_zero_at_zero {m j : ℕ} (hj : 0 < j)
    {u v φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {a : ℕ → ℂ} (ha_ball : ∀ n, a n ∈ ball (0 : ℂ) 1)
    (ha_norm : Tendsto (fun n ↦ ‖a n‖) atTop (𝓝 1)) :
    Tendsto (fun n ↦ deriv (genStevicSharmaFun m u v φ (testFun j (a n))) 0) atTop (𝓝 0) := by
  have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hφ0 : φ 0 ∈ ball (0 : ℂ) 1 := hφ_maps hz0
  simp_rw [fun n ↦ deriv_genStevicSharmaFun_zero m hu hv hφ hφ_maps
    (testFun j (a n)).differentiableOn]
  have h0 : Tendsto (fun n ↦ (testFun j (a n)) (φ 0)) atTop (𝓝 0) := by
    simpa [iteratedDeriv_zero] using
      tendsto_iteratedDeriv_testFun_zero_at_point hj 0 hφ0 ha_ball ha_norm
  have h1 : Tendsto (fun n ↦ deriv (testFun j (a n)) (φ 0)) atTop (𝓝 0) := by
    simpa [iteratedDeriv_one] using
      tendsto_iteratedDeriv_testFun_zero_at_point hj 1 hφ0 ha_ball ha_norm
  have hm := tendsto_iteratedDeriv_testFun_zero_at_point hj m hφ0 ha_ball ha_norm
  have hm1 := tendsto_iteratedDeriv_testFun_zero_at_point hj (m + 1) hφ0 ha_ball ha_norm
  simpa using (((h0.const_mul (deriv u 0)).add (h1.const_mul (u 0 * deriv φ 0))).add
    (hm.const_mul (deriv v 0))).add (hm1.const_mul (v 0 * deriv φ 0))

private lemma tendsto_iteratedDeriv_two_genStevicSharmaFun_testFun_zero {m j : ℕ} (hj : 0 < j)
    {u v φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    {a : ℕ → ℂ} (ha_ball : ∀ n, a n ∈ ball (0 : ℂ) 1)
    (ha_norm : Tendsto (fun n ↦ ‖a n‖) atTop (𝓝 1)) :
    Tendsto (fun n ↦ iteratedDeriv 2 (genStevicSharmaFun m u v φ (testFun j (a n))) z)
      atTop (𝓝 0) := by
  have hφz : φ z ∈ ball (0 : ℂ) 1 := hφ_maps hz
  simp_rw [fun n ↦ iteratedDeriv_two_genStevicSharmaFun_of_mem m hu hv hφ hφ_maps
    (testFun j (a n)).differentiableOn hz]
  have h0 : Tendsto (fun n ↦ (testFun j (a n)) (φ z)) atTop (𝓝 0) := by
    simpa [iteratedDeriv_zero] using
      tendsto_iteratedDeriv_testFun_zero_at_point hj 0 hφz ha_ball ha_norm
  have h1 : Tendsto (fun n ↦ deriv (testFun j (a n)) (φ z)) atTop (𝓝 0) := by
    simpa [iteratedDeriv_one] using
      tendsto_iteratedDeriv_testFun_zero_at_point hj 1 hφz ha_ball ha_norm
  have h2 := tendsto_iteratedDeriv_testFun_zero_at_point hj 2 hφz ha_ball ha_norm
  have hm := tendsto_iteratedDeriv_testFun_zero_at_point hj m hφz ha_ball ha_norm
  have hm1 := tendsto_iteratedDeriv_testFun_zero_at_point hj (m + 1) hφz ha_ball ha_norm
  have hm2 := tendsto_iteratedDeriv_testFun_zero_at_point hj (m + 2) hφz ha_ball ha_norm
  have hA := (h0.const_mul (iteratedDeriv 2 u z)).add
    ((h1.const_mul (2 * deriv u z * deriv φ z + u z * iteratedDeriv 2 φ z)).add
      (h2.const_mul (u z * deriv φ z ^ 2)))
  have hB := (hm.const_mul (iteratedDeriv 2 v z)).add
    ((hm1.const_mul (2 * deriv v z * deriv φ z + v z * iteratedDeriv 2 φ z)).add
      (hm2.const_mul (v z * deriv φ z ^ 2)))
  simpa [add_assoc] using hA.add hB

/-! ## General Lower-Bound Engines for $\|T^m_{u,v,\varphi}\|_e$ -/

/-- **General Lower-Bound Engine for $E_j$** (`main.tex:327-338`):
For any bounded operator $T^m_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$ and any $j \ge 1$,
$$E_j \le 2 B_j \|T^m_{u,v,\varphi}\|_e,$$
where $B_j = \mathrm{testFunNormBound}(j)$.
Proved unconditionally for every compact operator $K : B_1 \to \mathcal{Z}_\alpha$ using a
convergent subsequence $K(f_{j, a_k}) \to h$ and the differences $f_{j, a_k} - f_{j, a_n}$. -/
theorem boundaryLimsupE_le_two_mul_normBound_mul_essentialNorm {α : ℝ} {m j : ℕ} (hj : 0 < j)
    {u v φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hT : IsBoundedGenStevicSharma α m u v φ) :
    boundaryLimsupE α m u v φ j ≤
      2 * testFunNormBound j * (genStevicSharmaCLM hT).essentialNorm := by
  let T := genStevicSharmaCLM hT
  have hE_nonneg : 0 ≤ boundaryLimsupE α m u v φ j := boundaryLimsupE_nonneg α m u v φ j
  rcases eq_or_lt_of_le hE_nonneg with hE0 | hE_pos
  · rw [← hE0]
    exact mul_nonneg (mul_nonneg zero_le_two (testFunNormBound_pos j).le) T.essentialNorm_nonneg
  · have h2B_pos : 0 < 2 * testFunNormBound j := by positivity [testFunNormBound_pos j]
    rw [← div_le_iff₀' h2B_pos, ContinuousLinearMap.le_essentialNorm_iff]
    intro K hK
    rw [div_le_iff₀' h2B_pos]
    have hbdd : ∃ M : ℝ, ∀ a ∈ ball (0 : ℂ) 1, ‖T (testFun j a)‖ ≤ M := by
      refine ⟨‖T‖ * testFunNormBound j, fun a _ ↦ ?_⟩
      exact (T.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_testFun_le j a) (norm_nonneg T))
    have hE_eq : boundaryLimsupE α m u v φ j =
        phiLimsup id (fun a ↦ ‖T (testFun j a)‖) := by
      rw [boundaryLimsupE_eq_diskLimsup_norm_clm hT j, diskLimsup_eq_phiLimsup_id]
    rw [hE_eq] at hE_pos ⊢
    obtain ⟨a, ha_ball, ha_norm, ha_lim⟩ :=
      exists_seq_tendsto_phiLimsup (mapsTo_id _) (fun _ _ ↦ norm_nonneg _) hbdd hE_pos
    obtain ⟨C, hC_comp, hC_sub⟩ := hK.image_closedBall_subset_compact (testFunNormBound j)
    have hKa_mem : ∀ n, K (testFun j (a n)) ∈ C := fun n ↦
      hC_sub ⟨testFun j (a n), mem_closedBall_zero_iff.mpr (norm_testFun_le j (a n)), rfl⟩
    obtain ⟨h, _, σ, hσ_mono, hK_lim⟩ := hC_comp.tendsto_subseq hKa_mem
    let b : ℕ → ℂ := a ∘ σ
    have hb_ball : ∀ k, b k ∈ ball (0 : ℂ) 1 := fun k ↦ ha_ball (σ k)
    have hb_norm : Tendsto (fun k ↦ ‖b k‖) atTop (𝓝 1) := ha_norm.comp hσ_mono.tendsto_atTop
    have hb_Tlim : Tendsto (fun k ↦ ‖T (testFun j (b k))‖) atTop
        (𝓝 (phiLimsup id (fun a ↦ ‖T (testFun j a)‖))) :=
      ha_lim.comp hσ_mono.tendsto_atTop
    have hstep : ∀ k : ℕ, ‖T (testFun j (b k))‖ ≤
        2 * testFunNormBound j * ‖T - K‖ + ‖K (testFun j (b k)) - h‖ := by
      intro k
      have hpoint : ∀ z ∈ ball (0 : ℂ) 1,
          ‖T (testFun j (b k)) 0‖ + ‖deriv (T (testFun j (b k))) 0‖ +
            (1 - ‖z‖ ^ 2) ^ α * ‖iteratedDeriv 2 (T (testFun j (b k))) z‖ ≤
            2 * testFunNormBound j * ‖T - K‖ + ‖K (testFun j (b k)) - h‖ := by
        intro z hz
        have hdiff_le : ∀ n : ℕ,
            ‖T (testFun j (b k)) 0 - T (testFun j (b n)) 0‖ +
              ‖deriv (T (testFun j (b k))) 0 - deriv (T (testFun j (b n))) 0‖ +
              (1 - ‖z‖ ^ 2) ^ α *
                ‖iteratedDeriv 2 (T (testFun j (b k))) z -
                  iteratedDeriv 2 (T (testFun j (b n))) z‖ ≤
              2 * testFunNormBound j * ‖T - K‖ +
                ‖K (testFun j (b k)) - K (testFun j (b n))‖ := by
          intro n
          let ukn : MinimalMoebiusSpace := testFun j (b k) - testFun j (b n)
          have hukn_norm : ‖ukn‖ ≤ 2 * testFunNormBound j := by
            calc
              ‖testFun j (b k) - testFun j (b n)‖
                  ≤ ‖testFun j (b k)‖ + ‖testFun j (b n)‖ := norm_sub_le _ _
              _ ≤ testFunNormBound j + testFunNormBound j :=
                    add_le_add (norm_testFun_le j (b k)) (norm_testFun_le j (b n))
              _ = 2 * testFunNormBound j := by ring
          have hTu_eq : T ukn = T (testFun j (b k)) - T (testFun j (b n)) := map_sub T _ _
          have h0 : T ukn 0 = T (testFun j (b k)) 0 - T (testFun j (b n)) 0 := by
            rw [hTu_eq]; rfl
          have h1 : deriv (T ukn) 0 =
              deriv (T (testFun j (b k))) 0 - deriv (T (testFun j (b n))) 0 := by
            have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
            have hf1 : DifferentiableAt ℂ (T (testFun j (b k)) : ℂ → ℂ) 0 :=
              ((T (testFun j (b k))).analyticOnNhd 0 hz0).differentiableAt
            have hf2 : DifferentiableAt ℂ (T (testFun j (b n)) : ℂ → ℂ) 0 :=
              ((T (testFun j (b n))).analyticOnNhd 0 hz0).differentiableAt
            rw [hTu_eq]
            change deriv ((T (testFun j (b k)) : ℂ → ℂ) - (T (testFun j (b n)) : ℂ → ℂ)) 0 = _
            exact deriv_sub hf1 hf2
          have h2 : iteratedDeriv 2 (T ukn) z =
              iteratedDeriv 2 (T (testFun j (b k))) z -
                iteratedDeriv 2 (T (testFun j (b n))) z := by
            have hf1 : ContDiffAt ℂ 2 (T (testFun j (b k)) : ℂ → ℂ) z :=
              ((T (testFun j (b k))).analyticOnNhd z hz).contDiffAt
            have hf2 : ContDiffAt ℂ 2 (T (testFun j (b n)) : ℂ → ℂ) z :=
              ((T (testFun j (b n))).analyticOnNhd z hz).contDiffAt
            rw [hTu_eq]
            change iteratedDeriv 2
              ((T (testFun j (b k)) : ℂ → ℂ) - (T (testFun j (b n)) : ℂ → ℂ)) z = _
            exact iteratedDeriv_sub hf1 hf2
          have hsemi_le : (1 - ‖z‖ ^ 2) ^ α * ‖iteratedDeriv 2 (T ukn) z‖ ≤ (T ukn).seminorm :=
            (T ukn).mul_norm_iteratedDeriv_two_le_seminorm hz
          have hnorm_Tu : ‖T ukn‖ ≤
              2 * testFunNormBound j * ‖T - K‖ +
                ‖K (testFun j (b k)) - K (testFun j (b n))‖ := by
            have hdecomp : T ukn = (T - K) ukn + (K (testFun j (b k)) - K (testFun j (b n))) := by
              simp only [ukn, sub_apply, map_sub]
              abel
            calc
              ‖T ukn‖ ≤ ‖(T - K) ukn‖ + ‖K (testFun j (b k)) - K (testFun j (b n))‖ := by
                rw [hdecomp]; exact norm_add_le _ _
              _ ≤ ‖T - K‖ * ‖ukn‖ + ‖K (testFun j (b k)) - K (testFun j (b n))‖ :=
                add_le_add ((T - K).le_opNorm ukn) le_rfl
              _ ≤ ‖T - K‖ * (2 * testFunNormBound j) +
                    ‖K (testFun j (b k)) - K (testFun j (b n))‖ :=
                add_le_add (mul_le_mul_of_nonneg_left hukn_norm (norm_nonneg _)) le_rfl
              _ = 2 * testFunNormBound j * ‖T - K‖ +
                    ‖K (testFun j (b k)) - K (testFun j (b n))‖ := by ring
          rw [← h0, ← h1, ← h2]
          calc
            ‖T ukn 0‖ + ‖deriv (T ukn) 0‖ +
                (1 - ‖z‖ ^ 2) ^ α * ‖iteratedDeriv 2 (T ukn) z‖
                ≤ ‖T ukn 0‖ + ‖deriv (T ukn) 0‖ + (T ukn).seminorm := by linarith
            _ = ‖T ukn‖ := ((T ukn).norm_eq).symm
            _ ≤ 2 * testFunNormBound j * ‖T - K‖ +
                  ‖K (testFun j (b k)) - K (testFun j (b n))‖ := hnorm_Tu
        have hTcoe : ∀ n, (T (testFun j (b n)) : ℂ → ℂ) =
            genStevicSharmaFun m u v φ (testFun j (b n)) :=
          fun n ↦ coe_genStevicSharmaCLM_eq hT (testFun j (b n))
        have hlim0 : Tendsto (fun n ↦ T (testFun j (b n)) 0) atTop (𝓝 0) := by
          simp_rw [fun n ↦ congr_fun (hTcoe n) 0]
          exact tendsto_genStevicSharmaFun_testFun_zero_at_zero hj hφ_maps hb_ball hb_norm
        have hlim1 : Tendsto (fun n ↦ deriv (T (testFun j (b n))) 0) atTop (𝓝 0) := by
          simp_rw [fun n ↦ congr_arg (fun F : ℂ → ℂ ↦ deriv F 0) (hTcoe n)]
          exact tendsto_deriv_genStevicSharmaFun_testFun_zero_at_zero hj hu hv hφ hφ_maps
            hb_ball hb_norm
        have hlim2 : Tendsto (fun n ↦ iteratedDeriv 2 (T (testFun j (b n))) z) atTop (𝓝 0) := by
          simp_rw [fun n ↦ congr_arg (fun F : ℂ → ℂ ↦ iteratedDeriv 2 F z) (hTcoe n)]
          exact tendsto_iteratedDeriv_two_genStevicSharmaFun_testFun_zero hj hu hv hφ hφ_maps hz
            hb_ball hb_norm
        have hLHS_lim : Tendsto (fun n ↦
            ‖T (testFun j (b k)) 0 - T (testFun j (b n)) 0‖ +
              ‖deriv (T (testFun j (b k))) 0 - deriv (T (testFun j (b n))) 0‖ +
              (1 - ‖z‖ ^ 2) ^ α *
                ‖iteratedDeriv 2 (T (testFun j (b k))) z -
                  iteratedDeriv 2 (T (testFun j (b n))) z‖)
            atTop (𝓝 (‖T (testFun j (b k)) 0‖ + ‖deriv (T (testFun j (b k))) 0‖ +
              (1 - ‖z‖ ^ 2) ^ α * ‖iteratedDeriv 2 (T (testFun j (b k))) z‖)) := by
          have ht0 : Tendsto (fun n ↦ ‖T (testFun j (b k)) 0 - T (testFun j (b n)) 0‖)
              atTop (𝓝 ‖T (testFun j (b k)) 0‖) := by
            simpa using (tendsto_const_nhds.sub hlim0).norm
          have ht1 : Tendsto (fun n ↦ ‖deriv (T (testFun j (b k))) 0 -
              deriv (T (testFun j (b n))) 0‖) atTop (𝓝 ‖deriv (T (testFun j (b k))) 0‖) := by
            simpa using (tendsto_const_nhds.sub hlim1).norm
          have ht2 : Tendsto (fun n ↦ (1 - ‖z‖ ^ 2) ^ α *
              ‖iteratedDeriv 2 (T (testFun j (b k))) z -
                iteratedDeriv 2 (T (testFun j (b n))) z‖)
              atTop (𝓝 ((1 - ‖z‖ ^ 2) ^ α * ‖iteratedDeriv 2 (T (testFun j (b k))) z‖)) := by
            simpa using ((tendsto_const_nhds.sub hlim2).norm).const_mul ((1 - ‖z‖ ^ 2) ^ α)
          exact (ht0.add ht1).add ht2
        have hK_lim' : Tendsto (fun n ↦ K (testFun j (b n))) atTop (𝓝 h) := hK_lim
        have hRHS_lim : Tendsto (fun n ↦
            2 * testFunNormBound j * ‖T - K‖ +
              ‖K (testFun j (b k)) - K (testFun j (b n))‖)
            atTop (𝓝 (2 * testFunNormBound j * ‖T - K‖ + ‖K (testFun j (b k)) - h‖)) := by
          exact tendsto_const_nhds.add (tendsto_const_nhds.sub hK_lim').norm
        exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Eventually.of_forall hdiff_le)
      have hsemi : (T (testFun j (b k))).seminorm ≤
          2 * testFunNormBound j * ‖T - K‖ + ‖K (testFun j (b k)) - h‖ -
            ‖T (testFun j (b k)) 0‖ - ‖deriv (T (testFun j (b k))) 0‖ := by
        refine (T (testFun j (b k))).seminorm_le_of_forall_mem_ball fun z hz ↦ ?_
        linarith [hpoint z hz]
      rw [(T (testFun j (b k))).norm_eq]
      linarith
    have hK_lim' : Tendsto (fun k ↦ K (testFun j (b k))) atTop (𝓝 h) := hK_lim
    have hRHS_k : Tendsto (fun k ↦
        2 * testFunNormBound j * ‖T - K‖ + ‖K (testFun j (b k)) - h‖)
        atTop (𝓝 (2 * testFunNormBound j * ‖T - K‖)) := by
      have hsub0 : Tendsto (fun k ↦ ‖K (testFun j (b k)) - h‖) atTop (𝓝 0) := by
        simpa using (hK_lim'.sub (tendsto_const_nhds (x := h))).norm
      simpa using tendsto_const_nhds.add hsub0
    exact le_of_tendsto_of_tendsto hb_Tlim hRHS_k (Eventually.of_forall hstep)

/-- **General Lower-Bound Engine for $F_k$** (`main.tex:339-350`):
If $(T^m_{u,v,\varphi} f)''(z) = \sum_{k \in S} C_k(z) f^{(k)}(\varphi(z))$ on $\mathbb{D}$ and
$T^m_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$ is bounded, then for every $i \in S$,
$$\limsup_{|\varphi(z)| \to 1^-} \frac{(1 - |z|^2)^\alpha |C_i(z)|}{(1 - |\varphi(z)|^2)^i}
  \le 2 M_{S, i} \|T^m_{u,v,\varphi}\|_e,$$
where $M_{S, i} = \mathrm{interpTestFunNormBound}(1, S, i)$. -/
theorem boundaryLimsupCoeff_le_two_mul_interpNormBound_mul_essentialNorm {α : ℝ} {m : ℕ}
    {u v φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (S : Finset ℕ) (C : ℕ → ℂ → ℂ)
    (hderiv2 : ∀ (f : MinimalMoebiusSpace) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      iteratedDeriv 2 (genStevicSharmaFun m u v φ f) z =
        ∑ k ∈ S, C k z * iteratedDeriv k f (φ z))
    (hT : IsBoundedGenStevicSharma α m u v φ)
    {i : ℕ} (hi : i ∈ S)
    (hbdd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ / (1 - ‖φ z‖ ^ 2) ^ i ≤ M) :
    boundaryLimsupCoeff α φ C i ≤
      2 * interpTestFunNormBound zero_lt_one S i * (genStevicSharmaCLM hT).essentialNorm := by
  let T := genStevicSharmaCLM hT
  let M : ℝ := interpTestFunNormBound zero_lt_one S i
  have hM_pos : 0 < M := interpTestFunNormBound_pos zero_lt_one S i
  have hF_nonneg : 0 ≤ boundaryLimsupCoeff α φ C i := boundaryLimsupCoeff_nonneg α hφ_maps C i
  rcases eq_or_lt_of_le hF_nonneg with hF0 | hF_pos
  · rw [← hF0]
    exact mul_nonneg (mul_nonneg zero_le_two hM_pos.le) T.essentialNorm_nonneg
  · have h2M_pos : 0 < 2 * M := by positivity
    rw [← div_le_iff₀' h2M_pos, ContinuousLinearMap.le_essentialNorm_iff]
    intro K hK
    rw [div_le_iff₀' h2M_pos]
    have hg0 : ∀ z ∈ ball (0 : ℂ) 1,
        0 ≤ (1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ / (1 - ‖φ z‖ ^ 2) ^ i := fun z hz ↦ by
      have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
      have h1φ : 0 ≤ 1 - ‖φ z‖ ^ 2 := by
        nlinarith [mem_ball_zero_iff.mp (hφ_maps hz), norm_nonneg (φ z)]
      exact div_nonneg (mul_nonneg (Real.rpow_nonneg h1z α) (norm_nonneg _)) (pow_nonneg h1φ i)
    rw [boundaryLimsupCoeff_def] at hF_pos ⊢
    obtain ⟨z, hz_ball, hz_φ, hz_lim⟩ := exists_seq_tendsto_phiLimsup hφ_maps hg0 hbdd hF_pos
    let g : ℕ → MinimalMoebiusSpace := fun n ↦ interpTestFun zero_lt_one S i (φ (z n))
    obtain ⟨B, hB_comp, hB_sub⟩ := hK.image_closedBall_subset_compact M
    have hKg_mem : ∀ n, K (g n) ∈ B := fun n ↦
      hB_sub ⟨g n, mem_closedBall_zero_iff.mpr (norm_interpTestFun_le zero_lt_one S i (φ (z n))),
        rfl⟩
    obtain ⟨h, _, σ, hσ_mono, hK_lim⟩ := hB_comp.tendsto_subseq hKg_mem
    let w : ℕ → ℂ := z ∘ σ
    let g' : ℕ → MinimalMoebiusSpace := g ∘ σ
    have hw_ball : ∀ k, w k ∈ ball (0 : ℂ) 1 := fun k ↦ hz_ball (σ k)
    have hw_φ : Tendsto (fun k ↦ ‖φ (w k)‖) atTop (𝓝 1) := hz_φ.comp hσ_mono.tendsto_atTop
    have hw_lim : Tendsto (fun k ↦
        (1 - ‖w k‖ ^ 2) ^ α * ‖C i (w k)‖ / (1 - ‖φ (w k)‖ ^ 2) ^ i)
        atTop (𝓝 (phiLimsup φ (fun z ↦ (1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ / (1 - ‖φ z‖ ^ 2) ^ i))) :=
      hz_lim.comp hσ_mono.tendsto_atTop
    have hstep : ∀ k : ℕ,
        (1 - ‖w k‖ ^ 2) ^ α * ‖C i (w k)‖ * ‖φ (w k)‖ ^ i / (1 - ‖φ (w k)‖ ^ 2) ^ i ≤
          2 * M * ‖T - K‖ + ‖K (g' k) - h‖ := by
      intro k
      have hpt_le : ∀ n : ℕ,
          (1 - ‖w k‖ ^ 2) ^ α *
            ‖iteratedDeriv 2 (T (g' k)) (w k) - iteratedDeriv 2 (T (g' n)) (w k)‖ ≤
            2 * M * ‖T - K‖ + ‖K (g' k) - K (g' n)‖ := by
        intro n
        let ukn : MinimalMoebiusSpace := g' k - g' n
        have hukn_norm : ‖ukn‖ ≤ 2 * M := by
          calc
            ‖g' k - g' n‖ ≤ ‖g' k‖ + ‖g' n‖ := norm_sub_le _ _
            _ ≤ M + M := add_le_add (norm_interpTestFun_le _ _ _ _) (norm_interpTestFun_le _ _ _ _)
            _ = 2 * M := by ring
        have hTu_eq : T ukn = T (g' k) - T (g' n) := map_sub T _ _
        have h2 : iteratedDeriv 2 (T ukn) (w k) =
            iteratedDeriv 2 (T (g' k)) (w k) - iteratedDeriv 2 (T (g' n)) (w k) := by
          have hf1 : ContDiffAt ℂ 2 (T (g' k) : ℂ → ℂ) (w k) :=
            ((T (g' k)).analyticOnNhd (w k) (hw_ball k)).contDiffAt
          have hf2 : ContDiffAt ℂ 2 (T (g' n) : ℂ → ℂ) (w k) :=
            ((T (g' n)).analyticOnNhd (w k) (hw_ball k)).contDiffAt
          rw [hTu_eq]
          change iteratedDeriv 2 ((T (g' k) : ℂ → ℂ) - (T (g' n) : ℂ → ℂ)) (w k) = _
          exact iteratedDeriv_sub hf1 hf2
        have hdecomp : T ukn = (T - K) ukn + (K (g' k) - K (g' n)) := by
          simp only [ukn, sub_apply, map_sub]
          abel
        calc
          (1 - ‖w k‖ ^ 2) ^ α *
              ‖iteratedDeriv 2 (T (g' k)) (w k) - iteratedDeriv 2 (T (g' n)) (w k)‖
              = (1 - ‖w k‖ ^ 2) ^ α * ‖iteratedDeriv 2 (T ukn) (w k)‖ := by rw [h2]
          _ ≤ ‖T ukn‖ := (T ukn).mul_norm_iteratedDeriv_two_le_norm (hw_ball k)
          _ ≤ ‖(T - K) ukn‖ + ‖K (g' k) - K (g' n)‖ := by rw [hdecomp]; exact norm_add_le _ _
          _ ≤ ‖T - K‖ * ‖ukn‖ + ‖K (g' k) - K (g' n)‖ :=
                add_le_add ((T - K).le_opNorm ukn) le_rfl
          _ ≤ ‖T - K‖ * (2 * M) + ‖K (g' k) - K (g' n)‖ :=
                add_le_add (mul_le_mul_of_nonneg_left hukn_norm (norm_nonneg _)) le_rfl
          _ = 2 * M * ‖T - K‖ + ‖K (g' k) - K (g' n)‖ := by ring
      have hlim_n : Tendsto (fun n ↦ iteratedDeriv 2 (T (g' n)) (w k)) atTop (𝓝 0) := by
        have heq : ∀ n, iteratedDeriv 2 (T (g' n)) (w k) =
            ∑ r ∈ Finset.range ((S.erase i).card + 1),
              interpCoeff zero_lt_one S i r *
                iteratedDeriv 2 (genStevicSharmaFun m u v φ (testFun (1 + r) (φ (w n)))) (w k) := by
          intro n
          have hTcoe : (T (g' n) : ℂ → ℂ) = genStevicSharmaFun m u v φ (g' n) :=
            coe_genStevicSharmaCLM_eq hT (g' n)
          rw [hTcoe]
          have hgn : g' n = interpTestFun zero_lt_one S i (φ (w n)) := rfl
          rw [hgn, interpTestFun_eq_sum zero_lt_one S i (φ (w n)),
            iteratedDeriv_two_genStevicSharmaFun_sum m hu hv hφ hφ_maps _ _ _ (hw_ball k)]
        simp_rw [heq]
        have hterm : ∀ r : ℕ, Tendsto (fun n ↦ interpCoeff zero_lt_one S i r *
            iteratedDeriv 2 (genStevicSharmaFun m u v φ (testFun (1 + r) (φ (w n)))) (w k))
            atTop (𝓝 0) := fun r ↦ by
          have hr_pos : 0 < 1 + r := by omega
          have ht := tendsto_iteratedDeriv_two_genStevicSharmaFun_testFun_zero (m := m) hr_pos hu hv
            hφ hφ_maps (hw_ball k) (fun n ↦ hφ_maps (hw_ball n)) hw_φ
          simpa using ht.const_mul (interpCoeff zero_lt_one S i r)
        induction (Finset.range ((S.erase i).card + 1)) using Finset.induction_on with
        | empty =>
          simp
        | @insert r s hr ih =>
          simp_rw [Finset.sum_insert hr]
          simpa using (hterm r).add ih
      have hLHS_n : Tendsto (fun n ↦
          (1 - ‖w k‖ ^ 2) ^ α *
            ‖iteratedDeriv 2 (T (g' k)) (w k) - iteratedDeriv 2 (T (g' n)) (w k)‖)
          atTop (𝓝 ((1 - ‖w k‖ ^ 2) ^ α * ‖iteratedDeriv 2 (T (g' k)) (w k)‖)) := by
        simpa using ((tendsto_const_nhds.sub hlim_n).norm).const_mul ((1 - ‖w k‖ ^ 2) ^ α)
      have hK_lim' : Tendsto (fun n ↦ K (g' n)) atTop (𝓝 h) := hK_lim
      have hRHS_n : Tendsto (fun n ↦ 2 * M * ‖T - K‖ + ‖K (g' k) - K (g' n)‖)
          atTop (𝓝 (2 * M * ‖T - K‖ + ‖K (g' k) - h‖)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.sub hK_lim').norm
      have hbound_k := le_of_tendsto_of_tendsto hLHS_n hRHS_n (Eventually.of_forall hpt_le)
      have hlow := weighted_coeff_mul_norm_pow_le_seminorm_interpTestFun α m hφ_maps S C
        hderiv2 hi (hw_ball k)
      rw [← coe_genStevicSharmaCLM_eq hT (interpTestFun zero_lt_one S i (φ (w k)))] at hlow
      exact hlow.trans hbound_k
    have hLHS_k : Tendsto (fun k ↦
        (1 - ‖w k‖ ^ 2) ^ α * ‖C i (w k)‖ * ‖φ (w k)‖ ^ i / (1 - ‖φ (w k)‖ ^ 2) ^ i)
        atTop (𝓝 (phiLimsup φ (fun z ↦ (1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ / (1 - ‖φ z‖ ^ 2) ^ i))) := by
      have hrewrite : (fun k ↦
          (1 - ‖w k‖ ^ 2) ^ α * ‖C i (w k)‖ * ‖φ (w k)‖ ^ i / (1 - ‖φ (w k)‖ ^ 2) ^ i) =
          fun k ↦ ((1 - ‖w k‖ ^ 2) ^ α * ‖C i (w k)‖ / (1 - ‖φ (w k)‖ ^ 2) ^ i) *
            ‖φ (w k)‖ ^ i := by
        funext k; ring
      rw [hrewrite]
      simpa using hw_lim.mul (hw_φ.pow i)
    have hK_lim' : Tendsto (fun k ↦ K (g' k)) atTop (𝓝 h) := hK_lim
    have hRHS_k : Tendsto (fun k ↦ 2 * M * ‖T - K‖ + ‖K (g' k) - h‖)
        atTop (𝓝 (2 * M * ‖T - K‖)) := by
      have hsub0 : Tendsto (fun k ↦ ‖K (g' k) - h‖) atTop (𝓝 0) := by
        simpa using (hK_lim'.sub (tendsto_const_nhds (x := h))).norm
      simpa using tendsto_const_nhds.add hsub0
    exact le_of_tendsto_of_tendsto hLHS_k hRHS_k (Eventually.of_forall hstep)

/-! ## Direct Comparison $F_i \preceq \sum_r |c_r| E_{1+r}$ (`main.tex:385-393`) -/

/-- Direct comparison between $F_i$ and the test-function boundary limits $E_{1+r}$:
$$\limsup_{|\varphi(z)| \to 1^-} \frac{(1 - |z|^2)^\alpha |C_i(z)|}{(1 - |\varphi(z)|^2)^i}
  \le \sum_{r=0}^{|S \setminus \{i\}|} |c_r^{S,1,i}| E_{1+r}.$$ -/
theorem boundaryLimsupCoeff_le_sum_interpCoeff_mul_boundaryLimsupE {α : ℝ} {m : ℕ}
    {u v φ : ℂ → ℂ}
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (S : Finset ℕ) (C : ℕ → ℂ → ℂ)
    (hderiv2 : ∀ (f : MinimalMoebiusSpace) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      iteratedDeriv 2 (genStevicSharmaFun m u v φ f) z =
        ∑ k ∈ S, C k z * iteratedDeriv k f (φ z))
    (hT : IsBoundedGenStevicSharma α m u v φ)
    {i : ℕ} (hi : i ∈ S) :
    boundaryLimsupCoeff α φ C i ≤
      ∑ r ∈ Finset.range ((S.erase i).card + 1),
        ‖interpCoeff zero_lt_one S i r‖ * boundaryLimsupE α m u v φ (1 + r) := by
  let T := genStevicSharmaCLM hT
  have hRHS_nonneg : 0 ≤ ∑ r ∈ Finset.range ((S.erase i).card + 1),
      ‖interpCoeff zero_lt_one S i r‖ * boundaryLimsupE α m u v φ (1 + r) :=
    Finset.sum_nonneg fun r _ ↦
      mul_nonneg (norm_nonneg _) (boundaryLimsupE_nonneg α m u v φ (1 + r))
  have hg0 : ∀ z ∈ ball (0 : ℂ) 1,
      0 ≤ (1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ / (1 - ‖φ z‖ ^ 2) ^ i := fun z hz ↦ by
    have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    have h1φ : 0 ≤ 1 - ‖φ z‖ ^ 2 := by
      nlinarith [mem_ball_zero_iff.mp (hφ_maps hz), norm_nonneg (φ z)]
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg h1z α) (norm_nonneg _)) (pow_nonneg h1φ i)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let W : ℝ := 1 + ∑ r ∈ Finset.range ((S.erase i).card + 1), ‖interpCoeff zero_lt_one S i r‖
  have hW_pos : 0 < W := by
    dsimp only [W]
    have hsum : 0 ≤ ∑ r ∈ Finset.range ((S.erase i).card + 1), ‖interpCoeff zero_lt_one S i r‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  let η : ℝ := ε / (2 * W)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hR_exists : ∀ r : ℕ, ∃ R ∈ Ioo (0 : ℝ) 1,
      diskTailSup (fun a ↦ ‖T (testFun (1 + r) a)‖) R <
        boundaryLimsupE α m u v φ (1 + r) + η := by
    intro r
    have hEq := boundaryLimsupE_eq_diskLimsup_norm_clm hT (1 + r)
    rw [hEq, diskLimsup_eq_phiLimsup_id]
    exact exists_phiTailSup_lt id (fun _ _ ↦ norm_nonneg _) hη_pos
  choose Rr hRr_mem hRr_lt using hR_exists
  let R₀ : ℝ := (Finset.range ((S.erase i).card + 1)).sup'
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)) Rr
  have hR₀_mem : R₀ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · have h0 : 0 ∈ Finset.range ((S.erase i).card + 1) :=
        Finset.mem_range.mpr (Nat.succ_pos _)
      exact lt_of_lt_of_le (hRr_mem 0).1 (Finset.le_sup' Rr h0)
    · refine (Finset.sup'_lt_iff _).mpr fun r _ ↦ (hRr_mem r).2
  let Ssum : ℝ := ∑ r ∈ Finset.range ((S.erase i).card + 1),
    ‖interpCoeff zero_lt_one S i r‖ * (boundaryLimsupE α m u v φ (1 + r) + η)
  have hSsum_le : Ssum ≤ (∑ r ∈ Finset.range ((S.erase i).card + 1),
      ‖interpCoeff zero_lt_one S i r‖ * boundaryLimsupE α m u v φ (1 + r)) + ε / 2 := by
    dsimp only [Ssum]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hη_mul : (∑ r ∈ Finset.range ((S.erase i).card + 1),
        ‖interpCoeff zero_lt_one S i r‖) * η ≤ ε / 2 := by
      have hsum_le_W : (∑ r ∈ Finset.range ((S.erase i).card + 1),
          ‖interpCoeff zero_lt_one S i r‖) ≤ W := by
        dsimp only [W]; linarith
      calc
        (∑ r ∈ Finset.range ((S.erase i).card + 1), ‖interpCoeff zero_lt_one S i r‖) * η
            ≤ W * (ε / (2 * W)) := mul_le_mul_of_nonneg_right hsum_le_W hη_pos.le
        _ = ε / 2 := by field_simp [hW_pos.ne']
    linarith
  have hSsum_nonneg : 0 ≤ Ssum := Finset.sum_nonneg fun r _ ↦
    mul_nonneg (norm_nonneg _) (by linarith [boundaryLimsupE_nonneg α m u v φ (1 + r)])
  have hR_pick : ∃ R ∈ Ioo (0 : ℝ) 1, R₀ ≤ R ∧
      Ssum / R ^ i ≤ (∑ r ∈ Finset.range ((S.erase i).card + 1),
        ‖interpCoeff zero_lt_one S i r‖ * boundaryLimsupE α m u v φ (1 + r)) + ε := by
    have htend : Tendsto (fun t : ℝ ↦ Ssum / t ^ i) (𝓝[<] 1) (𝓝 Ssum) := by
      have h1 : Tendsto (fun t : ℝ ↦ t ^ i) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ) ^ i)) :=
        ((continuous_pow i : Continuous fun t : ℝ ↦ t ^ i).continuousAt
          (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      rw [one_pow] at h1
      have hdiv : Tendsto (fun t : ℝ ↦ Ssum / t ^ i) (𝓝[<] (1 : ℝ)) (𝓝 (Ssum / 1)) :=
        tendsto_const_nhds.div h1 one_ne_zero
      simpa only [div_one] using hdiv
    have hlt : Ssum < (∑ r ∈ Finset.range ((S.erase i).card + 1),
        ‖interpCoeff zero_lt_one S i r‖ * boundaryLimsupE α m u v φ (1 + r)) + ε := by
      linarith
    have hev1 : ∀ᶠ t in 𝓝[<] (1 : ℝ),
        Ssum / t ^ i < (∑ r ∈ Finset.range ((S.erase i).card + 1),
          ‖interpCoeff zero_lt_one S i r‖ * boundaryLimsupE α m u v φ (1 + r)) + ε :=
      htend.eventually (gt_mem_nhds hlt)
    have hev2 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo R₀ 1 :=
      Ioo_mem_nhdsLT hR₀_mem.2
    obtain ⟨R, hR1, hR2⟩ := (hev1.and hev2).exists
    exact ⟨R, ⟨hR₀_mem.1.trans hR2.1, hR2.2⟩, hR2.1.le, hR1.le⟩
  obtain ⟨R, hR_mem, hR₀_le, hR_div⟩ := hR_pick
  refine (phiLimsup_le_phiTailSup φ hg0 hR_mem).trans ?_
  refine (phiTailSup_le (div_nonneg hSsum_nonneg (pow_nonneg hR_mem.1.le i))
    fun z hz hφz ↦ ?_).trans hR_div
  have hRpow_pos : 0 < R ^ i := pow_pos hR_mem.1 i
  rw [le_div_iff₀ hRpow_pos]
  have hpow_le : R ^ i ≤ ‖φ z‖ ^ i := pow_le_pow_left₀ hR_mem.1.le hφz.le i
  have h1 : (1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ / (1 - ‖φ z‖ ^ 2) ^ i * R ^ i ≤
      (1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ * ‖φ z‖ ^ i / (1 - ‖φ z‖ ^ 2) ^ i := by
    calc
      (1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ / (1 - ‖φ z‖ ^ 2) ^ i * R ^ i
          ≤ (1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ / (1 - ‖φ z‖ ^ 2) ^ i * ‖φ z‖ ^ i :=
            mul_le_mul_of_nonneg_left hpow_le (hg0 z hz)
      _ = (1 - ‖z‖ ^ 2) ^ α * ‖C i z‖ * ‖φ z‖ ^ i / (1 - ‖φ z‖ ^ 2) ^ i := by ring
  have h2 := weighted_coeff_mul_norm_pow_le_seminorm_interpTestFun α m hφ_maps S C hderiv2 hi hz
  have h3 := weighted_iteratedDeriv_two_genStevicSharmaFun_le_norm_clm hT
    (interpTestFun zero_lt_one S i (φ z)) hz
  have h4 : ‖T (interpTestFun zero_lt_one S i (φ z))‖ ≤ Ssum := by
    rw [interpTestFun_eq_sum zero_lt_one S i (φ z), map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
    rw [map_smul, norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hRr_lt_φz : Rr r < ‖φ z‖ :=
      lt_of_le_of_lt (le_trans (Finset.le_sup' Rr hr) hR₀_le) hφz
    have hbdd_r : ∃ M : ℝ, ∀ a ∈ ball (0 : ℂ) 1, ‖T (testFun (1 + r) a)‖ ≤ M :=
      ⟨‖T‖ * testFunNormBound (1 + r), fun a _ ↦
        (T.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (norm_testFun_le (1 + r) a) (norm_nonneg T))⟩
    have hle_tail : ‖T (testFun (1 + r) (φ z))‖ ≤
        diskTailSup (fun a ↦ ‖T (testFun (1 + r) a)‖) (Rr r) :=
      le_phiTailSup (φ := id) hbdd_r (hφ_maps hz) hRr_lt_φz
    exact hle_tail.trans (hRr_lt r).le
  exact (h1.trans (h2.trans h3)).trans h4

/-! ## General Upper-Bound Engine via Compact Radial Dilations $K_r$ (`main.tex:351-409`) -/

/-- **General Upper-Bound Engine for $\|T^m_{u,v,\varphi}\|_e$** (`main.tex:351-409`):
If $(T^m_{u,v,\varphi} f)''(z) = \sum_{k \in S} C_k(z) f^{(k)}(\varphi(z))$ on $\mathbb{D}$ and
$T^m_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$ is bounded with uniformly bounded weighted
coefficients $\sup_{z \in \mathbb{D}} \frac{(1 - |z|^2)^\alpha |C_k(z)|}{(1 - |\varphi(z)|^2)^k}
< \infty$ for all $k \in S$, then
$$\|T^m_{u,v,\varphi}\|_e \le \sum_{k \in S} 2 C_k^{(2.1)}
  \limsup_{|\varphi(z)| \to 1^-} \frac{(1 - |z|^2)^\alpha |C_k(z)|}{(1 - |\varphi(z)|^2)^k}.$$ -/
theorem essentialNorm_le_sum_lemma21Const_mul_boundaryLimsupCoeff {α : ℝ} {m : ℕ}
    {u v φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (S : Finset ℕ) (C : ℕ → ℂ → ℂ)
    (hderiv2 : ∀ (f : MinimalMoebiusSpace) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      iteratedDeriv 2 (genStevicSharmaFun m u v φ f) z =
        ∑ k ∈ S, C k z * iteratedDeriv k f (φ z))
    (hT : IsBoundedGenStevicSharma α m u v φ)
    (hbdd : ∀ k ∈ S, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ α * ‖C k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ M) :
    (genStevicSharmaCLM hT).essentialNorm ≤
      ∑ k ∈ S, 2 * lemma21Const k * boundaryLimsupCoeff α φ C k := by
  classical
  let T := genStevicSharmaCLM hT
  have hM_unw := coeff_unweighted_bound_of_isBoundedGenStevicSharma m hφ_maps S C hderiv2 hT
  have hM_all : ∀ k : ℕ, ∃ M : ℝ, k ∈ S → ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ α * ‖C k z‖ ≤ M := fun k ↦
    if hk : k ∈ S then
      let ⟨M, hM⟩ := hM_unw k hk
      ⟨M, fun _ ↦ hM⟩
    else ⟨0, fun h ↦ (hk h).elim⟩
  choose Munw hMunw using hM_all
  have htail_bound : ∀ R ∈ Ioo (0 : ℝ) 1,
      T.essentialNorm ≤ ∑ k ∈ S, 2 * lemma21Const k *
        phiTailSup φ (fun z ↦ (1 - ‖z‖ ^ 2) ^ α * ‖C k z‖ / (1 - ‖φ z‖ ^ 2) ^ k) R := by
    intro R hR
    have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hφ0 : φ 0 ∈ ball (0 : ℂ) 1 := hφ_maps hz0
    let R₀ : ℝ := max R ‖φ 0‖
    have hR₀_nonneg : 0 ≤ R₀ := le_trans hR.1.le (le_max_left _ _)
    have hR₀_lt : R₀ < 1 := max_lt hR.2 (mem_ball_zero_iff.mp hφ0)
    have hφ0_cb : φ 0 ∈ closedBall (0 : ℂ) R₀ := mem_closedBall_zero_iff.mpr (le_max_right _ _)
    let CA1 : ℝ := ‖u 0‖ * MinimalMoebiusSpace.radDilApproxConst 0 R₀ +
      ‖v 0‖ * MinimalMoebiusSpace.radDilApproxConst m R₀
    let CA2 : ℝ := ‖deriv u 0‖ * MinimalMoebiusSpace.radDilApproxConst 0 R₀ +
      ‖u 0‖ * ‖deriv φ 0‖ * MinimalMoebiusSpace.radDilApproxConst 1 R₀ +
      ‖deriv v 0‖ * MinimalMoebiusSpace.radDilApproxConst m R₀ +
      ‖v 0‖ * ‖deriv φ 0‖ * MinimalMoebiusSpace.radDilApproxConst (m + 1) R₀
    let CA4 : ℝ := ∑ k ∈ S, max (Munw k) 0 * MinimalMoebiusSpace.radDilApproxConst k R
    let CR : ℝ := CA1 + CA2 + CA4
    let Tail : ℝ := ∑ k ∈ S, 2 * lemma21Const k *
      phiTailSup φ (fun z ↦ (1 - ‖z‖ ^ 2) ^ α * ‖C k z‖ / (1 - ‖φ z‖ ^ 2) ^ k) R
    have hCR_nonneg : 0 ≤ CR := by
      have h1 : 0 ≤ CA1 := add_nonneg
        (mul_nonneg (norm_nonneg _)
          (MinimalMoebiusSpace.radDilApproxConst_pos 0 hR₀_nonneg hR₀_lt).le)
        (mul_nonneg (norm_nonneg _)
          (MinimalMoebiusSpace.radDilApproxConst_pos m hR₀_nonneg hR₀_lt).le)
      have h2 : 0 ≤ CA2 := by
        have p0 := (MinimalMoebiusSpace.radDilApproxConst_pos 0 hR₀_nonneg hR₀_lt).le
        have p1 := (MinimalMoebiusSpace.radDilApproxConst_pos 1 hR₀_nonneg hR₀_lt).le
        have pm := (MinimalMoebiusSpace.radDilApproxConst_pos m hR₀_nonneg hR₀_lt).le
        have pm1 := (MinimalMoebiusSpace.radDilApproxConst_pos (m + 1) hR₀_nonneg hR₀_lt).le
        positivity
      have h4 : 0 ≤ CA4 := Finset.sum_nonneg fun k _ ↦
        mul_nonneg (le_max_right _ _) (MinimalMoebiusSpace.radDilApproxConst_pos k hR.1.le hR.2).le
      dsimp only [CR]
      linarith
    have hTail_nonneg : 0 ≤ Tail := Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg zero_le_two (lemma21Const_pos k).le)
        (phiTailSup_nonneg φ (fun z hz ↦ by
          have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
          have h1φ : 0 ≤ 1 - ‖φ z‖ ^ 2 := by
            nlinarith [mem_ball_zero_iff.mp (hφ_maps hz), norm_nonneg (φ z)]
          exact div_nonneg (mul_nonneg (Real.rpow_nonneg h1z α) (norm_nonneg _))
            (pow_nonneg h1φ k)) R)
    have hrad_est : ∀ r : ℝ, (hr0 : 0 ≤ r) → (hr1 : r < 1) →
        T.essentialNorm ≤ CR * (1 - r) + Tail := by
      intro r hr0 hr1
      let Kr := MinimalMoebiusSpace.radDil r hr0 hr1.le
      have hTKr_comp : IsCompactOperator (T.comp Kr) :=
        (MinimalMoebiusSpace.isCompactOperator_radDil hr0 hr1).clm_comp T
      refine (T.essentialNorm_le_norm_sub hTKr_comp).trans ?_
      refine ContinuousLinearMap.opNorm_le_bound (T - T.comp Kr)
        (add_nonneg (mul_nonneg hCR_nonneg (sub_pos.mpr hr1).le) hTail_nonneg) fun f ↦ ?_
      let g : MinimalMoebiusSpace := f - Kr f
      have hsub_eq : (T - T.comp Kr) f = T g := by
        simp [g, ContinuousLinearMap.comp_apply, map_sub]
      rw [hsub_eq, (T g).norm_eq]
      have hA1 : ‖T g 0‖ ≤ CA1 * (1 - r) * ‖f‖ := by
        rw [genStevicSharmaCLM_apply_of_mem hT g hz0]
        have h0 := MinimalMoebiusSpace.norm_iteratedDeriv_sub_radDil_le 0 hR₀_nonneg hR₀_lt
          hr0 hr1.le f hφ0_cb
        rw [iteratedDeriv_zero] at h0
        have hm := MinimalMoebiusSpace.norm_iteratedDeriv_sub_radDil_le m hR₀_nonneg hR₀_lt
          hr0 hr1.le f hφ0_cb
        dsimp only [CA1]
        calc
          ‖u 0 * g (φ 0) + v 0 * iteratedDeriv m g (φ 0)‖
              ≤ ‖u 0 * g (φ 0)‖ + ‖v 0 * iteratedDeriv m g (φ 0)‖ := norm_add_le _ _
          _ = ‖u 0‖ * ‖g (φ 0)‖ + ‖v 0‖ * ‖iteratedDeriv m g (φ 0)‖ := by rw [norm_mul, norm_mul]
          _ ≤ ‖u 0‖ * (MinimalMoebiusSpace.radDilApproxConst 0 R₀ * (1 - r) * ‖f‖) +
                ‖v 0‖ * (MinimalMoebiusSpace.radDilApproxConst m R₀ * (1 - r) * ‖f‖) :=
              add_le_add (mul_le_mul_of_nonneg_left h0 (norm_nonneg _))
                (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
          _ = (‖u 0‖ * MinimalMoebiusSpace.radDilApproxConst 0 R₀ +
                ‖v 0‖ * MinimalMoebiusSpace.radDilApproxConst m R₀) * (1 - r) * ‖f‖ := by ring
      have hA2 : ‖deriv (T g) 0‖ ≤ CA2 * (1 - r) * ‖f‖ := by
        rw [coe_genStevicSharmaCLM_eq hT g,
          deriv_genStevicSharmaFun_zero m hu hv hφ hφ_maps g.differentiableOn]
        have h0 := MinimalMoebiusSpace.norm_iteratedDeriv_sub_radDil_le 0 hR₀_nonneg hR₀_lt
          hr0 hr1.le f hφ0_cb
        rw [iteratedDeriv_zero] at h0
        have h1 := MinimalMoebiusSpace.norm_iteratedDeriv_sub_radDil_le 1 hR₀_nonneg hR₀_lt
          hr0 hr1.le f hφ0_cb
        rw [iteratedDeriv_one] at h1
        have hm := MinimalMoebiusSpace.norm_iteratedDeriv_sub_radDil_le m hR₀_nonneg hR₀_lt
          hr0 hr1.le f hφ0_cb
        have hm1 := MinimalMoebiusSpace.norm_iteratedDeriv_sub_radDil_le (m + 1) hR₀_nonneg hR₀_lt
          hr0 hr1.le f hφ0_cb
        dsimp only [CA2]
        calc
          ‖deriv u 0 * g (φ 0) + u 0 * deriv φ 0 * deriv g (φ 0) +
              deriv v 0 * iteratedDeriv m g (φ 0) +
              v 0 * deriv φ 0 * iteratedDeriv (m + 1) g (φ 0)‖
              ≤ ‖deriv u 0 * g (φ 0) + u 0 * deriv φ 0 * deriv g (φ 0) +
                  deriv v 0 * iteratedDeriv m g (φ 0)‖ +
                ‖v 0 * deriv φ 0 * iteratedDeriv (m + 1) g (φ 0)‖ := norm_add_le _ _
          _ ≤ ‖deriv u 0 * g (φ 0) + u 0 * deriv φ 0 * deriv g (φ 0)‖ +
                ‖deriv v 0 * iteratedDeriv m g (φ 0)‖ +
                ‖v 0 * deriv φ 0 * iteratedDeriv (m + 1) g (φ 0)‖ := by
              linarith [norm_add_le (deriv u 0 * g (φ 0) + u 0 * deriv φ 0 * deriv g (φ 0))
                (deriv v 0 * iteratedDeriv m g (φ 0))]
          _ ≤ ‖deriv u 0 * g (φ 0)‖ + ‖u 0 * deriv φ 0 * deriv g (φ 0)‖ +
                ‖deriv v 0 * iteratedDeriv m g (φ 0)‖ +
                ‖v 0 * deriv φ 0 * iteratedDeriv (m + 1) g (φ 0)‖ := by
              linarith [norm_add_le (deriv u 0 * g (φ 0)) (u 0 * deriv φ 0 * deriv g (φ 0))]
          _ = ‖deriv u 0‖ * ‖g (φ 0)‖ + ‖u 0‖ * ‖deriv φ 0‖ * ‖deriv g (φ 0)‖ +
                ‖deriv v 0‖ * ‖iteratedDeriv m g (φ 0)‖ +
                ‖v 0‖ * ‖deriv φ 0‖ * ‖iteratedDeriv (m + 1) g (φ 0)‖ := by
              simp only [norm_mul]
          _ ≤ ‖deriv u 0‖ * (MinimalMoebiusSpace.radDilApproxConst 0 R₀ * (1 - r) * ‖f‖) +
                ‖u 0‖ * ‖deriv φ 0‖ *
                  (MinimalMoebiusSpace.radDilApproxConst 1 R₀ * (1 - r) * ‖f‖) +
                ‖deriv v 0‖ * (MinimalMoebiusSpace.radDilApproxConst m R₀ * (1 - r) * ‖f‖) +
                ‖v 0‖ * ‖deriv φ 0‖ *
                  (MinimalMoebiusSpace.radDilApproxConst (m + 1) R₀ * (1 - r) * ‖f‖) := by
              refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
              · exact mul_le_mul_of_nonneg_left h0 (by positivity)
              · exact mul_le_mul_of_nonneg_left h1 (by positivity)
              · exact mul_le_mul_of_nonneg_left hm (by positivity)
              · exact mul_le_mul_of_nonneg_left hm1 (by positivity)
          _ = (‖deriv u 0‖ * MinimalMoebiusSpace.radDilApproxConst 0 R₀ +
                ‖u 0‖ * ‖deriv φ 0‖ * MinimalMoebiusSpace.radDilApproxConst 1 R₀ +
                ‖deriv v 0‖ * MinimalMoebiusSpace.radDilApproxConst m R₀ +
                ‖v 0‖ * ‖deriv φ 0‖ * MinimalMoebiusSpace.radDilApproxConst (m + 1) R₀) *
                  (1 - r) * ‖f‖ := by ring
      have hA3 : (T g).seminorm ≤ (CA4 * (1 - r) + Tail) * ‖f‖ := by
        refine (T g).seminorm_le_of_forall_mem_ball fun z hz ↦ ?_
        have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
        have hφz : φ z ∈ ball (0 : ℂ) 1 := hφ_maps hz
        rw [coe_genStevicSharmaCLM_eq hT g, hderiv2 g hz]
        by_cases hφ_gt : R < ‖φ z‖
        · have hg_norm : ‖g‖ ≤ 2 * ‖f‖ := by
            calc
              ‖f - Kr f‖ ≤ ‖f‖ + ‖Kr f‖ := norm_sub_le _ _
              _ ≤ ‖f‖ + ‖f‖ := add_le_add le_rfl (MinimalMoebiusSpace.norm_radDil_le r hr0 hr1.le f)
              _ = 2 * ‖f‖ := by ring
          have hA5 : (1 - ‖z‖ ^ 2) ^ α * ‖∑ k ∈ S, C k z * iteratedDeriv k g (φ z)‖ ≤
              Tail * ‖f‖ := by
            calc
              (1 - ‖z‖ ^ 2) ^ α * ‖∑ k ∈ S, C k z * iteratedDeriv k g (φ z)‖
                  ≤ (1 - ‖z‖ ^ 2) ^ α * ∑ k ∈ S, ‖C k z * iteratedDeriv k g (φ z)‖ :=
                    mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.rpow_nonneg h1z_pos.le α)
              _ = ∑ k ∈ S, (1 - ‖z‖ ^ 2) ^ α * (‖C k z‖ * ‖iteratedDeriv k g (φ z)‖) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ ↦ ?_
                    rw [norm_mul]
              _ ≤ ∑ k ∈ S, 2 * lemma21Const k *
                    phiTailSup φ
                      (fun w ↦ (1 - ‖w‖ ^ 2) ^ α * ‖C k w‖ / (1 - ‖φ w‖ ^ 2) ^ k) R * ‖f‖ := by
                    refine Finset.sum_le_sum fun k hk ↦ ?_
                    have hgk := norm_iteratedDeriv_le_div_one_sub_norm_sq_pow k g hφz
                    have htail_k := le_phiTailSup (hbdd k hk) hz hφ_gt
                    have hprod_le : lemma21Const k * ‖g‖ ≤ 2 * lemma21Const k * ‖f‖ := by
                      calc
                        lemma21Const k * ‖g‖ ≤ lemma21Const k * (2 * ‖f‖) :=
                          mul_le_mul_of_nonneg_left hg_norm (lemma21Const_pos k).le
                        _ = 2 * lemma21Const k * ‖f‖ := by ring
                    have h1φ_nonneg : 0 ≤ (1 - ‖φ z‖ ^ 2) ^ k :=
                      pow_nonneg (by nlinarith [mem_ball_zero_iff.mp hφz, norm_nonneg (φ z)]) k
                    calc
                      (1 - ‖z‖ ^ 2) ^ α * (‖C k z‖ * ‖iteratedDeriv k g (φ z)‖)
                          ≤ (1 - ‖z‖ ^ 2) ^ α *
                              (‖C k z‖ * (lemma21Const k * ‖g‖ / (1 - ‖φ z‖ ^ 2) ^ k)) :=
                            mul_le_mul_of_nonneg_left
                              (mul_le_mul_of_nonneg_left hgk (norm_nonneg _))
                              (Real.rpow_nonneg h1z_pos.le α)
                      _ = ((1 - ‖z‖ ^ 2) ^ α * ‖C k z‖ / (1 - ‖φ z‖ ^ 2) ^ k) *
                            (lemma21Const k * ‖g‖) := by ring
                      _ ≤ phiTailSup φ
                            (fun w ↦ (1 - ‖w‖ ^ 2) ^ α * ‖C k w‖ / (1 - ‖φ w‖ ^ 2) ^ k) R *
                            (2 * lemma21Const k * ‖f‖) :=
                          mul_le_mul htail_k hprod_le
                            (mul_nonneg (lemma21Const_pos k).le (norm_nonneg g))
                            (phiTailSup_nonneg φ (fun w hw ↦ by
                              have h1w : 0 ≤ 1 - ‖w‖ ^ 2 := by
                                nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
                              have h1φw : 0 ≤ 1 - ‖φ w‖ ^ 2 := by
                                nlinarith [mem_ball_zero_iff.mp (hφ_maps hw), norm_nonneg (φ w)]
                              exact div_nonneg (mul_nonneg (Real.rpow_nonneg h1w α) (norm_nonneg _))
                                (pow_nonneg h1φw k)) R)
                      _ = 2 * lemma21Const k *
                            phiTailSup φ
                              (fun w ↦ (1 - ‖w‖ ^ 2) ^ α * ‖C k w‖ / (1 - ‖φ w‖ ^ 2) ^ k) R *
                            ‖f‖ := by ring
              _ = Tail * ‖f‖ := by
                    dsimp only [Tail]
                    rw [← Finset.sum_mul]
          have hCA4_nonneg : 0 ≤ CA4 * (1 - r) * ‖f‖ := by
            have h4 : 0 ≤ CA4 := Finset.sum_nonneg fun k _ ↦
              mul_nonneg (le_max_right _ _)
                (MinimalMoebiusSpace.radDilApproxConst_pos k hR.1.le hR.2).le
            exact mul_nonneg (mul_nonneg h4 (sub_pos.mpr hr1).le) (norm_nonneg f)
          linarith
        · have hφ_cb : φ z ∈ closedBall (0 : ℂ) R := mem_closedBall_zero_iff.mpr (not_lt.mp hφ_gt)
          have hA4 : (1 - ‖z‖ ^ 2) ^ α * ‖∑ k ∈ S, C k z * iteratedDeriv k g (φ z)‖ ≤
              CA4 * (1 - r) * ‖f‖ := by
            calc
              (1 - ‖z‖ ^ 2) ^ α * ‖∑ k ∈ S, C k z * iteratedDeriv k g (φ z)‖
                  ≤ (1 - ‖z‖ ^ 2) ^ α * ∑ k ∈ S, ‖C k z * iteratedDeriv k g (φ z)‖ :=
                    mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.rpow_nonneg h1z_pos.le α)
              _ = ∑ k ∈ S, ((1 - ‖z‖ ^ 2) ^ α * ‖C k z‖) * ‖iteratedDeriv k g (φ z)‖ := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ ↦ ?_
                    rw [norm_mul]; ring
              _ ≤ ∑ k ∈ S, max (Munw k) 0 *
                    (MinimalMoebiusSpace.radDilApproxConst k R * (1 - r) * ‖f‖) := by
                    refine Finset.sum_le_sum fun k hk ↦ ?_
                    have hCk := (hMunw k hk z hz).trans (le_max_left _ 0)
                    have hgk := MinimalMoebiusSpace.norm_iteratedDeriv_sub_radDil_le k hR.1.le
                      hR.2 hr0 hr1.le f hφ_cb
                    exact mul_le_mul hCk hgk (norm_nonneg _) (le_max_right _ 0)
              _ = CA4 * (1 - r) * ‖f‖ := by
                    dsimp only [CA4]
                    rw [Finset.sum_mul, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun k _ ↦ by ring
          have hTail_f : 0 ≤ Tail * ‖f‖ := mul_nonneg hTail_nonneg (norm_nonneg f)
          linarith
      dsimp only [CR]
      linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min (1 / 2) (ε / (CR + 1))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
    have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_eps : CR * δ ≤ ε := by
      have h1 : δ ≤ ε / (CR + 1) := min_le_right _ _
      calc
        CR * δ ≤ CR * (ε / (CR + 1)) := mul_le_mul_of_nonneg_left h1 hCR_nonneg
        _ ≤ (CR + 1) * (ε / (CR + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε.le (by linarith))
        _ = ε := by field_simp [(by linarith : CR + 1 ≠ 0)]
    have h1 := hrad_est (1 - δ) (by linarith) (by linarith)
    rw [sub_sub_cancel] at h1
    linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let W : ℝ := 1 + ∑ k ∈ S, 2 * lemma21Const k
  have hW_pos : 0 < W := by
    dsimp only [W]
    have hsum : 0 ≤ ∑ k ∈ S, 2 * lemma21Const k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg zero_le_two (lemma21Const_pos k).le
    linarith
  let η : ℝ := ε / W
  have hη_pos : 0 < η := div_pos hε hW_pos
  have hRk_ex : ∀ k : ℕ, ∃ R ∈ Ioo (0 : ℝ) 1,
      phiTailSup φ (fun z ↦ (1 - ‖z‖ ^ 2) ^ α * ‖C k z‖ / (1 - ‖φ z‖ ^ 2) ^ k) R <
        boundaryLimsupCoeff α φ C k + η := fun k ↦
    exists_phiTailSup_lt φ (fun z hz ↦ by
      have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
      have h1φ : 0 ≤ 1 - ‖φ z‖ ^ 2 := by
        nlinarith [mem_ball_zero_iff.mp (hφ_maps hz), norm_nonneg (φ z)]
      exact div_nonneg (mul_nonneg (Real.rpow_nonneg h1z α) (norm_nonneg _))
        (pow_nonneg h1φ k)) hη_pos
  choose Rk hRk_mem hRk_lt using hRk_ex
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · have h1 := htail_bound (1 / 2) ⟨by norm_num, by norm_num⟩
    simp only [Finset.sum_empty] at h1 ⊢
    linarith
  · let R : ℝ := S.sup' hSne Rk
    have hR_mem : R ∈ Ioo (0 : ℝ) 1 := by
      obtain ⟨k₀, hk₀⟩ := hSne
      exact ⟨lt_of_lt_of_le (hRk_mem k₀).1 (Finset.le_sup' Rk hk₀),
        (Finset.sup'_lt_iff _).mpr fun k _ ↦ (hRk_mem k).2⟩
    refine (htail_bound R hR_mem).trans ?_
    have hsum_le : ∑ k ∈ S, 2 * lemma21Const k *
        phiTailSup φ (fun z ↦ (1 - ‖z‖ ^ 2) ^ α * ‖C k z‖ / (1 - ‖φ z‖ ^ 2) ^ k) R ≤
        ∑ k ∈ S, 2 * lemma21Const k * (boundaryLimsupCoeff α φ C k + η) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two (lemma21Const_pos k).le)
      have hanti := phiTailSup_anti φ (fun z hz ↦ by
        have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
        have h1φ : 0 ≤ 1 - ‖φ z‖ ^ 2 := by
          nlinarith [mem_ball_zero_iff.mp (hφ_maps hz), norm_nonneg (φ z)]
        exact div_nonneg (mul_nonneg (Real.rpow_nonneg h1z α) (norm_nonneg _))
          (pow_nonneg h1φ k)) (hbdd k hk) (Finset.le_sup' Rk hk)
      exact hanti.trans (hRk_lt k).le
    refine hsum_le.trans ?_
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hη_le : (∑ k ∈ S, 2 * lemma21Const k) * η ≤ ε := by
      have hle_W : (∑ k ∈ S, 2 * lemma21Const k) ≤ W := by dsimp only [W]; linarith
      calc
        (∑ k ∈ S, 2 * lemma21Const k) * η ≤ W * (ε / W) :=
          mul_le_mul_of_nonneg_right hle_W hη_pos.le
        _ = ε := by field_simp [hW_pos.ne']
    linarith

end

end Papers.arxiv_2210_04336
