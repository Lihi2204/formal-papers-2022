module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Zhang, Giuseppe Mussardo, "Hidden
   Bethe states in a partially integrable model", arXiv:2205.03425 (v3),
   https://arxiv.org/abs/2205.03425v3, DOI: https://doi.org/10.1103/PhysRevB.106.134420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03425.DiscreteHelmholtz
public import Papers.arxiv_2205_03425.YangBaxter
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Many-Body Scar Bethe Ansatz, Isotropic Limit, and Thermodynamic Gap

Formalization of Section III.C (`\label{sec:mb}`, lines 292–375) and Appendix B
(`\label{sec:norm}`, lines 600–615) of Zhang and Mussardo (`arXiv:2205.03425v3`) under standard
Lean axioms: the general-$n$ Bethe Ansatz eigenstate theorem, cyclic product and logarithmic
Bethe Ansatz equations, total-momentum quantization, the isotropic ($\Delta = 0$)
$\binom{L}{n}$-dimensional eigenbasis spanning `scarSubspace colors` with Appendix B
normalization, closed-form sector minimum energies and optimality, exact thermodynamic gap limit
($1/\pi$ repairing line 364's $2/\pi$), and energy-density bounds.
-/

public section

namespace Papers.arxiv_2205_03425

open Filter Topology

/-! ### 1. Many-Body Bethe Ansatz Weights, Rules, and Exact Eigenstate Theorem -/

/-- Coordinate Bethe Ansatz weight (`\eqref{eq:coeffba}`). -/
noncomputable def betheScarWeight {n L : ℕ} (μ : Fin n → ℂ) (A : Equiv.Perm (Fin n) → ℂ)
    (I : SiteConfig L n) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), A σ * ∏ a : Fin n, (μ (σ a)) ^ (I a : ℕ)

/-- Unfolded sum formula for `betheScarWeight`. -/
theorem betheScarWeight_def {n L : ℕ} (μ : Fin n → ℂ) (A : Equiv.Perm (Fin n) → ℂ)
    (I : SiteConfig L n) : betheScarWeight μ A I =
      ∑ σ : Equiv.Perm (Fin n), A σ * ∏ a : Fin n, (μ (σ a)) ^ (I a : ℕ) := by rfl

/-- Cleared-denominator two-body scattering rule (`\eqref{eq:scatterph}`). -/
def IsScarBethePairRule {n : ℕ} (Δ : ℝ) (μ : Fin n → ℂ) (A : Equiv.Perm (Fin n) → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (a : Fin (n - 1)),
    let a₀ : Fin n := ⟨a.1, by omega⟩; let a₁ : Fin n := ⟨a.1 + 1, by omega⟩
    (μ (σ a₀) * μ (σ a₁) + 1 + 2 * (Δ : ℂ) * μ (σ a₀)) * A (σ * Equiv.swap a₀ a₁) =
      -(μ (σ a₀) * μ (σ a₁) + 1 + 2 * (Δ : ℂ) * μ (σ a₁)) * A σ

/-- Unfolded characterization of `IsScarBethePairRule`. -/
theorem IsScarBethePairRule_def {n : ℕ} (Δ : ℝ) (μ : Fin n → ℂ) (A : Equiv.Perm (Fin n) → ℂ) :
    IsScarBethePairRule Δ μ A ↔ ∀ (σ : Equiv.Perm (Fin n)) (a : Fin (n - 1)),
      let a₀ : Fin n := ⟨a.1, by omega⟩; let a₁ : Fin n := ⟨a.1 + 1, by omega⟩
      (μ (σ a₀) * μ (σ a₁) + 1 + 2 * (Δ : ℂ) * μ (σ a₀)) * A (σ * Equiv.swap a₀ a₁) =
        -(μ (σ a₀) * μ (σ a₁) + 1 + 2 * (Δ : ℂ) * μ (σ a₁)) * A σ := by rfl

/-- Ratio form of `IsScarBethePairRule` via `sameColorPhase` when denominators are nonzero. -/
theorem isScarBethePairRule_iff_eq_sameColorPhase_mul {n : ℕ} (Δ : ℝ) (μ : Fin n → ℂ)
    (A : Equiv.Perm (Fin n) → ℂ)
    (hden : ∀ (σ : Equiv.Perm (Fin n)) (a : Fin (n - 1)),
      μ (σ ⟨a.1, by omega⟩) * μ (σ ⟨a.1 + 1, by omega⟩) + 1 +
        2 * (Δ : ℂ) * μ (σ ⟨a.1, by omega⟩) ≠ 0) :
    IsScarBethePairRule Δ μ A ↔ ∀ (σ : Equiv.Perm (Fin n)) (a : Fin (n - 1)),
      A (σ * Equiv.swap ⟨a.1, by omega⟩ ⟨a.1 + 1, by omega⟩) =
        sameColorPhase (Δ : ℂ) (μ (σ ⟨a.1, by omega⟩))
          (μ (σ ⟨a.1 + 1, by omega⟩)) * A σ := by
  refine ⟨fun h σ a ↦ ?_, fun h σ a ↦ ?_⟩ <;>
    have h1 := h σ a <;> have hd := hden σ a <;> dsimp only at h1 hd ⊢
  · rw [sameColorPhase_def, neg_div, ← neg_div, div_mul_eq_mul_div, eq_div_iff hd]
    linear_combination h1
  · rw [h1, sameColorPhase_def, ← mul_assoc, mul_div_cancel₀ _ hd]

/-- Cyclic boundary quantization condition (`\eqref{eq:quantization}`, `\eqref{eq:freebc}`). -/
def IsScarBetheCycleRule (L : ℕ) {n : ℕ} [NeZero n] (μ : Fin n → ℂ)
    (A : Equiv.Perm (Fin n) → ℂ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n),
    A σ * (μ (σ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)) ^ L =
      (-1 : ℂ) ^ (n - 1) * A (σ * (finRotate n)⁻¹)

/-- Unfolded characterization of `IsScarBetheCycleRule`. -/
theorem IsScarBetheCycleRule_def (L : ℕ) {n : ℕ} [NeZero n] (μ : Fin n → ℂ)
    (A : Equiv.Perm (Fin n) → ℂ) :
    IsScarBetheCycleRule L μ A ↔ ∀ σ : Equiv.Perm (Fin n),
      A σ * (μ (σ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)) ^ L =
        (-1 : ℂ) ^ (n - 1) * A (σ * (finRotate n)⁻¹) := by rfl

private lemma finRotate_inv_apply {n : ℕ} [NeZero n] (i : Fin n) : (finRotate n)⁻¹ i = i - 1 :=
  (finRotate n).symm_apply_eq.mpr (by rw [finRotate_apply, sub_add_cancel])

private lemma fin_sub_one_eq_last {n : ℕ} [NeZero n] :
    (0 : Fin n) - 1 = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
  (eq_sub_of_add_eq (fin_last_add_one_eq_zero n)).symm

private lemma finRotate_last_eq_zero {n : ℕ} [NeZero n] :
    finRotate n ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ = 0 := by
  rw [finRotate_apply, ← fin_sub_one_eq_last, sub_add_cancel]

private lemma fin_val_sub_one_of_pos {L : ℕ} [NeZero L] (j : Fin L) (hj : 0 < (j : ℕ)) :
    ((j - 1 : Fin L) : ℕ) = (j : ℕ) - 1 := by
  have hk : (⟨(j : ℕ) - 1, by omega⟩ : Fin L) + 1 = j :=
    Fin.ext (by rw [Fin.val_add_one_of_lt' (by have := j.2; dsimp; omega)]; dsimp; omega)
  rw [(eq_sub_of_add_eq hk).symm]

private lemma neg_one_pow_sq (k : ℕ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma pow_sub_one_mul (x : ℂ) {k : ℕ} (hk : 0 < k) : x ^ (k - 1) * x = x ^ k := by
  rw [← pow_succ, Nat.sub_add_cancel hk]

private lemma strictMono_site_replace {L n : ℕ} (I : SiteConfig L n) (a : Fin n) (v : Fin L)
    (hlt : ∀ b < a, (I b : ℕ) < (v : ℕ)) (hgt : ∀ b > a, (v : ℕ) < (I b : ℕ)) :
    StrictMono (fun b ↦ if b = a then v else I b) := fun b₁ b₂ hb ↦ by
  by_cases h1 : b₁ = a <;> by_cases h2 : b₂ = a
  · exact absurd (h1.trans h2.symm) hb.ne
  · subst h1; simpa [h2] using hgt b₂ hb
  · subst h2; simpa [h1] using hlt b₁ hb
  · simp only [h1, h2, ↓reduceIte]; exact I.strictMono hb

private lemma betheScarWeight_bondSwapConfig_single {L n : ℕ} [NeZero L] (I : SiteConfig L n)
    (j : Fin L) (a : Fin n) (π : Equiv.Perm (Fin n)) (v : Fin L)
    (hf : StrictMono (fun b ↦ if π b = a then v else I (π b)))
    (hv : v = Equiv.swap j (j + 1) (I a)) (hnot : v ∉ Set.range I)
    (μ : Fin n → ℂ) (A : Equiv.Perm (Fin n) → ℂ) :
    betheScarWeight μ A (bondSwapConfig j I) = ∑ σ : Equiv.Perm (Fin n), A (σ * π) *
      (μ (σ a)) ^ (v : ℕ) * ∏ b ∈ ({a} : Finset (Fin n))ᶜ, (μ (σ b)) ^ (I b : ℕ) := by
  classical
  have hIa : I a = j ∨ I a = j + 1 := by
    by_contra h; push Not at h; exact hnot ⟨a, by rw [hv, Equiv.swap_apply_of_ne_of_ne h.1 h.2]⟩
  have hfix : ∀ y, y ≠ I a → y ≠ v → Equiv.swap j (j + 1) y = y := fun y h1 h2 ↦
    Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ hIa.elim (fun e ↦ h1 (h.trans e.symm)) fun e ↦ h2 (h.trans (by simp [hv, e])))
      (fun h ↦ hIa.elim (fun e ↦ h2 (h.trans (by simp [hv, e]))) fun e ↦ h1 (h.trans e.symm))
  have heq : OrderEmbedding.ofStrictMono _ hf = bondSwapConfig j I := by
    rw [siteConfig_eq_iff_image_eq]; ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, ← Set.mem_range,
      mem_range_bondSwapConfig_iff]
    refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨π.symm c, ?_⟩⟩
    · rw [← hb]; change Equiv.swap j (j + 1) (if π b = a then v else I (π b)) ∈ Set.range I
      split_ifs with h
      · exact ⟨a, by rw [hv, Equiv.swap_apply_self]⟩
      · exact ⟨π b, by rw [hfix _ (fun e ↦ h (I.injective e)) fun e ↦ hnot ⟨π b, e⟩]⟩
    · change (if π (π.symm c) = a then v else I (π (π.symm c))) = x
      have hx := congrArg (Equiv.swap j (j + 1)) hc; rw [Equiv.swap_apply_self] at hx
      rw [Equiv.apply_symm_apply]; split_ifs with hca
      · rw [← hx, hv, hca]
      · rw [← hx, hfix _ (fun e ↦ hca (I.injective e)) fun e ↦ hnot ⟨c, e⟩]
  rw [betheScarWeight_def]
  refine (Fintype.sum_equiv (Equiv.mulRight π) _ _ fun σ ↦ ?_).symm
  simp only [Equiv.coe_mulRight, mul_assoc]; congr 1
  have hpr : (∏ b : Fin n, (μ ((σ * π) b)) ^ ((bondSwapConfig j I b : Fin L) : ℕ)) =
      ∏ c : Fin n, (μ (σ c)) ^ ((if c = a then v else I c : Fin L) : ℕ) := by
    rw [← Equiv.prod_comp π fun c ↦ (μ (σ c)) ^ ((if c = a then v else I c : Fin L) : ℕ)]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [Equiv.Perm.mul_apply, congrArg (fun K : SiteConfig L n ↦ K b) heq.symm]; rfl
  rw [hpr, Fintype.prod_eq_mul_prod_compl a, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; congr 1
  exact Finset.prod_congr rfl fun b hb ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by simpa using hb)]

private lemma freeLeft_eq_bondHop {L n : ℕ} [NeZero L] [NeZero n] (hL : 2 ≤ L)
    {μ : Fin n → ℂ} (hμ : ∀ a, μ a ≠ 0) {A : Equiv.Perm (Fin n) → ℂ}
    (hcyc : IsScarBetheCycleRule L μ A) (I : SiteConfig L n) (a : Fin n)
    (hnot : I a - 1 ∉ Set.range I) :
    bondPhase hL n (I a - 1) * betheScarWeight μ A (bondSwapConfig (I a - 1) I) =
      ∑ σ : Equiv.Perm (Fin n), A σ * (μ (σ a))⁻¹ * ∏ b : Fin n, (μ (σ b)) ^ (I b : ℕ) := by
  let jLast : Fin L := ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
  let aLast : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  by_cases h0 : (I a : ℕ) = 0
  · have hIa : I a = 0 := Fin.ext h0
    have ha0 : a = 0 := by
      by_contra hne; exact Nat.not_lt_zero _ (hIa ▸ I.strictMono (Fin.pos_iff_ne_zero.mpr hne))
    subst ha0; have hsub : I 0 - 1 = jLast := hIa ▸ fin_sub_one_eq_last
    have hrot0 (b : Fin n) : finRotate n b = 0 ↔ b = aLast := by
      rw [← finRotate_last_eq_zero, (finRotate n).injective.eq_iff]
    have hmono : StrictMono (fun b ↦ if finRotate n b = 0 then jLast else I (finRotate n b)) := by
      intro b₁ b₂ hb; simp_rw [hrot0, finRotate_apply]
      have hb1 : b₁ ≠ aLast := fun h ↦ by
        have : b₁.1 < b₂.1 := hb; have := b₂.2; have : aLast.1 = n - 1 := rfl; rw [h] at *; omega
      by_cases hb2 : b₂ = aLast
      · simp only [hb1, hb2, ↓reduceIte, Fin.lt_def]
        have hne : I (b₁ + 1) ≠ jLast := fun h ↦ hnot (hsub ▸ h ▸ ⟨b₁ + 1, rfl⟩)
        have := (I (b₁ + 1)).2; have := Fin.val_ne_of_ne hne; dsimp [jLast] at *; omega
      · simp only [hb1, hb2, ↓reduceIte]; have h12 : b₁.1 < b₂.1 := hb; have := b₂.2
        have h2 : b₂.1 + 1 < n := by have : b₂.1 ≠ n - 1 := fun h ↦ hb2 (Fin.ext h); omega
        exact I.strictMono (Fin.lt_def.mpr (by
          rw [Fin.val_add_one_of_lt' (by omega), Fin.val_add_one_of_lt' h2]; omega))
    have hbw := betheScarWeight_bondSwapConfig_single I jLast 0 (finRotate n) jLast hmono
      (by rw [fin_last_add_one_eq_zero L, hIa, Equiv.swap_apply_right]) (by rwa [← hsub]) μ A
    rw [hsub, bondPhase_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hbw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hcyc' := hcyc (σ * finRotate n)
    rw [mul_assoc, mul_inv_cancel, mul_one, Equiv.Perm.mul_apply, finRotate_last_eq_zero,
      ← pow_sub_one_mul _ (NeZero.pos L)] at hcyc'
    have hA : (-1 : ℂ) ^ (n - 1) * A (σ * finRotate n) * (μ (σ 0)) ^ (L - 1) =
        A σ * (μ (σ 0))⁻¹ := by
      field_simp [hμ (σ 0)]
      rw [mul_assoc _ _ (μ (σ 0)), mul_assoc ((-1 : ℂ) ^ (n - 1)), hcyc', ← mul_assoc,
        neg_one_pow_sq, one_mul]
    rw [Fintype.prod_eq_mul_prod_compl (0 : Fin n), h0, pow_zero, one_mul,
      ← mul_assoc ((-1 : ℂ) ^ (n - 1)), ← mul_assoc ((-1 : ℂ) ^ (n - 1)), hA]
  · have hval := fin_val_sub_one_of_pos (I a) (Nat.pos_of_ne_zero h0)
    have hj_ne : I a - 1 ≠ jLast := fun h ↦ by
      have := congrArg Fin.val h; change ((I a - 1 : Fin L) : ℕ) = L - 1 at this
      have := (I a).2; omega
    have hmono := strictMono_site_replace I a (I a - 1)
      (fun b hb ↦ by
        have hne : (I b : ℕ) ≠ ((I a - 1 : Fin L) : ℕ) := fun h ↦ hnot ⟨b, Fin.ext h⟩
        have := I.strictMono hb; omega) (fun b hb ↦ by have := I.strictMono hb; omega)
    rw [bondPhase_def, ite_eq_right_iff.mpr fun h ↦ absurd h hj_ne, one_mul,
      betheScarWeight_bondSwapConfig_single I (I a - 1) a 1 (I a - 1) hmono
        (by rw [sub_add_cancel, Equiv.swap_apply_right]) hnot μ A]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hpow : (μ (σ a)) ^ ((I a : ℕ) - 1) = (μ (σ a))⁻¹ * (μ (σ a)) ^ (I a : ℕ) := by
      field_simp [hμ (σ a)]; rw [pow_sub_one_mul _ (Nat.pos_of_ne_zero h0)]
    rw [mul_one, hval, hpow, Fintype.prod_eq_mul_prod_compl a]; ring

private lemma freeRight_eq_bondHop {L n : ℕ} [NeZero L] [NeZero n] (hL : 2 ≤ L)
    {μ : Fin n → ℂ} {A : Equiv.Perm (Fin n) → ℂ} (hcyc : IsScarBetheCycleRule L μ A)
    (I : SiteConfig L n) (a : Fin n) (hnot : I a + 1 ∉ Set.range I) :
    bondPhase hL n (I a) * betheScarWeight μ A (bondSwapConfig (I a) I) =
      ∑ σ : Equiv.Perm (Fin n), A σ * μ (σ a) * ∏ b : Fin n, (μ (σ b)) ^ (I b : ℕ) := by
  let jLast : Fin L := ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
  let aLast : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  by_cases hlt : (I a : ℕ) + 1 < L
  · have hj_ne : I a ≠ jLast := fun h ↦ by
      have := congrArg Fin.val h; change (I a : ℕ) = L - 1 at this; omega
    have hmono := strictMono_site_replace I a (I a + 1)
      (fun b hb ↦ by have := I.strictMono hb; rw [Fin.val_add_one_of_lt' hlt]; omega)
      (fun b hb ↦ by
        have hne : (I b : ℕ) ≠ ((I a + 1 : Fin L) : ℕ) := fun h ↦ hnot ⟨b, Fin.ext h⟩
        have := I.strictMono hb; rw [Fin.val_add_one_of_lt' hlt] at hne ⊢; omega)
    rw [bondPhase_def, ite_eq_right_iff.mpr fun h ↦ absurd h hj_ne, one_mul,
      betheScarWeight_bondSwapConfig_single I (I a) a 1 (I a + 1) hmono
        (Equiv.swap_apply_left _ _).symm hnot μ A]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [mul_one, Fin.val_add_one_of_lt' hlt, pow_succ',
      Fintype.prod_eq_mul_prod_compl a]; ring
  · have hj_eq : I a = jLast := Fin.ext (by have := (I a).2; change _ = L - 1; omega)
    have ha_eq : a = aLast := by
      by_contra hne
      have ha1 : a.1 < aLast.1 := by
        have := a.2; have : a.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h); dsimp [aLast]; omega
      have hlt' := I.strictMono (Fin.lt_def.mpr ha1)
      rw [hj_eq] at hlt'; have := (I aLast).2; change L - 1 < (I aLast : ℕ) at hlt'; omega
    subst ha_eq
    have h0_not : (0 : Fin L) ∉ Set.range I := by
      have : jLast + 1 = 0 := fin_last_add_one_eq_zero L; rwa [hj_eq, this] at hnot
    have hinv_last (b : Fin n) : (finRotate n)⁻¹ b = aLast ↔ b = 0 :=
      ⟨fun h ↦ by
        have hb : b = finRotate n aLast := by simpa using congrArg (finRotate n) h
        exact hb.trans finRotate_last_eq_zero,
       fun h ↦ by subst h; rw [← finRotate_last_eq_zero]; simp; rfl⟩
    have hmono : StrictMono (fun b ↦ if (finRotate n)⁻¹ b = aLast then 0
        else I ((finRotate n)⁻¹ b)) := by
      intro b₁ b₂ hb; simp_rw [hinv_last, finRotate_inv_apply]
      have hb2 : b₂ ≠ 0 := fun h ↦ by
        have : b₁.1 < b₂.1 := hb; rw [h] at this; exact Nat.not_lt_zero _ this
      by_cases hb1 : b₁ = 0
      · subst hb1; simp only [↓reduceIte, hb2, Fin.lt_def, Fin.val_zero]
        exact Nat.pos_of_ne_zero fun h0 ↦ h0_not ⟨b₂ - 1, Fin.ext h0⟩
      · simp only [hb1, hb2, ↓reduceIte]
        have hp1 : 0 < b₁.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hb1)
        have hp2 : 0 < b₂.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hb2)
        have h1 := fin_val_sub_one_of_pos b₁ hp1; have h2 := fin_val_sub_one_of_pos b₂ hp2
        have h12 : b₁.1 < b₂.1 := hb
        exact I.strictMono (Fin.lt_def.mpr (by rw [h1, h2]; omega))
    have hbw := betheScarWeight_bondSwapConfig_single I jLast aLast (finRotate n)⁻¹ 0 hmono
      (by rw [hj_eq, fin_last_add_one_eq_zero L, Equiv.swap_apply_left]) h0_not μ A
    rw [hj_eq, bondPhase_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hbw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Fin.val_zero, pow_zero, mul_one, ← mul_assoc, ← hcyc σ,
      ← pow_sub_one_mul _ (NeZero.pos L), Fintype.prod_eq_mul_prod_compl aLast, hj_eq]; ring

private lemma bethePair_cancel_sum {n : ℕ} {Δ : ℝ} {μ : Fin n → ℂ} {A : Equiv.Perm (Fin n) → ℂ}
    (hpair : IsScarBethePairRule Δ μ A) {a₀ a₁ : Fin n} (ha : a₁.1 = a₀.1 + 1)
    (C : Equiv.Perm (Fin n) → ℂ) (hC : ∀ τ, C (τ * Equiv.swap a₀ a₁) = C τ) :
    (∑ τ : Equiv.Perm (Fin n),
      A τ * (μ (τ a₀) * μ (τ a₁) + 1 + 2 * (Δ : ℂ) * μ (τ a₁)) * C τ) = 0 := by
  let S := ∑ τ : Equiv.Perm (Fin n),
    A τ * (μ (τ a₀) * μ (τ a₁) + 1 + 2 * (Δ : ℂ) * μ (τ a₁)) * C τ
  have hS : S + S = 0 := by
    calc S + S = S + ∑ τ, A (τ * Equiv.swap a₀ a₁) * (μ ((τ * Equiv.swap a₀ a₁) a₀) *
            μ ((τ * Equiv.swap a₀ a₁) a₁) + 1 + 2 * (Δ : ℂ) * μ ((τ * Equiv.swap a₀ a₁) a₁)) *
            C (τ * Equiv.swap a₀ a₁) := congrArg (S + ·)
          (Fintype.sum_equiv (Equiv.mulRight (Equiv.swap a₀ a₁)) _ _ fun _ ↦ rfl).symm
      _ = 0 := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun τ _ ↦ ?_
          have hp := hpair τ ⟨a₀.1, by have := a₁.2; omega⟩; dsimp only at hp
          rw [show (⟨a₀.1, _⟩ : Fin n) = a₀ from rfl,
            show (⟨a₀.1 + 1, _⟩ : Fin n) = a₁ from Fin.ext ha.symm] at hp
          rw [hC τ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
          linear_combination (C τ) * hp
  exact (mul_eq_zero.mp (by linear_combination hS : (2 : ℂ) * S = 0)).resolve_left two_ne_zero

private lemma mem_range_add_one_iff {L n : ℕ} [NeZero L] [NeZero n] (hL : 2 ≤ L)
    (I : SiteConfig L n) (a : Fin n) : I a + 1 ∈ Set.range I ↔ I (a + 1) = I a + 1 := by
  refine ⟨?_, fun h ↦ ⟨a + 1, h⟩⟩; rintro ⟨b, hb⟩
  by_cases hlt : (I a : ℕ) + 1 < L
  · have hval := Fin.val_add_one_of_lt' hlt
    have hab : a < b := I.lt_iff_lt.mp (Fin.lt_def.mpr (by rw [hb, hval]; omega))
    have ha1 : a.1 + 1 < n := Nat.lt_of_le_of_lt hab b.2
    have hba : b = ⟨a.1 + 1, ha1⟩ := by
      by_contra hne; have hne_val : a.1 + 1 ≠ b.1 := fun h ↦ hne (Fin.ext h.symm)
      have habv : a.1 < b.1 := hab
      have h2 := Fin.lt_def.mp (I.strictMono (Fin.lt_def.mpr
        (show (⟨a.1 + 1, ha1⟩ : Fin n).1 < b.1 by dsimp; omega)))
      have h1 := Fin.lt_def.mp (I.strictMono (Fin.lt_def.mpr
        (show a.1 < (⟨a.1 + 1, ha1⟩ : Fin n).1 from Nat.lt_succ_self a.1)))
      rw [hb, hval] at h2; omega
    rw [show a + 1 = ⟨a.1 + 1, ha1⟩ from Fin.ext (Fin.val_add_one_of_lt' ha1), ← hba, hb]
  · have hj : I a = ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ :=
      Fin.ext (by have := (I a).2; change _ = L - 1; omega)
    have h0 : I b = 0 := by rw [hb, hj, fin_last_add_one_eq_zero L]
    have hb0 : b = 0 := by
      by_contra hne; exact Nat.not_lt_zero _ (h0 ▸ I.strictMono (Fin.pos_iff_ne_zero.mpr hne))
    have ha_last : a = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
      by_contra hne
      have ha1 : a.1 < n - 1 := by have := a.2; have : a.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h); omega
      have hlt' := I.strictMono (Fin.lt_def.mpr
        (show a.1 < (⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ : Fin n).1 from ha1))
      rw [hj] at hlt'; have := (I ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩).2
      change L - 1 < (I _ : ℕ) at hlt'; omega
    conv_lhs => rw [ha_last, fin_last_add_one_eq_zero n]; rw [← hb0, hb]

private lemma prod_eq_mul_mul_erase {n : ℕ} (a b : Fin n) (hne : a ≠ b) (g : Fin n → ℂ) :
    ∏ x : Fin n, g x = g a * g b * ∏ x ∈ ({a} : Finset (Fin n))ᶜ.erase b, g x := by
  have hm : b ∈ ({a} : Finset (Fin n))ᶜ := Finset.mem_compl.mpr (by simpa using hne.symm)
  rw [Fintype.prod_eq_mul_prod_compl a, ← Finset.mul_prod_erase _ _ hm, mul_assoc]

private lemma prod_erase_swap {n : ℕ} (a b : Fin n) (g : Fin n → Fin n → ℂ)
    (τ : Equiv.Perm (Fin n)) :
    (∏ x ∈ ({a} : Finset (Fin n))ᶜ.erase b, g (τ (Equiv.swap a b x)) x) =
      ∏ x ∈ ({a} : Finset (Fin n))ᶜ.erase b, g (τ x) x :=
  Finset.prod_congr rfl fun x hx ↦ by
    simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_singleton] at hx
    rw [Equiv.swap_apply_of_ne_of_ne hx.2 hx.1]

/-- General-$n$ coordinate Bethe Ansatz exact eigenstate theorem (`\eqref{eq:coeffba}`,
`\eqref{eq:scatterph}`, `\eqref{eq:quantization}`). -/
theorem hamiltonian_scarState_betheScarWeight (L N n : ℕ) [NeZero L] [NeZero n] (hL : 2 ≤ L)
    (Δ : ℝ) (colors : Fin ((L - n) + 1) ↪ Fin N) {μ : Fin n → ℂ} (hμ : ∀ a, μ a ≠ 0)
    {A : Equiv.Perm (Fin n) → ℂ} (hpair : IsScarBethePairRule Δ μ A)
    (hcyc : IsScarBetheCycleRule L μ A) :
    hamiltonian L N Δ (scarState colors (betheScarWeight μ A)) =
      (-(L : ℂ) + ∑ a : Fin n, (2 - μ a - (μ a)⁻¹)) •
        scarState colors (betheScarWeight μ A) := by
  classical
  rw [hamiltonian_scarState_eq_smul_iff hL Δ colors]; intro I
  let w : SiteConfig L n → ℂ := betheScarWeight μ A
  let freeLeft : Fin n → ℂ := fun a ↦
    ∑ σ : Equiv.Perm (Fin n), A σ * (μ (σ a))⁻¹ * ∏ b : Fin n, (μ (σ b)) ^ (I b : ℕ)
  let freeRight : Fin n → ℂ := fun a ↦
    ∑ σ : Equiv.Perm (Fin n), A σ * μ (σ a) * ∏ b : Fin n, (μ (σ b)) ^ (I b : ℕ)
  have hfree : -((-(L : ℂ) + ∑ a : Fin n, (2 - μ a - (μ a)⁻¹)) + (L : ℂ)) * w I =
      ∑ a : Fin n, (freeLeft a + freeRight a - 2 * w I) := by
    have hsum : (∑ σ : Equiv.Perm (Fin n), (∑ a : Fin n, (μ (σ a) + (μ (σ a))⁻¹ - 2)) *
        (A σ * ∏ b, (μ (σ b)) ^ (I b : ℕ))) =
        ∑ a : Fin n, (freeLeft a + freeRight a - 2 * w I) := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [freeLeft, freeRight, w, betheScarWeight_def, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun σ _ ↦ by ring
    rw [neg_add_cancel_comm, ← Finset.sum_neg_distrib, ← hsum]
    conv_lhs => rw [show w I = ∑ σ, A σ * ∏ b, (μ (σ b)) ^ (I b : ℕ) from betheScarWeight_def μ A I,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Equiv.sum_comp σ fun a ↦ -(2 - μ a - (μ a)⁻¹)]
    congr 1; exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hfree, scarLaplacian_eq_endpoint_sum]
  let FL := Finset.univ.filter fun a : Fin n ↦ I a - 1 ∈ Set.range I
  let FR := Finset.univ.filter fun a : Fin n ↦ I a + 1 ∈ Set.range I
  have hs1 : (∑ j ∈ (Finset.univ.image I).filter (fun j : Fin L ↦ j - 1 ∉ Set.range I),
        (bondPhase hL n (j - 1) * w (bondSwapConfig (j - 1) I) - w I)) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ I a - 1 ∉ Set.range I), (freeLeft a - w I) := by
    rw [Finset.filter_image, Finset.sum_image (fun _ _ _ _ h ↦ I.injective h)]
    exact Finset.sum_congr rfl fun a ha ↦ by
      rw [freeLeft_eq_bondHop hL hμ hcyc I a (Finset.mem_filter.mp ha).2]
  have hs2 : (∑ j ∈ (Finset.univ.image I).filter (fun j : Fin L ↦ j + 1 ∉ Set.range I),
        (bondPhase hL n j * w (bondSwapConfig j I) - w I)) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ I a + 1 ∉ Set.range I), (freeRight a - w I) := by
    rw [Finset.filter_image, Finset.sum_image (fun _ _ _ _ h ↦ I.injective h)]
    exact Finset.sum_congr rfl fun a ha ↦ by
      rw [freeRight_eq_bondHop hL hcyc I a (Finset.mem_filter.mp ha).2]
  have hcard : ((Finset.univ.image I).filter (fun j : Fin L ↦ j + 1 ∈ Set.range I)).card =
      FR.card := by rw [Finset.filter_image, Finset.card_image_of_injective _ I.injective]
  have hsplit_all : (∑ a : Fin n, (freeLeft a + freeRight a - 2 * w I)) =
      (∑ a : Fin n, (freeLeft a - w I)) + ∑ a : Fin n, (freeRight a - w I) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hs1, hs2, hcard, hsplit_all,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin n ↦ I a - 1 ∈ Set.range I)
      (fun a ↦ freeLeft a - w I),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin n ↦ I a + 1 ∈ Set.range I)
      (fun a ↦ freeRight a - w I)]
  have hpairL : (∑ a ∈ FL, (freeLeft a - w I)) = ∑ a ∈ FR, (freeLeft (a + 1) - w I) := by
    refine (Finset.sum_bij (fun a _ ↦ a + 1) (fun a ha ↦ ?_)
      (fun _ _ _ _ h ↦ add_right_cancel h) (fun b hb ↦ ⟨b - 1, ?_, sub_add_cancel b 1⟩)
      (fun _ _ ↦ rfl)).symm
    · simp only [FR, FL, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [(mem_range_add_one_iff hL I a).mp ha, add_sub_cancel_right]; exact ⟨a, rfl⟩
    · simp only [FR, FL, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      obtain ⟨c, hc⟩ := hb
      have hbc : c + 1 = b := I.injective (((mem_range_add_one_iff hL I c).mp ⟨b, by
        rw [hc, sub_add_cancel]⟩).trans (by rw [hc, sub_add_cancel]))
      rw [← hbc, add_sub_cancel_right, hc, sub_add_cancel]; exact ⟨b, rfl⟩
  suffices hrem : ∑ a ∈ FR, (freeRight a + freeLeft (a + 1) + 2 * (Δ : ℂ) * w I) = 0 by
    have hzero : (∑ a ∈ FR, (freeLeft (a + 1) - w I)) + (∑ a ∈ FR, (freeRight a - w I)) +
        (FR.card : ℂ) * (2 + 2 * (Δ : ℂ)) * w I = 0 := by
      rw [show (FR.card : ℂ) * (2 + 2 * (Δ : ℂ)) * w I = ∑ _a ∈ FR, (2 + 2 * (Δ : ℂ)) * w I
        by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc], ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← hrem]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hpairL]; linear_combination -hzero
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  have hadj := (mem_range_add_one_iff hL I a).mp (Finset.mem_filter.mp ha).2
  have hexp : freeRight a + freeLeft (a + 1) + 2 * (Δ : ℂ) * w I =
      ∑ σ : Equiv.Perm (Fin n), A σ * (μ (σ a) + (μ (σ (a + 1)))⁻¹ + 2 * (Δ : ℂ)) *
        ∏ b : Fin n, (μ (σ b)) ^ (I b : ℕ) := by
    simp only [freeRight, freeLeft, w, betheScarWeight_def, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ by ring
  rw [hexp]; by_cases ha1 : a.1 + 1 < n
  · have hsucc : (a + 1 : Fin n).1 = a.1 + 1 := Fin.val_add_one_of_lt' ha1
    have hne : a ≠ a + 1 := fun h ↦ by have := congrArg Fin.val h; omega
    have hval : (I (a + 1) : ℕ) = (I a : ℕ) + 1 := by
      rw [hadj]; refine Fin.val_add_one_of_lt' (by
        by_contra hge
        have hj : I a = ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ :=
          Fin.ext (by have := (I a).2; change _ = L - 1; omega)
        have h0 : I (a + 1) = 0 := by rw [hadj, hj, fin_last_add_one_eq_zero L]
        exact Nat.not_lt_zero _ (h0 ▸ I.strictMono (Fin.lt_def.mpr (by omega : a.1 < (a + 1).1))))
    have hrew : (∑ σ : Equiv.Perm (Fin n),
          A σ * (μ (σ a) + (μ (σ (a + 1)))⁻¹ + 2 * (Δ : ℂ)) * ∏ b, (μ (σ b)) ^ (I b : ℕ)) =
        ∑ σ : Equiv.Perm (Fin n),
          A σ * (μ (σ a) * μ (σ (a + 1)) + 1 + 2 * (Δ : ℂ) * μ (σ (a + 1))) *
            ((μ (σ (a + 1)))⁻¹ * ∏ b, (μ (σ b)) ^ (I b : ℕ)) :=
      Finset.sum_congr rfl fun σ _ ↦ by have hμ1 := hμ (σ (a + 1)); field_simp [hμ1]
    rw [hrew]; refine bethePair_cancel_sum hpair hsucc _ fun τ ↦ ?_
    rw [prod_eq_mul_mul_erase a (a + 1) hne, prod_eq_mul_mul_erase a (a + 1) hne]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, hval]
    rw [prod_erase_swap a (a + 1) (fun u x ↦ (μ u) ^ (I x : ℕ)) τ,
      pow_succ' (μ (τ a)), pow_succ' (μ (τ (a + 1)))]
    have ha1_ne := hμ (τ (a + 1)); have ha0_ne := hμ (τ a); field_simp [ha0_ne, ha1_ne]
  · have hn2 : 2 ≤ n := by
      by_contra hlt2; have hn1 : n = 1 := by have := NeZero.pos n; omega
      subst hn1; have ha_eq : a + 1 = a := Subsingleton.elim _ _
      rw [ha_eq] at hadj; exact fin_ne_add_one_of_two_le hL (I a) hadj
    let aLast : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    let b0 : Fin n := ⟨0, by omega⟩; let b1 : Fin n := ⟨1, by omega⟩
    have ha_last : a = aLast := Fin.ext (by have := a.2; dsimp [aLast]; omega)
    have ha_zero : a + 1 = 0 := ha_last ▸ fin_last_add_one_eq_zero n
    have hIlast : (I aLast : ℕ) = L - 1 := by
      by_contra hne; have hltL : (I aLast : ℕ) + 1 < L := by have := (I aLast).2; omega
      have h0le := I.monotone (Fin.zero_le aLast)
      rw [Fin.le_def, ← ha_zero, hadj, ha_last, Fin.val_add_one_of_lt' hltL] at h0le; omega
    have hI0 : I 0 = 0 := by
      rw [← ha_zero, hadj, ha_last,
        show I aLast = ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ from Fin.ext hIlast,
        fin_last_add_one_eq_zero L]
    rw [ha_zero, ha_last]
    have hrew : (∑ σ : Equiv.Perm (Fin n),
          A σ * (μ (σ aLast) + (μ (σ 0))⁻¹ + 2 * (Δ : ℂ)) * ∏ b, (μ (σ b)) ^ (I b : ℕ)) =
        (-1 : ℂ) ^ (n - 1) * ∑ ρ : Equiv.Perm (Fin n),
          A ρ * (μ (ρ b0) * μ (ρ b1) + 1 + 2 * (Δ : ℂ) * μ (ρ b1)) *
            ((μ (ρ b0))⁻¹ * (μ (ρ b1))⁻¹ *
              ∏ c ∈ ({0} : Finset (Fin n))ᶜ.erase aLast, (μ (ρ (c + 1))) ^ (I c : ℕ)) := by
      rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.mulRight (finRotate n)⁻¹) _ _ fun σ ↦ ?_
      simp only [Equiv.coe_mulRight]; set ρ := σ * (finRotate n)⁻¹
      have hρ0 : ρ b0 = σ aLast := by
        change σ ((finRotate n)⁻¹ 0) = σ aLast; rw [finRotate_inv_apply, fin_sub_one_eq_last]
      have hρ1 : ρ b1 = σ 0 := by
        change σ ((finRotate n)⁻¹ b1) = σ 0
        rw [finRotate_inv_apply, show b1 = (1 : Fin n) from Fin.ext (Nat.mod_eq_of_lt hn2).symm,
          sub_self]
      have hne0a : (0 : Fin n) ≠ aLast := fun h ↦ by
        have := congrArg Fin.val h; dsimp [aLast] at this; omega
      have hprodI : (∏ b, (μ (σ b)) ^ (I b : ℕ)) = (μ (σ aLast)) ^ (L - 1) *
          ∏ c ∈ ({0} : Finset (Fin n))ᶜ.erase aLast, (μ (ρ (c + 1))) ^ (I c : ℕ) := by
        rw [prod_eq_mul_mul_erase 0 aLast hne0a, hI0, Fin.val_zero, pow_zero, one_mul, hIlast]
        congr 1; exact Finset.prod_congr rfl fun c _ ↦ by
          simp only [ρ, Equiv.Perm.mul_apply, finRotate_inv_apply, add_sub_cancel_right]
      have hcyc' := hcyc σ; rw [← pow_sub_one_mul _ (NeZero.pos L)] at hcyc'
      have hμ0 := hμ (σ aLast); have hμ1 := hμ (σ 0); rw [hprodI, hρ0, hρ1]
      calc _ = (A σ * ((μ (σ aLast)) ^ (L - 1) * μ (σ aLast))) *
              ((μ (σ aLast) * μ (σ 0) + 1 + 2 * (Δ : ℂ) * μ (σ 0)) *
                ((μ (σ aLast))⁻¹ * (μ (σ 0))⁻¹)) *
              ∏ c ∈ ({0} : Finset (Fin n))ᶜ.erase aLast, (μ (ρ (c + 1))) ^ (I c : ℕ) := by
            field_simp [hμ0, hμ1]
        _ = _ := by rw [hcyc']; ring
    rw [hrew, bethePair_cancel_sum hpair (show b1.1 = b0.1 + 1 from rfl) _ fun τ ↦ ?_, mul_zero]
    have hinv : (∏ c ∈ ({0} : Finset (Fin n))ᶜ.erase aLast,
          (μ ((τ * Equiv.swap b0 b1) (c + 1))) ^ (I c : ℕ)) =
        ∏ c ∈ ({0} : Finset (Fin n))ᶜ.erase aLast, (μ (τ (c + 1))) ^ (I c : ℕ) :=
      Finset.prod_congr rfl fun c hc ↦ by
        simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_singleton] at hc
        have hc0 : c + 1 ≠ b0 := fun h ↦ hc.1 (by
          rw [← add_sub_cancel_right c 1, h]; exact fin_sub_one_eq_last)
        have hc1 : c + 1 ≠ b1 := fun h ↦ hc.2 (by
          rw [← add_sub_cancel_right c 1, h, show b1 = 1 from Fin.ext (Nat.mod_eq_of_lt hn2).symm,
            sub_self])
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hc0 hc1]
    change (μ ((τ * Equiv.swap b0 b1) b0))⁻¹ * (μ ((τ * Equiv.swap b0 b1) b1))⁻¹ * _ =
      (μ (τ b0))⁻¹ * (μ (τ b1))⁻¹ * _
    rw [hinv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, mul_comm (μ (τ b1))⁻¹]

/-- Real cosine energy formula for $\mu_a = e^{i\theta_a}$. -/
theorem scarEnergy_of_exp {n : ℕ} (L : ℕ) (θ : Fin n → ℝ) :
    -(L : ℂ) + ∑ a : Fin n, (2 - Complex.exp (Complex.I * θ a) -
        (Complex.exp (Complex.I * θ a))⁻¹) =
      ((-(L : ℝ) + ∑ a : Fin n, (2 - 2 * Real.cos (θ a)) : ℝ) : ℂ) := by
  push_cast; congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Complex.exp_neg, mul_comm Complex.I _, Complex.exp_mul_I,
    show -(↑(θ a) * Complex.I) = (-(θ a) : ℝ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]; ring

/-! ### 2. Cyclically Quantized Product BAE, Log BAE, and Total Momentum -/

private lemma complex_ofReal_add_I_mul_eq_zero {x y : ℝ}
    (h : (x : ℂ) + Complex.I * (y : ℂ) = 0) : x = 0 ∧ y = 0 :=
  ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩

private lemma exp_I_mul_eq_exp_I_mul {x y : ℝ} :
    Complex.exp (Complex.I * (x : ℂ)) = Complex.exp (Complex.I * (y : ℂ)) ↔
      ∃ k : ℤ, x = y + 2 * Real.pi * (k : ℝ) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk]; push_cast; ring⟩⟩
  have := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, one_mul, mul_zero, add_zero, zero_add] at this
  linarith

private lemma sameColorPhase_exp_eq (Δ α β : ℝ) :
    -sameColorPhase (Δ : ℂ) (Complex.exp (Complex.I * α)) (Complex.exp (Complex.I * β)) =
      (((Δ * Real.cos ((β - α) / 2) + Real.cos ((β + α) / 2) : ℝ) : ℂ) +
        Complex.I * ((Δ * Real.sin ((β - α) / 2) : ℝ) : ℂ)) /
      (((Δ * Real.cos ((β - α) / 2) + Real.cos ((β + α) / 2) : ℝ) : ℂ) -
        Complex.I * ((Δ * Real.sin ((β - α) / 2) : ℝ) : ℂ)) := by
  rw [sameColorPhase_def, neg_div, neg_neg]
  set e : ℂ := Complex.exp (Complex.I * ((α + β) / 2))
  have hexp : ∀ t : ℝ, Complex.exp (Complex.I * (t : ℂ)) =
      (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) := fun t ↦ by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hexp_neg : ∀ t : ℝ, Complex.exp (-Complex.I * (t : ℂ)) =
      (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ) := fun t ↦ by
    rw [show -Complex.I * (t : ℂ) = Complex.I * ((-t : ℝ) : ℂ) by push_cast; ring, hexp,
      Real.cos_neg, Real.sin_neg]; push_cast; ring
  have h1 : Complex.exp (Complex.I * α) * Complex.exp (Complex.I * β) + 1 =
      e * (2 * Real.cos ((β + α) / 2)) := by
    have ha : Complex.exp (Complex.I * α) * Complex.exp (Complex.I * β) =
        e * Complex.exp (Complex.I * (((β + α) / 2 : ℝ) : ℂ)) := by
      dsimp [e]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have hb : (1 : ℂ) = e * Complex.exp (-Complex.I * (((β + α) / 2 : ℝ) : ℂ)) := by
      dsimp [e]; rw [← Complex.exp_add, show Complex.I * ((↑α + ↑β) / 2) +
        -Complex.I * (((β + α) / 2 : ℝ) : ℂ) = 0 by push_cast; ring, Complex.exp_zero]
    rw [ha, hb, ← mul_add, hexp, hexp_neg]; ring
  have ha : Complex.exp (Complex.I * α) =
      e * Complex.exp (-Complex.I * (((β - α) / 2 : ℝ) : ℂ)) := by
    dsimp [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hb : Complex.exp (Complex.I * β) =
      e * Complex.exp (Complex.I * (((β - α) / 2 : ℝ) : ℂ)) := by
    dsimp [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [show Complex.exp (Complex.I * α) * Complex.exp (Complex.I * β) + 1 +
      2 * ↑Δ * Complex.exp (Complex.I * β) = (2 * e) *
      (↑(Δ * Real.cos ((β - α) / 2) + Real.cos ((β + α) / 2)) +
        Complex.I * ↑(Δ * Real.sin ((β - α) / 2))) by rw [h1, hb, hexp]; push_cast; ring]
  rw [show Complex.exp (Complex.I * α) * Complex.exp (Complex.I * β) + 1 +
      2 * ↑Δ * Complex.exp (Complex.I * α) = (2 * e) *
      (↑(Δ * Real.cos ((β - α) / 2) + Real.cos ((β + α) / 2)) -
        Complex.I * ↑(Δ * Real.sin ((β - α) / 2))) by rw [h1, ha, hexp_neg]; push_cast; ring]
  exact mul_div_mul_left _ _ (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))

private def cycleWalk {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ → Equiv.Perm (Fin n)
  | 0 => σ
  | t + 1 =>
    if _ : t < n - 1 then
      cycleWalk σ t * Equiv.swap ⟨n - 2 - t, by omega⟩ ⟨n - 1 - t, by omega⟩
    else cycleWalk σ t

private lemma cycleWalk_val {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    ∀ (t : ℕ), t ≤ n - 1 →
      (∀ k : ℕ, (hk : k < n - 1 - t) → cycleWalk σ t ⟨k, by have := NeZero.pos n; omega⟩ =
          σ ⟨k, by have := NeZero.pos n; omega⟩) ∧
        cycleWalk σ t ⟨n - 1 - t, by have := NeZero.pos n; omega⟩ =
          σ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ∧
        (∀ k : ℕ, n - 1 - t < k → (hkn : k < n) → cycleWalk σ t ⟨k, hkn⟩ = σ ⟨k - 1, by omega⟩)
  | 0, _ => ⟨fun _ _ ↦ rfl, rfl, fun _ hk _ ↦ by omega⟩
  | t + 1, ht => by
    obtain ⟨ih1, ih2, ih3⟩ := cycleWalk_val σ t (Nat.le_of_succ_le ht)
    have htn : t < n - 1 := by omega
    rw [show cycleWalk σ (t + 1) =
      cycleWalk σ t * Equiv.swap ⟨n - 2 - t, by omega⟩ ⟨n - 1 - t, by omega⟩ by
      simp [cycleWalk, htn]]
    refine ⟨fun k hk ↦ ?_, ?_, fun k hk hkn ↦ ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega)]
      exact ih1 k (by omega)
    · rw [Equiv.Perm.mul_apply, show (⟨n - 1 - (t + 1), by have := NeZero.pos n; omega⟩ : Fin n) =
        ⟨n - 2 - t, by omega⟩ from Fin.ext (by dsimp; omega), Equiv.swap_apply_left]; exact ih2
    · by_cases hkeq : k = n - 1 - t
      · rw [Equiv.Perm.mul_apply,
          show (⟨k, hkn⟩ : Fin n) = ⟨n - 1 - t, by omega⟩ from Fin.ext hkeq,
          Equiv.swap_apply_right,
          show (⟨n - 2 - t, by omega⟩ : Fin n) = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
        exact ih1 (k - 1) (by omega)
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega)]
        exact ih3 k (by omega) hkn

private lemma perm_cycle_phase_factor {n : ℕ} [NeZero n] (Δ : ℝ) (μ : Fin n → ℂ)
    (A : Equiv.Perm (Fin n) → ℂ) (hpair : IsScarBethePairRule Δ μ A) (σ : Equiv.Perm (Fin n))
    (hden : ∀ a : Fin (n - 1),
      μ (σ ⟨a.1, by omega⟩) * μ (σ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) + 1 +
        2 * (Δ : ℂ) * μ (σ ⟨a.1, by omega⟩) ≠ 0) :
    A (σ * (finRotate n)⁻¹) =
      (∏ a : Fin (n - 1), sameColorPhase (Δ : ℂ) (μ (σ ⟨a.1, by omega⟩))
        (μ (σ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩))) * A σ := by
  let aLast : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hwalk_end : cycleWalk σ (n - 1) = σ * (finRotate n)⁻¹ := by
    obtain ⟨_, h2, h3⟩ := cycleWalk_val σ (n - 1) le_rfl
    ext i; rw [Equiv.Perm.mul_apply, finRotate_inv_apply]
    by_cases hi0 : i.1 = 0
    · have h0 : i = 0 := Fin.ext hi0; subst h0
      rw [show (⟨n - 1 - (n - 1), by have := NeZero.pos n; omega⟩ : Fin n) = 0 from
        Fin.ext (by simp)] at h2; rw [h2, fin_sub_one_eq_last]
    · have h3' := h3 i.1 (by omega) i.2
      rw [show (⟨i.1, i.2⟩ : Fin n) = i from Fin.ext rfl,
        show (⟨i.1 - 1, by omega⟩ : Fin n) = i - 1 from
          Fin.ext (fin_val_sub_one_of_pos i (Nat.pos_of_ne_zero hi0)).symm] at h3'
      exact congrArg Fin.val h3'
  have hwalk_A : ∀ (t : ℕ), (ht : t ≤ n - 1) → A (cycleWalk σ t) =
      (∏ j : Fin t, sameColorPhase (Δ : ℂ) (μ (σ ⟨n - 2 - j.1, by have := j.2; omega⟩))
        (μ (σ aLast))) * A σ := fun t ht ↦ by
    induction t with
    | zero => simp [cycleWalk]
    | succ t ih =>
      have htn : t < n - 1 := by omega
      obtain ⟨h1, h2, _⟩ := cycleWalk_val σ t (Nat.le_of_succ_le ht)
      have hj : n - 2 - t < n - 1 := by omega
      have hp := hpair (cycleWalk σ t) ⟨n - 2 - t, hj⟩; dsimp only at hp
      rw [show (⟨(n - 2 - t) + 1, by omega⟩ : Fin n) = ⟨n - 1 - t, by omega⟩ from
        Fin.ext (by dsimp; omega), h1 (n - 2 - t) (by omega), h2] at hp
      rw [show cycleWalk σ (t + 1) = cycleWalk σ t * Equiv.swap ⟨n - 2 - t, by omega⟩
          ⟨n - 1 - t, by omega⟩ by simp [cycleWalk, htn],
        show A (cycleWalk σ t * _) = sameColorPhase (Δ : ℂ) (μ (σ ⟨n - 2 - t, by omega⟩))
          (μ (σ aLast)) * A (cycleWalk σ t) by
            rw [sameColorPhase_def, neg_div, ← neg_div, div_mul_eq_mul_div,
              eq_div_iff (hden ⟨n - 2 - t, hj⟩)]; linear_combination hp,
        ih (Nat.le_of_succ_le ht), Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]; ring
  rw [← hwalk_end, hwalk_A (n - 1) le_rfl]; congr 1
  exact Finset.prod_bij (fun j _ ↦ ⟨n - 2 - j.1, by have := j.2; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by
      have := j₁.2; have := j₂.2; have := congrArg Fin.val h; dsimp at this; omega))
    (fun a _ ↦ ⟨⟨n - 2 - a.1, by have := a.2; omega⟩, Finset.mem_univ _,
      Fin.ext (by have := a.2; dsimp; omega)⟩)
    (fun _ _ ↦ rfl)

/-- Cyclically quantized product Bethe Ansatz equation. -/
theorem scarCycleBAEEq {n : ℕ} [NeZero n] (L : ℕ) (Δ : ℝ) (θ : Fin n → ℝ)
    {A : Equiv.Perm (Fin n) → ℂ} (σ : Equiv.Perm (Fin n)) (hA : A σ ≠ 0)
    (hpair : IsScarBethePairRule Δ (fun a ↦ Complex.exp (Complex.I * θ a)) A)
    (hcyc : IsScarBetheCycleRule L (fun a ↦ Complex.exp (Complex.I * θ a)) A)
    (hden : ∀ a : Fin n,
      (((Δ * Real.cos ((θ (σ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) -
          θ (σ a)) / 2) + Real.cos ((θ (σ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) +
          θ (σ a)) / 2) : ℝ) : ℂ) -
        Complex.I * ((Δ * Real.sin ((θ (σ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) -
          θ (σ a)) / 2) : ℝ) : ℂ)) ≠ 0) :
    (∏ a : Fin n,
      (((Δ * Real.cos ((θ (σ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) -
          θ (σ a)) / 2) + Real.cos ((θ (σ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) +
          θ (σ a)) / 2) : ℝ) : ℂ) +
        Complex.I * ((Δ * Real.sin ((θ (σ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) -
          θ (σ a)) / 2) : ℝ) : ℂ)) /
      (((Δ * Real.cos ((θ (σ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) -
          θ (σ a)) / 2) + Real.cos ((θ (σ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) +
          θ (σ a)) / 2) : ℝ) : ℂ) -
        Complex.I * ((Δ * Real.sin ((θ (σ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) -
          θ (σ a)) / 2) : ℝ) : ℂ))) =
      (Complex.exp (Complex.I * θ (σ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩))) ^ L := by
  let aLast : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  let μ : Fin n → ℂ := fun a ↦ Complex.exp (Complex.I * θ a)
  have hden' : ∀ a : Fin (n - 1),
      μ (σ ⟨a.1, by omega⟩) * μ (σ aLast) + 1 + 2 * (Δ : ℂ) * μ (σ ⟨a.1, by omega⟩) ≠ 0 := by
    intro a heq
    have h0 := sameColorPhase_exp_eq Δ (θ (σ ⟨a.1, by omega⟩)) (θ (σ aLast))
    have hd0 := hden ⟨a.1, by omega⟩
    rw [sameColorPhase_def, heq, div_zero, neg_zero] at h0
    have ⟨hre, him⟩ :=
      complex_ofReal_add_I_mul_eq_zero ((div_eq_zero_iff.mp h0.symm).resolve_right hd0)
    exact hd0 (by dsimp [aLast] at hre him; rw [hre, him]; norm_num)
  have hpow : (μ (σ aLast)) ^ L = (-1 : ℂ) ^ (n - 1) *
      ∏ a : Fin (n - 1), sameColorPhase (Δ : ℂ) (μ (σ ⟨a.1, by omega⟩)) (μ (σ aLast)) :=
    mul_left_cancel₀ hA (by rw [hcyc σ, perm_cycle_phase_factor Δ μ A hpair σ hden']; ring)
  have hneg : (-1 : ℂ) ^ (n - 1) *
      (∏ a : Fin (n - 1), sameColorPhase (Δ : ℂ) (μ (σ ⟨a.1, by omega⟩)) (μ (σ aLast))) =
      ∏ a : Fin (n - 1), -sameColorPhase (Δ : ℂ) (μ (σ ⟨a.1, by omega⟩)) (μ (σ aLast)) := by
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  have hdiag : (((Δ * Real.cos ((θ (σ aLast) - θ (σ aLast)) / 2) +
          Real.cos ((θ (σ aLast) + θ (σ aLast)) / 2) : ℝ) : ℂ) +
        Complex.I * ((Δ * Real.sin ((θ (σ aLast) - θ (σ aLast)) / 2) : ℝ) : ℂ)) /
      (((Δ * Real.cos ((θ (σ aLast) - θ (σ aLast)) / 2) +
          Real.cos ((θ (σ aLast) + θ (σ aLast)) / 2) : ℝ) : ℂ) -
        Complex.I * ((Δ * Real.sin ((θ (σ aLast) - θ (σ aLast)) / 2) : ℝ) : ℂ)) = 1 := by
    have hd := hden aLast; dsimp only [aLast] at hd ⊢
    simp only [sub_self, zero_div, Real.sin_zero, mul_zero, Complex.ofReal_zero, add_zero,
      sub_zero] at hd ⊢; exact div_self hd
  rw [hpow, hneg, Fintype.prod_eq_mul_prod_compl aLast, hdiag, one_mul]; symm
  dsimp only [aLast] at *
  refine Finset.prod_bij (fun a _ ↦ ⟨a.1, by omega⟩) (fun a _ ↦ by simp [Fin.ext_iff]; omega)
    (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun b hb ↦ ⟨⟨b.1, by
      have := b.2; have hne : b.1 ≠ n - 1 := fun h ↦ by simp [Fin.ext_iff] at hb; omega
      omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun a _ ↦ sameColorPhase_exp_eq Δ (θ (σ ⟨a.1, by omega⟩))
      (θ (σ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)))

/-- Reindexed product Bethe Ansatz equation for each $c \in \mathrm{Fin}\, n$. -/
theorem scarProductBAE_of_rules {n : ℕ} [NeZero n] (L : ℕ) (Δ : ℝ) (θ : Fin n → ℝ)
    {A : Equiv.Perm (Fin n) → ℂ} (c : Fin n)
    (hA : A (Equiv.swap ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ c) ≠ 0)
    (hpair : IsScarBethePairRule Δ (fun a ↦ Complex.exp (Complex.I * θ a)) A)
    (hcyc : IsScarBetheCycleRule L (fun a ↦ Complex.exp (Complex.I * θ a)) A)
    (hden : ∀ b : Fin n,
      (((Δ * Real.cos ((θ c - θ b) / 2) + Real.cos ((θ c + θ b) / 2) : ℝ) : ℂ) -
        Complex.I * ((Δ * Real.sin ((θ c - θ b) / 2) : ℝ) : ℂ)) ≠ 0) :
    (∏ b : Fin n,
      (((Δ * Real.cos ((θ c - θ b) / 2) + Real.cos ((θ c + θ b) / 2) : ℝ) : ℂ) +
        Complex.I * ((Δ * Real.sin ((θ c - θ b) / 2) : ℝ) : ℂ)) /
      (((Δ * Real.cos ((θ c - θ b) / 2) + Real.cos ((θ c + θ b) / 2) : ℝ) : ℂ) -
        Complex.I * ((Δ * Real.sin ((θ c - θ b) / 2) : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((L : ℝ) * θ c)) := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ c
  have hσ : σ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ = c := Equiv.swap_apply_left _ c
  have hcyc_eq := scarCycleBAEEq L Δ θ σ hA hpair hcyc (fun a ↦ by rw [hσ]; exact hden (σ a))
  rw [hσ, ← Complex.exp_nat_mul] at hcyc_eq
  rw [show Complex.I * (((L : ℝ) : ℂ) * (θ c : ℂ)) = (L : ℂ) * (Complex.I * (θ c : ℂ)) by
    rw [Complex.ofReal_natCast]; ring, ← hcyc_eq]
  exact (Equiv.prod_comp σ fun b ↦
    (((Δ * Real.cos ((θ c - θ b) / 2) + Real.cos ((θ c + θ b) / 2) : ℝ) : ℂ) +
      Complex.I * ((Δ * Real.sin ((θ c - θ b) / 2) : ℝ) : ℂ)) /
    (((Δ * Real.cos ((θ c - θ b) / 2) + Real.cos ((θ c + θ b) / 2) : ℝ) : ℂ) -
      Complex.I * ((Δ * Real.sin ((θ c - θ b) / 2) : ℝ) : ℂ))).symm

private lemma div_complex_add_sub_eq_exp_arctan {x y : ℝ} (hx : x ≠ 0) :
    ((x : ℂ) + Complex.I * (y : ℂ)) / ((x : ℂ) - Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * (2 * Real.arctan (y / x))) := by
  rw [show Complex.I * (2 * (Real.arctan (y / x) : ℂ)) =
      (Real.arctan (y / x) : ℂ) * Complex.I + (Real.arctan (y / x) : ℂ) * Complex.I by ring,
    Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arctan, Real.sin_arctan]
  have hsq : ((√(1 + (y / x) ^ 2) : ℂ) ^ 2) = ((1 + (y / x) ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  have hden_ne : (x : ℂ) - Complex.I * (y : ℂ) ≠ 0 :=
    fun h ↦ hx (by simpa using congrArg Complex.re h)
  have hxy_ne : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : 0 < x ^ 2 + y ^ 2).ne'
  have hxℂ : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [show ((1 / √(1 + (y / x) ^ 2) : ℝ) : ℂ) +
      ((y / x / √(1 + (y / x) ^ 2) : ℝ) : ℂ) * Complex.I =
      (1 + Complex.I * ((y : ℂ) / (x : ℂ))) / (√(1 + (y / x) ^ 2) : ℂ) by push_cast; ring,
    ← sq, div_pow, hsq]
  push_cast; field_simp [hxℂ, hxy_ne, hden_ne]
  rw [show (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = (x : ℂ) ^ 2 - Complex.I ^ 2 * (y : ℂ) ^ 2 by
    rw [Complex.I_sq]; ring]; ring

/-- Equivalence between the product and logarithmic Bethe Ansatz equations. -/
theorem scarLogBAE_iff {n : ℕ} (L : ℕ) (Δ : ℝ) (θ : Fin n → ℝ)
    (hcos : ∀ c b : Fin n,
      Δ * Real.cos ((θ c - θ b) / 2) + Real.cos ((θ c + θ b) / 2) ≠ 0) :
    (∀ c : Fin n, ∏ b : Fin n,
      (((Δ * Real.cos ((θ c - θ b) / 2) + Real.cos ((θ c + θ b) / 2) : ℝ) : ℂ) +
        Complex.I * ((Δ * Real.sin ((θ c - θ b) / 2) : ℝ) : ℂ)) /
      (((Δ * Real.cos ((θ c - θ b) / 2) + Real.cos ((θ c + θ b) / 2) : ℝ) : ℂ) -
        Complex.I * ((Δ * Real.sin ((θ c - θ b) / 2) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((L : ℝ) * θ c))) ↔
      ∃ J : Fin n → ℤ, ∀ c : Fin n,
        2 * ∑ b : Fin n, Real.arctan ((Δ * Real.sin ((θ c - θ b) / 2)) /
          (Δ * Real.cos ((θ c - θ b) / 2) + Real.cos ((θ c + θ b) / 2))) =
            (L : ℝ) * θ c + 2 * Real.pi * (J c : ℝ) := by
  have hsingle (c : Fin n) : (∏ b : Fin n,
      (((Δ * Real.cos ((θ c - θ b) / 2) + Real.cos ((θ c + θ b) / 2) : ℝ) : ℂ) +
        Complex.I * ((Δ * Real.sin ((θ c - θ b) / 2) : ℝ) : ℂ)) /
      (((Δ * Real.cos ((θ c - θ b) / 2) + Real.cos ((θ c + θ b) / 2) : ℝ) : ℂ) -
        Complex.I * ((Δ * Real.sin ((θ c - θ b) / 2) : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((L : ℝ) * θ c)) ↔
      ∃ J : ℤ, 2 * ∑ b : Fin n, Real.arctan ((Δ * Real.sin ((θ c - θ b) / 2)) /
        (Δ * Real.cos ((θ c - θ b) / 2) + Real.cos ((θ c + θ b) / 2))) =
          (L : ℝ) * θ c + 2 * Real.pi * (J : ℝ) := by
    have hprod : (∏ b : Fin n,
        (((Δ * Real.cos ((θ c - θ b) / 2) + Real.cos ((θ c + θ b) / 2) : ℝ) : ℂ) +
          Complex.I * ((Δ * Real.sin ((θ c - θ b) / 2) : ℝ) : ℂ)) /
        (((Δ * Real.cos ((θ c - θ b) / 2) + Real.cos ((θ c + θ b) / 2) : ℝ) : ℂ) -
          Complex.I * ((Δ * Real.sin ((θ c - θ b) / 2) : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((2 * ∑ b : Fin n, Real.arctan ((Δ * Real.sin ((θ c - θ b) / 2)) /
          (Δ * Real.cos ((θ c - θ b) / 2) + Real.cos ((θ c + θ b) / 2))) : ℝ) : ℂ)) := by
      rw [Finset.prod_congr rfl fun b _ ↦ div_complex_add_sub_eq_exp_arctan (hcos c b),
        ← Complex.exp_sum]
      congr 1; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
    rw [hprod, show Complex.I * (((L : ℝ) : ℂ) * (θ c : ℂ)) =
      Complex.I * (((L : ℝ) * θ c : ℝ) : ℂ) by rw [Complex.ofReal_mul], exp_I_mul_eq_exp_I_mul]
  simp_rw [hsingle]; exact Classical.skolem

/-- Total momentum quantization: $\sum_c \theta_c = 2\pi k / L$ for some $k \in \mathbb{Z}$. -/
theorem sum_momenta_of_scarLogBAE {n : ℕ} (L : ℕ) [NeZero L] (Δ : ℝ) (θ : Fin n → ℝ)
    (J : Fin n → ℤ)
    (hlog : ∀ c : Fin n,
      2 * ∑ b : Fin n, Real.arctan ((Δ * Real.sin ((θ c - θ b) / 2)) /
        (Δ * Real.cos ((θ c - θ b) / 2) + Real.cos ((θ c + θ b) / 2))) =
          (L : ℝ) * θ c + 2 * Real.pi * (J c : ℝ)) :
    ∃ k : ℤ, ∑ c : Fin n, θ c = 2 * Real.pi * (k : ℝ) / L := by
  let f : Fin n → Fin n → ℝ := fun c b ↦ Real.arctan ((Δ * Real.sin ((θ c - θ b) / 2)) /
    (Δ * Real.cos ((θ c - θ b) / 2) + Real.cos ((θ c + θ b) / 2)))
  have hzero : (∑ c : Fin n, ∑ b : Fin n, f c b) = 0 := by
    have hneg : (∑ c : Fin n, ∑ b : Fin n, f c b) = -(∑ c : Fin n, ∑ b : Fin n, f c b) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp [f]; rw [show (θ b - θ c) / 2 = -((θ c - θ b) / 2) by ring, Real.sin_neg,
        Real.cos_neg, add_comm (θ b) (θ c), mul_neg, neg_div, Real.arctan_neg, neg_neg]
    linarith
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl fun c _ ↦ hlog c
  rw [← Finset.mul_sum, hzero, mul_zero, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at hs
  refine ⟨-(∑ c : Fin n, J c), ?_⟩
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  push_cast; field_simp [hL]; linarith

/-! ### 3. Isotropic ($\Delta = 0$) Limit, Basis Dimension, Sector Minima, and Gap -/

/-- Alternating permutation amplitude $A_\sigma = \mathrm{sgn}(\sigma)$ at $\Delta = 0$. -/
def slaterBetheA (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)

/-- Unfolded formula for `slaterBetheA`. -/
theorem slaterBetheA_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    slaterBetheA n σ = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by rfl

/-- At $\Delta = 0$, `slaterBetheA n` satisfies `IsScarBethePairRule 0 μ` for every $\mu$. -/
theorem isScarBethePairRule_zero_slaterBetheA (n : ℕ) (μ : Fin n → ℂ) :
    IsScarBethePairRule 0 μ (slaterBetheA n) := fun σ a ↦ by
  have hne : (⟨a.1, by omega⟩ : Fin n) ≠ ⟨a.1 + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  dsimp only; rw [slaterBetheA_def, slaterBetheA_def, map_mul, Equiv.Perm.sign_swap hne]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero, Units.val_mul, Units.val_neg,
    Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one]; ring

/-- At $A_\sigma = \mathrm{sgn}(\sigma)$, `IsScarBetheCycleRule L μ (slaterBetheA n)` holds iff
every rapidity satisfies $\mu_a^L = 1$ (`\eqref{eq:freebc}`). -/
theorem isScarBetheCycleRule_slaterBetheA_iff (L : ℕ) {n : ℕ} [NeZero n] (μ : Fin n → ℂ) :
    IsScarBetheCycleRule L μ (slaterBetheA n) ↔ ∀ a : Fin n, (μ a) ^ L = 1 := by
  let aLast : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hsgn_rot : ((Equiv.Perm.sign ((finRotate n)⁻¹) : ℤ) : ℂ) = (-1 : ℂ) ^ (n - 1) := by
    rw [Equiv.Perm.sign_inv, sign_finRotate, cast_units_neg_one_pow]
  refine ⟨fun h a ↦ ?_, fun h σ ↦ ?_⟩
  · have hc := h (Equiv.swap aLast a)
    rw [slaterBetheA_def, slaterBetheA_def, map_mul, Units.val_mul, Int.cast_mul, hsgn_rot,
      Equiv.swap_apply_left] at hc
    have hne : ((Equiv.Perm.sign (Equiv.swap aLast a) : ℤ) : ℂ) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap aLast a)) with hs | hs <;> simp [hs]
    exact mul_left_cancel₀ hne (by
      calc _ = (-1 : ℂ) ^ (n - 1) * ((-1 : ℂ) ^ (n - 1) *
              ((Equiv.Perm.sign (Equiv.swap aLast a) : ℤ) : ℂ)) := by rw [hc]; ring
        _ = ((Equiv.Perm.sign (Equiv.swap aLast a) : ℤ) : ℂ) * 1 := by
            rw [← mul_assoc, neg_one_pow_sq, one_mul, mul_one])
  · rw [slaterBetheA_def, slaterBetheA_def, map_mul, Units.val_mul, Int.cast_mul, hsgn_rot, h _,
      mul_one, mul_left_comm, neg_one_pow_sq, mul_one]

/-- Coinciding rapidities cause the antisymmetrized Bethe weight to vanish identically. -/
theorem betheScarWeight_slaterBetheA_eq_zero_of_not_injective {n L : ℕ} {μ : Fin n → ℂ}
    (hnot : ¬ Function.Injective μ) :
    betheScarWeight μ (slaterBetheA n) = (0 : SiteConfig L n → ℂ) := by
  ext I; rw [betheScarWeight_def, Pi.zero_apply]
  obtain ⟨a, b, hab, hμab⟩ : ∃ a b : Fin n, a ≠ b ∧ μ a = μ b := by
    by_contra h; exact hnot fun a b e ↦ by_contra fun hne ↦ h ⟨a, b, hne, e⟩
  let S := ∑ σ : Equiv.Perm (Fin n), slaterBetheA n σ * ∏ c : Fin n, (μ (σ c)) ^ (I c : ℕ)
  have hS : S + S = 0 := by
    calc S + S = S + ∑ σ, slaterBetheA n (Equiv.swap a b * σ) *
          ∏ c, (μ ((Equiv.swap a b * σ) c)) ^ (I c : ℕ) :=
          congrArg (S + ·)
            (Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap a b)) _ _ fun _ ↦ rfl).symm
      _ = 0 := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
          have hprod : (∏ c, (μ ((Equiv.swap a b * σ) c)) ^ (I c : ℕ)) =
              ∏ c, (μ (σ c)) ^ (I c : ℕ) := Finset.prod_congr rfl fun c _ ↦ by
            rw [Equiv.Perm.mul_apply]; by_cases ha : σ c = a
            · simp [ha, hμab]
            · by_cases hb : σ c = b <;> simp [ha, hb, hμab, Equiv.swap_apply_of_ne_of_ne]
          rw [slaterBetheA_def, slaterBetheA_def, map_mul, Equiv.Perm.sign_swap hab, hprod]
          simp [neg_mul]
  exact (mul_eq_zero.mp (by linear_combination hS : (2 : ℂ) * S = 0)).resolve_left two_ne_zero

/-- Momentum tuple $\theta_a = 2\pi K(a)/L$ indexed by $K \in \mathrm{SiteConfig}\, L\, n$. -/
noncomputable def freeMomentum (L : ℕ) {n : ℕ} (K : SiteConfig L n) (a : Fin n) : ℝ :=
  2 * Real.pi * ((K a : ℕ) : ℝ) / L

/-- Unfolded formula for `freeMomentum`. -/
theorem freeMomentum_def (L : ℕ) {n : ℕ} (K : SiteConfig L n) (a : Fin n) :
    freeMomentum L K a = 2 * Real.pi * ((K a : ℕ) : ℝ) / L := by rfl

/-- $L$-th root of unity $\mu_a = e^{i \cdot 2\pi K(a) / L}$ indexed by $K$. -/
noncomputable def freeRoot (L : ℕ) {n : ℕ} (K : SiteConfig L n) (a : Fin n) : ℂ :=
  Complex.exp (Complex.I * freeMomentum L K a)

/-- Unfolded formula for `freeRoot`. -/
theorem freeRoot_def (L : ℕ) {n : ℕ} (K : SiteConfig L n) (a : Fin n) :
    freeRoot L K a = Complex.exp (Complex.I * freeMomentum L K a) := by rfl

/-- Every `freeRoot L K a` is an $L$-th root of unity when $L \ne 0$. -/
theorem freeRoot_pow_eq_one {L n : ℕ} [NeZero L] (K : SiteConfig L n) (a : Fin n) :
    (freeRoot L K a) ^ L = 1 := by
  rw [freeRoot_def, freeMomentum_def, ← Complex.exp_nat_mul]
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [show (L : ℂ) * (Complex.I * ((2 * Real.pi * ((K a : ℕ) : ℝ) / L : ℝ) : ℂ)) =
      ((K a : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hL],
    Complex.exp_nat_mul_two_pi_mul_I]

private lemma freeRoot_eq_freeRoot_iff {L n₁ n₂ : ℕ} (K₁ : SiteConfig L n₁)
    (K₂ : SiteConfig L n₂) (a : Fin n₁) (b : Fin n₂) :
    freeRoot L K₁ a = freeRoot L K₂ b ↔ K₁ a = K₂ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [freeRoot_def, freeMomentum_def, h]⟩
  rw [freeRoot_def, freeRoot_def, exp_I_mul_eq_exp_I_mul, freeMomentum_def, freeMomentum_def] at h
  rcases h with ⟨m, hm⟩
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_le_of_lt (Nat.zero_le _) (K₁ a).2).ne'
  have h1 : (2 * Real.pi) * (((K₁ a : ℕ) : ℝ) / L - ((K₂ b : ℕ) : ℝ) / L - (m : ℝ)) = 0 := by
    linear_combination hm
  have h2 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hdiffZ : ((K₁ a : ℕ) : ℤ) - ((K₂ b : ℕ) : ℤ) = m * (L : ℤ) := by
    exact_mod_cast
      (by field_simp [hL] at h2; linarith : ((K₁ a : ℕ) : ℝ) - ((K₂ b : ℕ) : ℝ) = m * L)
  have haL : ((K₁ a : ℕ) : ℤ) < L := Int.ofNat_lt.mpr (K₁ a).2
  have hbL : ((K₂ b : ℕ) : ℤ) < L := Int.ofNat_lt.mpr (K₂ b).2
  have hm0 : m = 0 := by nlinarith
  rw [hm0, zero_mul, sub_eq_zero] at hdiffZ; exact Fin.ext (Int.ofNat.inj hdiffZ)

/-- The $L$-th roots of unity `freeRoot L K` are pairwise distinct. -/
theorem freeRoot_injective {L n : ℕ} (K : SiteConfig L n) : Function.Injective (freeRoot L K) :=
  fun a b h ↦ K.injective ((freeRoot_eq_freeRoot_iff K K a b).mp h)

/-- Free-fermion Bethe eigenstate at $\Delta = 0$ indexed by $K$. -/
noncomputable def freeBetheState {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N)
    (K : SiteConfig L n) : SpinChainSpace L N :=
  scarState colors (betheScarWeight (freeRoot L K) (slaterBetheA n))

/-- Unfolded formula for `freeBetheState`. -/
theorem freeBetheState_def {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N) (K : SiteConfig L n) :
    freeBetheState colors K =
      scarState colors (betheScarWeight (freeRoot L K) (slaterBetheA n)) := by rfl

/-- Every `freeBetheState colors K` is an exact eigenvector of `hamiltonian L N 0`. -/
theorem hamiltonian_zero_freeBetheState (L N n : ℕ) [NeZero L] [NeZero n] (hL : 2 ≤ L)
    (colors : Fin ((L - n) + 1) ↪ Fin N) (K : SiteConfig L n) :
    hamiltonian L N 0 (freeBetheState colors K) =
      ((-(L : ℝ) + ∑ a : Fin n, (2 - 2 * Real.cos (freeMomentum L K a)) : ℝ) : ℂ) •
        freeBetheState colors K := by
  rw [freeBetheState_def, hamiltonian_scarState_betheScarWeight L N n hL 0 colors
    (fun a ↦ by rw [freeRoot_def]; exact Complex.exp_ne_zero _)
    (isScarBethePairRule_zero_slaterBetheA n (freeRoot L K))
    ((isScarBetheCycleRule_slaterBetheA_iff L (freeRoot L K)).mpr (freeRoot_pow_eq_one K))]
  congr 1; simp_rw [freeRoot_def]; exact scarEnergy_of_exp L (freeMomentum L K)

private noncomputable def slaterDetFun {L n : ℕ} (μ : Fin n → ℂ) (i : Fin n → Fin L) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), slaterBetheA n σ * ∏ a : Fin n, (μ (σ a)) ^ (i a : ℕ)

private lemma slaterDetFun_comp_perm {L n : ℕ} (μ : Fin n → ℂ) (i : Fin n → Fin L)
    (π : Equiv.Perm (Fin n)) : slaterDetFun μ (i ∘ π) = slaterBetheA n π * slaterDetFun μ i := by
  rw [slaterDetFun, slaterDetFun, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight π⁻¹) _ _ fun σ ↦ ?_
  have hprod : (∏ a : Fin n, (μ (σ a)) ^ ((i ∘ π) a : ℕ)) =
      ∏ b : Fin n, (μ ((σ * π⁻¹) b)) ^ (i b : ℕ) :=
    (Finset.prod_congr rfl fun a _ ↦ by simp).trans
      (Equiv.prod_comp π fun b ↦ (μ ((σ * π⁻¹) b)) ^ (i b : ℕ))
  simp only [Equiv.coe_mulRight, slaterBetheA_def, map_mul, Units.val_mul, Int.cast_mul,
    Equiv.Perm.sign_inv, hprod]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs]

private lemma slaterDetFun_eq_zero_of_not_injective {L n : ℕ} (μ : Fin n → ℂ)
    {i : Fin n → Fin L} (hnot : ¬ Function.Injective i) : slaterDetFun μ i = 0 := by
  obtain ⟨a, b, hab, hiab⟩ : ∃ a b : Fin n, a ≠ b ∧ i a = i b := by
    by_contra h; exact hnot fun a b e ↦ by_contra fun hne ↦ h ⟨a, b, hne, e⟩
  have hcomp : i ∘ Equiv.swap a b = i := funext fun c ↦ by
    by_cases hca : c = a
    · simp [hca, hiab]
    · by_cases hcb : c = b <;> simp [hca, hcb, hiab, Equiv.swap_apply_of_ne_of_ne]
  have h1 := slaterDetFun_comp_perm μ i (Equiv.swap a b)
  rw [hcomp, slaterBetheA_def, Equiv.Perm.sign_swap hab] at h1
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h1
  exact (mul_eq_zero.mp (by linear_combination h1 : (2 : ℂ) * slaterDetFun μ i = 0)).resolve_left
    two_ne_zero

private lemma inner_scarState_eq {L N n : ℕ} (colors : Fin ((L - n) + 1) ↪ Fin N)
    (w₁ w₂ : SiteConfig L n → ℂ) :
    inner ℂ (scarState colors w₁) (scarState colors w₂) =
      ((L - n).factorial : ℂ) * ∑ I : SiteConfig L n, star (w₁ I) * w₂ I := by
  classical
  rw [scarState_def, scarState_def, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, inner_scarBasisKet]
  have hdiag : ∀ I : SiteConfig L n, (∑ J : SiteConfig L n, (starRingEnd ℂ) (w₁ I) *
      (w₂ J * if (I : Fin n → Fin L) = J then ((L - n).factorial : ℂ) else 0)) =
      ((L - n).factorial : ℂ) * (star (w₁ I) * w₂ I) := fun I ↦ by
    rw [Finset.sum_eq_single I]
    · simp only [↓reduceIte, Complex.star_def]; ring
    · intro J _ hne; exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _
        (ite_eq_right_iff.mpr fun h ↦ absurd (DFunLike.coe_injective h) hne.symm))
    · intro h; exact absurd (Finset.mem_univ I) h
  simp_rw [hdiag, ← Finset.mul_sum]

/-- Exact orthogonality and Appendix B normalization
$\langle \theta^{(1)} | \theta^{(2)} \rangle = (L - n)!\, L^n \delta_{K_1, K_2}$. -/
theorem inner_freeBetheState {L N n : ℕ} [NeZero L]
    (colors : Fin ((L - n) + 1) ↪ Fin N) (K₁ K₂ : SiteConfig L n) :
    inner ℂ (freeBetheState colors K₁) (freeBetheState colors K₂) =
      if (K₁ : Fin n → Fin L) = K₂ then ((L - n).factorial : ℂ) * (L : ℂ) ^ n else 0 := by
  let μ₁ := freeRoot L K₁; let μ₂ := freeRoot L K₂
  rw [freeBetheState_def, freeBetheState_def, inner_scarState_eq]
  suffices hsum_I : (∑ I : SiteConfig L n, star (betheScarWeight μ₁ (slaterBetheA n) I) *
        betheScarWeight μ₂ (slaterBetheA n) I) =
      if (K₁ : Fin n → Fin L) = K₂ then (L : ℂ) ^ n else 0 by
    rw [hsum_I]; split_ifs <;> ring
  have hsplit_all : (∑ i : Fin n → Fin L, star (slaterDetFun μ₁ i) * slaterDetFun μ₂ i) =
      (Nat.factorial n : ℂ) * ∑ I : SiteConfig L n,
        star (betheScarWeight μ₁ (slaterBetheA n) I) * betheScarWeight μ₂ (slaterBetheA n) I := by
    have hsub : (∑ i : Fin n → Fin L, star (slaterDetFun μ₁ i) * slaterDetFun μ₂ i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n → Fin L ↦ Function.Injective i),
          star (slaterDetFun μ₁ i) * slaterDetFun μ₂ i := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · rfl
      · rw [slaterDetFun_eq_zero_of_not_injective μ₁ hi, star_zero, zero_mul]
    have hbij : (∑ p : SiteConfig L n × Equiv.Perm (Fin n),
          star (slaterDetFun μ₁ (p.1 ∘ p.2)) * slaterDetFun μ₂ (p.1 ∘ p.2)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n → Fin L ↦ Function.Injective i),
          star (slaterDetFun μ₁ i) * slaterDetFun μ₂ i := by
      refine Finset.sum_bij (fun p _ ↦ p.1 ∘ p.2)
        (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.injective.comp p.2.injective⟩)
        (fun ⟨I₁, π₁⟩ _ ⟨I₂, π₂⟩ _ hf ↦ ?_) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
      · have hr : Set.range I₁ = Set.range I₂ := by
          rw [← π₁.surjective.range_comp I₁, ← π₂.surjective.range_comp I₂, hf]
        have hI : I₁ = I₂ := (siteConfig_eq_iff_image_eq I₁ I₂).mpr (by
          ext x; simpa [← Set.mem_range] using congrArg (x ∈ ·) hr)
        subst hI; exact Prod.ext rfl (Equiv.ext fun a ↦ I₁.injective (congrFun hf a))
      · have hi' : Function.Injective i := (Finset.mem_filter.mp hi).2
        let S := Finset.univ.image i
        have hcard : S.card = n := by rw [Finset.card_image_of_injective _ hi', Finset.card_fin]
        let eI : Fin n ≃ S := (S.orderIsoOfFin hcard).toEquiv
        let ei : Fin n ≃ S := Equiv.ofBijective
          (fun a ↦ ⟨i a, Finset.mem_image_of_mem i (Finset.mem_univ a)⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun _ _ h ↦ hi' (congrArg Subtype.val h), by simp [Fintype.card_coe, hcard]⟩)
        refine ⟨(S.orderEmbOfFin hcard, ei.trans eI.symm), Finset.mem_univ _, funext fun a ↦ ?_⟩
        change (S.orderEmbOfFin hcard) (eI.symm (ei a)) = i a
        rw [← Finset.coe_orderIsoOfFin_apply]
        exact congrArg Subtype.val (eI.apply_symm_apply (ei a))
    rw [hsub, ← hbij, Fintype.sum_prod_type]
    have hterm : ∀ I : SiteConfig L n, (∑ π : Equiv.Perm (Fin n),
        star (slaterDetFun μ₁ (I ∘ π)) * slaterDetFun μ₂ (I ∘ π)) = (Nat.factorial n : ℂ) *
        (star (betheScarWeight μ₁ (slaterBetheA n) I) * betheScarWeight μ₂ (slaterBetheA n) I) :=
      fun I ↦ by
        have hp : ∀ π : Equiv.Perm (Fin n),
            star (slaterDetFun μ₁ (I ∘ π)) * slaterDetFun μ₂ (I ∘ π) =
            star (betheScarWeight μ₁ (slaterBetheA n) I) *
              betheScarWeight μ₂ (slaterBetheA n) I := fun π ↦ by
          have hs2 : star (slaterBetheA n π) * slaterBetheA n π = 1 := by
            rw [slaterBetheA_def]
            rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs]
          rw [slaterDetFun_comp_perm, slaterDetFun_comp_perm, star_mul]
          calc _ = (star (slaterBetheA n π) * slaterBetheA n π) *
                (star (slaterDetFun μ₁ I) * slaterDetFun μ₂ I) := by ring
            _ = _ := by rw [hs2, one_mul]; rfl
        rw [Finset.sum_congr rfl fun π _ ↦ hp π, Finset.sum_const, Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun I _ ↦ hterm I, ← Finset.mul_sum]
  have hgeom : ∀ a b : Fin n, (∑ j : Fin L, (star (μ₁ a) * μ₂ b) ^ (j : ℕ)) =
      if μ₁ a = μ₂ b then (L : ℂ) else 0 := fun a b ↦ by
    have hstar : star (μ₁ a) = (μ₁ a)⁻¹ := by
      simp [μ₁, freeRoot_def, ← Complex.exp_conj, ← Complex.exp_neg]
    have hpow : (star (μ₁ a) * μ₂ b) ^ L = 1 := by
      rw [hstar, mul_pow, inv_pow, freeRoot_pow_eq_one, freeRoot_pow_eq_one, inv_one, one_mul]
    split_ifs with heq
    · rw [hstar, heq,
        inv_mul_cancel₀ (by dsimp [μ₂]; rw [freeRoot_def]; exact Complex.exp_ne_zero _)]; simp
    · have hne1 : star (μ₁ a) * μ₂ b ≠ 1 := fun h1 ↦ heq
        ((inv_mul_eq_one₀ (by dsimp [μ₁]; rw [freeRoot_def]; exact Complex.exp_ne_zero _)).mp
          (hstar ▸ h1))
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ (star (μ₁ a) * μ₂ b) ^ j) L]
      have hgs := geom_sum_mul (star (μ₁ a) * μ₂ b) L
      rw [hpow, sub_self] at hgs; exact (mul_eq_zero.mp hgs).resolve_right (sub_ne_zero.mpr hne1)
  have hprod_sum : (∑ i : Fin n → Fin L, star (slaterDetFun μ₁ i) * slaterDetFun μ₂ i) =
      ∑ σ : Equiv.Perm (Fin n), ∑ ρ : Equiv.Perm (Fin n),
        slaterBetheA n σ * slaterBetheA n ρ *
          ∏ a : Fin n, if μ₁ (σ a) = μ₂ (ρ a) then (L : ℂ) else 0 := by
    have hexp : ∀ i : Fin n → Fin L, star (slaterDetFun μ₁ i) * slaterDetFun μ₂ i =
        ∑ σ : Equiv.Perm (Fin n), ∑ ρ : Equiv.Perm (Fin n), slaterBetheA n σ * slaterBetheA n ρ *
          ∏ a : Fin n, (star (μ₁ (σ a)) * μ₂ (ρ a)) ^ (i a : ℕ) := fun i ↦ by
      rw [slaterDetFun, slaterDetFun, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      have hs : star (slaterBetheA n σ) = slaterBetheA n σ := by simp [slaterBetheA_def]
      rw [star_mul, hs, star_prod]; simp_rw [star_pow]
      rw [show (∏ x : Fin n, star (μ₁ (σ x)) ^ (i x : ℕ)) * slaterBetheA n σ *
          (slaterBetheA n ρ * ∏ a : Fin n, μ₂ (ρ a) ^ (i a : ℕ)) =
          slaterBetheA n σ * slaterBetheA n ρ *
          ((∏ x : Fin n, star (μ₁ (σ x)) ^ (i x : ℕ)) *
            ∏ a : Fin n, μ₂ (ρ a) ^ (i a : ℕ)) by ring, ← Finset.prod_mul_distrib]
      congr 1; exact Finset.prod_congr rfl fun a _ ↦ (mul_pow _ _ _).symm
    simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    rw [← Fintype.prod_sum (fun (a : Fin n) (j : Fin L) ↦
      (star (μ₁ (σ a)) * μ₂ (ρ a)) ^ (j : ℕ))]
    exact Finset.prod_congr rfl fun a _ ↦ hgeom (σ a) (ρ a)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  rw [← hsplit_all, hprod_sum]; split_ifs with hK
  · have hK' : K₁ = K₂ := DFunLike.coe_injective hK; subst hK'
    have hdiag : ∀ σ ρ : Equiv.Perm (Fin n),
        (∏ a : Fin n, if freeRoot L K₁ (σ a) = freeRoot L K₁ (ρ a) then (L : ℂ) else 0) =
          if σ = ρ then (L : ℂ) ^ n else 0 := fun σ ρ ↦ by
      split_ifs with hsr
      · subst hsr; simp
      · obtain ⟨a, ha⟩ := not_forall.mp (fun h ↦ hsr (Equiv.ext h))
        exact Finset.prod_eq_zero (Finset.mem_univ a)
          (ite_eq_right_iff.mpr fun hμ ↦ absurd (freeRoot_injective K₁ hμ) ha)
    have hsingle : ∀ σ : Equiv.Perm (Fin n), (∑ ρ : Equiv.Perm (Fin n),
        slaterBetheA n σ * slaterBetheA n ρ *
          ∏ a : Fin n, if freeRoot L K₁ (σ a) = freeRoot L K₁ (ρ a) then (L : ℂ) else 0) =
        (L : ℂ) ^ n := fun σ ↦ by
      simp_rw [hdiag]; rw [Finset.sum_eq_single σ]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, slaterBetheA_def, cast_sign_mul_self, one_mul]
      · intro ρ _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ σ) h
    rw [Finset.sum_congr rfl fun σ _ ↦ hsingle σ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · obtain ⟨x, hx⟩ : ∃ x : Fin n, μ₁ x ∉ Set.range μ₂ := by
      by_contra h; push Not at h
      have hsub : Finset.univ.image K₁ ⊆ Finset.univ.image K₂ := fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨a, _, rfl⟩; obtain ⟨b, hb⟩ := h a
        exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b,
          ((freeRoot_eq_freeRoot_iff K₁ K₂ a b).mp hb.symm).symm⟩
      have hc1 : (Finset.univ.image K₁).card = n := by
        rw [Finset.card_image_of_injective _ K₁.injective, Finset.card_fin]
      have hc2 : (Finset.univ.image K₂).card = n := by
        rw [Finset.card_image_of_injective _ K₂.injective, Finset.card_fin]
      exact hK (congrArg DFunLike.coe ((siteConfig_eq_iff_image_eq K₁ K₂).mpr
        (Finset.eq_of_subset_of_card_le hsub (by omega))))
    rw [mul_zero]
    refine Finset.sum_eq_zero fun σ _ ↦ Finset.sum_eq_zero fun ρ _ ↦ mul_eq_zero_of_right _ ?_
    refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm x)) ?_
    rw [Equiv.apply_symm_apply]
    exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨ρ (σ.symm x), h.symm⟩ hx

/-- Every `freeBetheState colors K` is nonzero. -/
theorem freeBetheState_ne_zero {L N n : ℕ} [NeZero L]
    (colors : Fin ((L - n) + 1) ↪ Fin N) (K : SiteConfig L n) : freeBetheState colors K ≠ 0 := by
  intro h0; have h := inner_freeBetheState colors K K
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, h0, inner_zero_left] at h
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne L)))) h.symm

/-- The $\Delta = 0$ free-fermion Bethe states are linearly independent. -/
theorem linearIndependent_freeBetheState {L N n : ℕ} [NeZero L]
    (colors : Fin ((L - n) + 1) ↪ Fin N) : LinearIndependent ℂ (freeBetheState colors) :=
  linearIndependent_of_ne_zero_of_inner_eq_zero (freeBetheState_ne_zero colors) fun K₁ K₂ hK ↦ by
    dsimp only; rw [inner_freeBetheState colors K₁ K₂,
      ite_eq_right_iff.mpr fun h ↦ absurd (DFunLike.coe_injective h) hK]

/-- The $\binom{L}{n}$ free-fermion Bethe eigenstates span `scarSubspace colors`. -/
theorem freeScarSubspace_span_eq {L N n : ℕ} [NeZero L]
    (colors : Fin ((L - n) + 1) ↪ Fin N) :
    Submodule.span ℂ (Set.range (freeBetheState colors)) = scarSubspace colors := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨K, rfl⟩; exact scarState_mem_scarSubspace colors _
  · rw [finrank_span_eq_card (linearIndependent_freeBetheState colors), card_siteConfig,
      finrank_scarSubspace]

/-- The free-fermion Bethe eigenbasis has dimension $\binom{L}{n}$. -/
theorem freeScarSubspaceDim {L N n : ℕ} [NeZero L] (colors : Fin ((L - n) + 1) ↪ Fin N) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (freeBetheState colors))) = L.choose n := by
  rw [freeScarSubspace_span_eq, finrank_scarSubspace]

/-- Minimum sector energy for odd particle count $n = 2m + 1$. -/
noncomputable def freeSectorEnergyOdd (L m : ℕ) : ℝ :=
  -(L : ℝ) + 2 * ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (1 - Real.cos (2 * Real.pi * (k : ℝ) / L))

/-- Unfolded formula for `freeSectorEnergyOdd`. -/
theorem freeSectorEnergyOdd_def (L m : ℕ) : freeSectorEnergyOdd L m = -(L : ℝ) +
    2 * ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (1 - Real.cos (2 * Real.pi * (k : ℝ) / L)) := by rfl

/-- Minimum sector energy for even particle count $n = 2m$. -/
noncomputable def freeSectorEnergyEven (L m : ℕ) : ℝ := -(L : ℝ) +
  2 * ∑ k ∈ Finset.Icc (-(m : ℤ) + 1) (m : ℤ), (1 - Real.cos (2 * Real.pi * (k : ℝ) / L))

/-- Unfolded formula for `freeSectorEnergyEven`. -/
theorem freeSectorEnergyEven_def (L m : ℕ) : freeSectorEnergyEven L m = -(L : ℝ) +
    2 * ∑ k ∈ Finset.Icc (-(m : ℤ) + 1) (m : ℤ),
      (1 - Real.cos (2 * Real.pi * (k : ℝ) / L)) := by rfl

/-- Ground-state energy in the $n$-particle scar sector at $\Delta = 0$. -/
noncomputable def freeSectorMinEnergy (L n : ℕ) : ℝ :=
  if Even n then freeSectorEnergyEven L (n / 2) else freeSectorEnergyOdd L (n / 2)

/-- Unfolded formula for `freeSectorMinEnergy`. -/
theorem freeSectorMinEnergy_def (L n : ℕ) : freeSectorMinEnergy L n =
    if Even n then freeSectorEnergyEven L (n / 2) else freeSectorEnergyOdd L (n / 2) := by rfl

/-- Energy gap $E_{\min}(n) - (-L)$ above the Slater ground state in sector $n$ at
$\Delta = 0$. -/
noncomputable def freeSectorGap (L n : ℕ) : ℝ := freeSectorMinEnergy L n - (-(L : ℝ))

/-- Unfolded formula for `freeSectorGap`. -/
theorem freeSectorGap_def (L n : ℕ) :
    freeSectorGap L n = freeSectorMinEnergy L n - (-(L : ℝ)) := by rfl

private lemma two_pi_div_ne_mul_two_pi {L : ℕ} (hL : 2 ≤ L) (k : ℤ) :
    (2 * Real.pi / (L : ℝ)) ≠ (k : ℝ) * (2 * Real.pi) := fun h ↦ by
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  have h1 : (2 * Real.pi) * (1 / (L : ℝ) - (k : ℝ)) = 0 := by
    calc (2 * Real.pi) * (1 / (L : ℝ) - (k : ℝ))
        = (2 * Real.pi / (L : ℝ)) - (k : ℝ) * (2 * Real.pi) := by ring
      _ = 0 := sub_eq_zero.mpr h
  have h2 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have h3Z : k * (L : ℤ) = 1 := by
    exact_mod_cast (by field_simp [hL0] at h2 ⊢; linarith : (k : ℝ) * L = 1)
  have hL_ge : (2 : ℤ) ≤ L := by exact_mod_cast hL
  rcases le_or_gt k 0 with hk | hk <;> nlinarith

private lemma sum_one_sub_cos_Icc {L : ℕ} (hL : 2 ≤ L) (a b : ℤ) (N : ℕ)
    (hN : (N : ℤ) = b + 1 - a) :
    (∑ k ∈ Finset.Icc a b, (1 - Real.cos (2 * Real.pi * (k : ℝ) / L))) =
      (N : ℝ) - Real.sin (Real.pi * (N : ℝ) / L) *
        Real.cos (Real.pi * ((N : ℝ) - 1 + 2 * (a : ℝ)) / L) / Real.sin (Real.pi / L) := by
  have hbij : (∑ k ∈ Finset.Icc a b, (1 - Real.cos (2 * Real.pi * (k : ℝ) / L))) =
      ∑ i ∈ Finset.range N, (1 - Real.cos ((2 * Real.pi / L) * (i : ℝ) +
        (2 * Real.pi * (a : ℝ) / L))) :=
    Finset.sum_bij (fun k _ ↦ (k - a).toNat)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun i hi ↦ ⟨a + i, by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega, by omega⟩)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        have hka : (k : ℝ) = (a : ℝ) + ((k - a).toNat : ℕ) := by
          exact_mod_cast (by omega : k = a + ((k - a).toNat : ℤ))
        rw [hka]; congr 2; ring)
  rw [hbij, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Real.sum_cos N (two_pi_div_ne_mul_two_pi hL) (2 * Real.pi * (a : ℝ) / L)]
  congr 1; rw [show (N : ℝ) * (2 * Real.pi / L) / 2 = Real.pi * (N : ℝ) / L by ring,
    show ((N : ℝ) - 1) * (2 * Real.pi / L) / 2 + 2 * Real.pi * (a : ℝ) / L =
      Real.pi * ((N : ℝ) - 1 + 2 * (a : ℝ)) / L by ring,
    show (2 * Real.pi / L) / 2 = Real.pi / L by ring]

/-- Exact Lagrange trigonometric closed form for `freeSectorEnergyOdd` when $L \ge 2$. -/
theorem freeSectorEnergyOdd_eq_lagrange {L : ℕ} (hL : 2 ≤ L) (m : ℕ) :
    freeSectorEnergyOdd L m + (L : ℝ) = 2 * ((2 * m + 1 : ℕ) : ℝ) -
      2 * Real.sin (Real.pi * ((2 * m + 1 : ℕ) : ℝ) / L) / Real.sin (Real.pi / L) := by
  rw [freeSectorEnergyOdd_def, neg_add_cancel_comm,
    sum_one_sub_cos_Icc hL (-(m : ℤ)) (m : ℤ) (2 * m + 1) (by omega),
    show Real.pi * (((2 * m + 1 : ℕ) : ℝ) - 1 + 2 * ((-(m : ℤ) : ℤ) : ℝ)) / L = 0 by
      push_cast; ring, Real.cos_zero, mul_one]
  ring

/-- Exact Lagrange trigonometric closed form for `freeSectorEnergyEven` when $L \ge 2$. -/
theorem freeSectorEnergyEven_eq_lagrange {L : ℕ} (hL : 2 ≤ L) (m : ℕ) :
    freeSectorEnergyEven L m + (L : ℝ) = 2 * ((2 * m : ℕ) : ℝ) -
      2 * Real.cos (Real.pi / L) * Real.sin (Real.pi * ((2 * m : ℕ) : ℝ) / L) /
        Real.sin (Real.pi / L) := by
  rw [freeSectorEnergyEven_def, neg_add_cancel_comm,
    sum_one_sub_cos_Icc hL (-(m : ℤ) + 1) (m : ℤ) (2 * m) (by omega),
    show Real.pi * (((2 * m : ℕ) : ℝ) - 1 + 2 * ((-(m : ℤ) + 1 : ℤ) : ℝ)) / L = Real.pi / L by
      push_cast; ring]
  ring

private lemma finset_sum_le_of_threshold {α : Type*} [DecidableEq α] {U W S : Finset α}
    (f : α → ℝ) (hSU : S ⊆ U) (hcard : S.card = W.card) (M : ℝ)
    (hW : ∀ x ∈ W, f x ≤ M) (hU : ∀ y ∈ U \ W, M ≤ f y) : ∑ x ∈ W, f x ≤ ∑ x ∈ S, f x := by
  have hcard_diff : (W \ S).card = (S \ W).card := by
    have h1 := Finset.card_sdiff_add_card_inter W S
    have h2 := Finset.card_sdiff_add_card_inter S W; rw [Finset.inter_comm] at h2; omega
  have hW_split : ∑ x ∈ W, f x = ∑ x ∈ W \ S, f x + ∑ x ∈ W ∩ S, f x := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := W) (s₂ := S)),
      Finset.sdiff_inter_self_left]
  have hS_split : ∑ x ∈ S, f x = ∑ x ∈ S \ W, f x + ∑ x ∈ S ∩ W, f x := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S) (s₂ := W)),
      Finset.sdiff_inter_self_left]
  have hle : ∑ x ∈ W \ S, f x ≤ (W \ S).card * M :=
    (Finset.sum_le_sum fun x hx ↦ hW x (Finset.sdiff_subset hx)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have hge : (S \ W).card * M ≤ ∑ x ∈ S \ W, f x :=
    (by rw [Finset.sum_const, nsmul_eq_mul] : (S \ W).card * M = ∑ _x ∈ S \ W, M).trans_le
      (Finset.sum_le_sum fun x hx ↦
        hU x (Finset.mem_sdiff.mpr ⟨hSU (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩))
  rw [hW_split, hS_split, Finset.inter_comm S W]
  have hcd : ((W \ S).card : ℝ) * M = ((S \ W).card : ℝ) * M := by rw [hcard_diff]
  linarith

private lemma one_sub_cos_mono_abs {L : ℕ} (hL : 0 < L) {r s : ℤ}
    (hrs : |r| ≤ |s|) (hs : ((|s| : ℤ) : ℝ) ≤ (L : ℝ) / 2) :
    1 - Real.cos (2 * Real.pi * (r : ℝ) / L) ≤ 1 - Real.cos (2 * Real.pi * (s : ℝ) / L) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hcos_abs : ∀ z : ℤ,
      Real.cos (2 * Real.pi * (z : ℝ) / L) = Real.cos (2 * Real.pi * ((|z| : ℤ) : ℝ) / L) :=
    fun z ↦ by
      rcases le_or_gt 0 z with hz | hz
      · rw [abs_of_nonneg hz]
      · rw [abs_of_neg hz, Int.cast_neg, mul_neg, neg_div, Real.cos_neg]
  rw [hcos_abs r, hcos_abs s]
  have hy_pi : 2 * Real.pi * ((|s| : ℤ) : ℝ) / L ≤ Real.pi :=
    (by gcongr : 2 * Real.pi * ((|s| : ℤ) : ℝ) / L ≤ 2 * Real.pi * ((L : ℝ) / 2) / L).trans_eq
      (by field_simp [hLpos.ne'])
  have hrsR : ((|r| : ℤ) : ℝ) ≤ ((|s| : ℤ) : ℝ) := by exact_mod_cast hrs
  have hxy : 2 * Real.pi * ((|r| : ℤ) : ℝ) / L ≤ 2 * Real.pi * ((|s| : ℤ) : ℝ) / L := by gcongr
  linarith [Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hy_pi hxy]

/-- Optimality of the symmetric ground-state momentum distribution at $\Delta = 0$. -/
theorem freeSectorMinEnergy_le_sum {L n : ℕ} (hL : 0 < L) (hn : n ≤ L)
    (S : Finset (Fin L)) (hS : S.card = n) :
    freeSectorMinEnergy L n ≤
      -(L : ℝ) + 2 * ∑ k ∈ S, (1 - Real.cos (2 * Real.pi * ((k : ℕ) : ℝ) / L)) := by
  let signedIdx : Fin L → ℤ := fun k ↦ if 2 * k.1 ≤ L then (k.1 : ℤ) else (k.1 : ℤ) - L
  let U : Finset ℤ := Finset.Icc (-(((L - 1) / 2 : ℕ) : ℤ)) (((L / 2 : ℕ) : ℤ))
  have hinj : ∀ k₁ k₂ : Fin L, signedIdx k₁ = signedIdx k₂ → k₁ = k₂ := fun k₁ k₂ h ↦ by
    dsimp [signedIdx] at h; have := k₁.2; have := k₂.2; split_ifs at h <;> exact Fin.ext (by omega)
  have hS'U : S.image signedIdx ⊆ U := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    dsimp [signedIdx, U]; rw [Finset.mem_Icc]; have := k.2; split_ifs <;> omega
  have hS'card : (S.image signedIdx).card = n := by
    rw [Finset.card_image_of_injective S (fun k₁ k₂ h ↦ hinj k₁ k₂ h), hS]
  have hsumS : (∑ k ∈ S, (1 - Real.cos (2 * Real.pi * ((k : ℕ) : ℝ) / L))) =
      ∑ r ∈ S.image signedIdx, (1 - Real.cos (2 * Real.pi * (r : ℝ) / L)) := by
    rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ hinj k₁ k₂ h)]
    refine Finset.sum_congr rfl fun k _ ↦ by
      dsimp [signedIdx]; split_ifs
      · rfl
      · have hL0 : (L : ℝ) ≠ 0 := by positivity
        rw [show 2 * Real.pi * ((((k : ℕ) : ℤ) - (L : ℤ) : ℤ) : ℝ) / L =
          2 * Real.pi * ((k : ℕ) : ℝ) / L - 2 * Real.pi by push_cast; field_simp [hL0],
          Real.cos_sub_two_pi]
  let f : ℤ → ℝ := fun r ↦ 1 - Real.cos (2 * Real.pi * (r : ℝ) / L)
  have hU_bd : ∀ y ∈ U, ((|y| : ℤ) : ℝ) ≤ (L : ℝ) / 2 := fun y hy ↦ by
    rw [Finset.mem_Icc] at hy
    have h1' : ((|y| : ℤ) : ℝ) ≤ ((L / 2 : ℕ) : ℝ) :=
      Int.cast_le.mpr (abs_le.mpr ⟨by omega, by omega⟩)
    have h2 : ((2 * (L / 2) : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.mul_div_le L 2
    push_cast at h2; linarith
  let m := n / 2; let lo : ℤ := if Even n then -(m : ℤ) + 1 else -(m : ℤ)
  have hmL : ((|(m : ℤ)| : ℤ) : ℝ) ≤ (L : ℝ) / 2 := by
    have h2 : ((2 * m : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ L)
    push_cast at h2; rw [abs_of_nonneg (Int.natCast_nonneg m)]; push_cast; linarith
  have hcardW : (Finset.Icc lo (m : ℤ)).card = n := by
    dsimp [lo, m]; have := Nat.div_add_mod n 2; have := Nat.mod_lt n two_pos
    split_ifs with hev
    · have := Nat.even_iff.mp hev; rw [Int.card_Icc]; omega
    · have := Nat.even_iff.not.mp hev; rw [Int.card_Icc]; omega
  have hW_bd : ∀ x ∈ Finset.Icc lo (m : ℤ), f x ≤ f (m : ℤ) := fun x hx ↦ by
    rw [Finset.mem_Icc] at hx; refine one_sub_cos_mono_abs hL ?_ hmL
    rw [abs_of_nonneg (Int.natCast_nonneg m)]
    dsimp [lo] at hx; split_ifs at hx <;> exact abs_le.mpr ⟨by omega, by omega⟩
  have hU_ge : ∀ y ∈ U \ Finset.Icc lo (m : ℤ), f (m : ℤ) ≤ f y := fun y hy ↦ by
    have hyU := (Finset.mem_sdiff.mp hy).1
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hy
    refine one_sub_cos_mono_abs hL ?_ (hU_bd y hyU)
    rw [abs_of_nonneg (Int.natCast_nonneg m)]
    rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0]; dsimp [lo] at hy; split_ifs at hy <;> omega
    · rw [abs_of_neg hy0]; dsimp [lo] at hy; split_ifs at hy <;> omega
  have hsum_le := finset_sum_le_of_threshold f hS'U (hS'card.trans hcardW.symm) (f (m : ℤ))
    hW_bd hU_ge
  rw [freeSectorMinEnergy_def, hsumS]; by_cases hev : Even n
  · simp only [hev, ↓reduceIte, freeSectorEnergyEven_def, lo] at hsum_le ⊢; linarith
  · simp only [hev, ↓reduceIte, freeSectorEnergyOdd_def, lo] at hsum_le ⊢; linarith

/-- Exact thermodynamic gap limit (repairing the $2/\pi$ coefficient to $1/\pi$). -/
theorem tendsto_freeSectorGap_div (n : ℕ → ℕ) (ρ : ℝ)
    (htend : Tendsto (fun L ↦ (n L : ℝ) / L) atTop (nhds ρ)) :
    Tendsto (fun L ↦ freeSectorGap L (n L) / (2 * (L : ℝ))) atTop
      (nhds (ρ - Real.sin (Real.pi * ρ) / Real.pi)) := by
  let c : ℕ → ℝ := fun L ↦ if Even (n L) then Real.cos (Real.pi / L) else 1
  have hpi_div : Tendsto (fun L : ℕ ↦ Real.pi / (L : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hpi_div_ne : Tendsto (fun L : ℕ ↦ Real.pi / (L : ℝ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hpi_div, eventually_atTop.mpr ⟨1, fun L hL ↦
      div_ne_zero Real.pi_ne_zero (Nat.cast_ne_zero.mpr (by omega))⟩⟩
  have hsinc_inv : Tendsto (fun L : ℕ ↦ (Real.pi / L) / Real.sin (Real.pi / L)) atTop (nhds 1) := by
    have h2 : Tendsto (fun L : ℕ ↦ (Real.sin (Real.pi / L) / (Real.pi / L))⁻¹) atTop (nhds 1⁻¹) :=
      (Real.tendsto_sin_div_nhdsNE_zero.comp hpi_div_ne).inv₀ one_ne_zero
    rw [inv_one] at h2; exact h2.congr' (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp [inv_div]⟩)
  have hcos_tend : Tendsto (fun L : ℕ ↦ Real.cos (Real.pi / L)) atTop (nhds 1) := by
    simpa [Real.cos_zero, Function.comp_def] using (Real.continuous_cos.tendsto 0).comp hpi_div
  have hc_tend : Tendsto c atTop (nhds 1) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hcos_tend) ε hε] with L hL
    dsimp [c]; split_ifs
    · exact hL
    · simpa [dist_self] using hε
  have hsin_tend : Tendsto (fun L : ℕ ↦ Real.sin (Real.pi * ((n L : ℝ) / L)) / Real.pi) atTop
      (nhds (Real.sin (Real.pi * ρ) / Real.pi)) :=
    ((Real.continuous_sin.continuousAt.tendsto.comp (tendsto_const_nhds.mul htend)).div_const
      Real.pi)
  have hmain := htend.sub ((hc_tend.mul hsin_tend).mul hsinc_inv)
  rw [one_mul, mul_one] at hmain
  refine hmain.congr' (eventually_atTop.mpr ⟨2, fun L hL ↦ ?_⟩)
  dsimp only; have hL0 : (L : ℝ) ≠ 0 := by positivity
  have hsin_ne : Real.sin (Real.pi / L) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < L)))).ne'
  rw [freeSectorGap_def, freeSectorMinEnergy_def, sub_neg_eq_add]
  dsimp only [c]; have hdiv := Nat.div_add_mod (n L) 2; have hmod := Nat.mod_lt (n L) two_pos
  by_cases hev : Even (n L)
  · have hn_eq : ((2 * (n L / 2) : ℕ) : ℝ) = (n L : ℝ) := by
      have := Nat.even_iff.mp hev; exact_mod_cast (by omega : 2 * (n L / 2) = n L)
    simp only [hev, ↓reduceIte]
    rw [freeSectorEnergyEven_eq_lagrange hL (n L / 2), hn_eq,
      show Real.pi * (n L : ℝ) / L = Real.pi * ((n L : ℝ) / L) by ring]
    field_simp [hL0, hsin_ne, Real.pi_ne_zero]
  · have hn_eq : ((2 * (n L / 2) + 1 : ℕ) : ℝ) = (n L : ℝ) := by
      have := Nat.even_iff.not.mp hev; exact_mod_cast (by omega : 2 * (n L / 2) + 1 = n L)
    simp only [hev, ↓reduceIte, one_mul]
    rw [freeSectorEnergyOdd_eq_lagrange hL (n L / 2), hn_eq,
      show Real.pi * (n L : ℝ) / L = Real.pi * ((n L : ℝ) / L) by ring]
    field_simp [hL0, hsin_ne, Real.pi_ne_zero]

/-- At $\rho = 1/2$, the exact gap limit differs from the paper's $2/\pi$ coefficient. -/
theorem thermodynamicGapLimit_ne_paper_two_div_pi :
    (1 / 2 : ℝ) - Real.sin (Real.pi * (1 / 2)) / Real.pi ≠
      (1 / 2 : ℝ) - 2 / Real.pi * Real.sin (Real.pi * (1 / 2)) := by
  rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  intro h
  have hmul := congrArg (· * Real.pi) (by linarith : (1 : ℝ) / Real.pi = 2 / Real.pi)
  simp [div_mul_cancel₀ _ Real.pi_ne_zero] at hmul

/-- Nonnegativity of the excitation energy density above $-L$ (`\eqref{eq:coeffba}`). -/
theorem energyDensity_nonneg {L n : ℕ} (θ : Fin n → ℝ) :
    0 ≤ ((-(L : ℝ) + ∑ a : Fin n, (2 - 2 * Real.cos (θ a))) - (-(L : ℝ))) / L := by
  rw [sub_neg_eq_add, neg_add_cancel_comm]
  exact div_nonneg (Finset.sum_nonneg fun a _ ↦ by linarith [Real.cos_le_one (θ a)])
    (Nat.cast_nonneg L)

/-- Energy density bound $(E_v - (-L)) / L \le 4 (n / L)$. -/
theorem energyDensity_le_four_mul_ratio {L n : ℕ} (θ : Fin n → ℝ) :
    ((-(L : ℝ) + ∑ a : Fin n, (2 - 2 * Real.cos (θ a))) - (-(L : ℝ))) / L ≤
      4 * ((n : ℝ) / L) := by
  rw [sub_neg_eq_add, neg_add_cancel_comm]
  have hsum : (∑ a : Fin n, (2 - 2 * Real.cos (θ a))) ≤ 4 * (n : ℝ) := by
    calc ∑ a : Fin n, (2 - 2 * Real.cos (θ a))
        ≤ ∑ _a : Fin n, (4 : ℝ) :=
          Finset.sum_le_sum fun a _ ↦ by linarith [Real.neg_one_le_cos (θ a)]
      _ = 4 * (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg L)).trans_eq (by ring)

/-- Uniform finite energy-density upper bound $(E_v - (-L)) / L \le 4$ for $n \le L$. -/
theorem energyDensity_le_four {L n : ℕ} (hL : 0 < L) (hn : n ≤ L) (θ : Fin n → ℝ) :
    ((-(L : ℝ) + ∑ a : Fin n, (2 - 2 * Real.cos (θ a))) - (-(L : ℝ))) / L ≤ 4 := by
  have hratio : (n : ℝ) / L ≤ 1 := (div_le_one (Nat.cast_pos.mpr hL)).mpr (by exact_mod_cast hn)
  linarith [energyDensity_le_four_mul_ratio (L := L) θ]

end Papers.arxiv_2205_03425

end
