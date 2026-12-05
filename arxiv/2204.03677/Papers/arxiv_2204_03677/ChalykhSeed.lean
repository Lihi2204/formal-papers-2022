module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Martin Vrabec, "Bispectrality
   of $AG_2$ Calogero-Moser-Sutherland system", arXiv:2204.03677 (v1),
   https://arxiv.org/abs/2204.03677, DOI: https://doi.org/10.1007/s11040-022-09440-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03677.FirstDualDefs
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Asymptotic Expansion of $\mathcal{D}_1$ and Chalykh Seed Polynomial $Q(z)$

Establishes, under standard Lean axioms, the degree-`(-1)` asymptotic expansion of `ag2FirstCoeff`
(Lemma 5.1), defines `chalykhMu`, `chalykhFactor`, `chalykhC`, and the repaired seed polynomial
`ag2SeedPoly` ($Q(z)$) together with a counterexample `ag2SeedPolyTeX` to the source paper's
$s^2 \gamma^2$ typo, and proves the degree and leading-component comparison for `ag2SeedPoly`.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`):
* Section 5 (, lines 914–1037): Lemma 5.1 (`exists_ag2FirstCoeff_expanded`),
  `chalykhMu`, `chalykhFactor`, `chalykhC`, `ag2SeedPoly`, `eval_ag2SeedPoly_mul_exp_mem`.
* Section 6 (, lines 1213–1238): `ag2SeedPoly`.

## Formalization notes

* Lines 986, 1000, and 1225 write $Q(z) = \prod_{\gamma \in G_{2,+}} \prod_{s \in A_\gamma}
  (\langle \gamma, z \rangle^2 - s^2 \gamma^2)$, which fails $Q(z \pm s\gamma) = 0$ on
  $\langle \gamma, z \rangle = 0$ since $\langle \gamma, z \pm s\gamma \rangle^2 = (s\gamma^2)^2$.
  `ag2SeedPolyTeX_mul_exp_notMem_ag2QuasiInvariantSubring` gives a counterexample at $\omega = 1$,
  $x = (0, 1)$, $m \ge 1$; `ag2SeedPoly` repairs the constant term to $(s\gamma^2)^2$.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2204_03677

/-! ### 1. Lemma 5.1: Asymptotic Expansion of `ag2FirstCoeff` -/

section FirstCoeffExpansion

/-- Asymptotic constant $\kappa_\tau$ for `ag2FirstDualOp`: `3` on $\pm 2\beta_j$, `1` on
$\pm 2\alpha_j$, and `0` elsewhere. -/
noncomputable def ag2FirstKappa (ω : ℂ) (τ : Fin 2 → ℂ) : ℂ := by
  classical
  exact if (1 / 2 : ℂ) • τ ∈ g2ShortRoots ω then 3
    else if (1 / 2 : ℂ) • τ ∈ g2LongRoots ω then 1 else 0

theorem ag2FirstKappa_of_mem_g2ShortRoots {ω : ℂ} {u : Fin 2 → ℂ} (hu : u ∈ g2ShortRoots ω) :
    ag2FirstKappa ω ((2 : ℂ) • u) = 3 := by
  classical
  unfold ag2FirstKappa; simp only [show (1 / 2 : ℂ) • ((2 : ℂ) • u) = u by rw [smul_smul]; norm_num,
    hu, ↓reduceIte]

theorem ag2FirstKappa_of_mem_g2LongRoots {ω : ℂ} (hω : ω ≠ 0) {u : Fin 2 → ℂ}
    (hu : u ∈ g2LongRoots ω) : ag2FirstKappa ω ((2 : ℂ) • u) = 1 := by
  classical
  have hnotS := Finset.disjoint_left.mp (disjoint_g2LongRoots_g2ShortRoots hω) hu
  unfold ag2FirstKappa; simp only [show (1 / 2 : ℂ) • ((2 : ℂ) • u) = u by rw [smul_smul]; norm_num,
    hnotS, hu, ↓reduceIte]

theorem ag2FirstKappa_of_notMem {ω : ℂ} {τ : Fin 2 → ℂ} (hτ : τ ∉ twoG2Shifts ω) :
    ag2FirstKappa ω τ = 0 := by
  classical
  have hnotG : (1 / 2 : ℂ) • τ ∉ g2Roots ω :=
    fun hu ↦ hτ (mem_twoG2Shifts.mpr ⟨_, hu, by rw [smul_smul]; norm_num⟩)
  rw [mem_g2Roots, not_or] at hnotG; unfold ag2FirstKappa; simp only [hnotG.1, hnotG.2, ↓reduceIte]

theorem neg_mem_g2ShortRoots_iff {ω : ℂ} {v : Fin 2 → ℂ} :
    -v ∈ g2ShortRoots ω ↔ v ∈ g2ShortRoots ω := by
  simp only [mem_g2ShortRoots]
  exact ⟨fun ⟨i, h⟩ ↦ ⟨i, h.elim (fun e ↦ Or.inr (neg_eq_iff_eq_neg.mp e)) (fun e ↦ Or.inl
    (neg_inj.mp e))⟩, fun ⟨i, h⟩ ↦ ⟨i, h.elim (fun e ↦ Or.inr (by rw [e]))
      (fun e ↦ Or.inl (by rw [e, neg_neg]))⟩⟩

theorem neg_mem_g2LongRoots_iff {ω : ℂ} {v : Fin 2 → ℂ} :
    -v ∈ g2LongRoots ω ↔ v ∈ g2LongRoots ω := by
  simp only [mem_g2LongRoots]
  exact ⟨fun ⟨i, h⟩ ↦ ⟨i, h.elim (fun e ↦ Or.inr (neg_eq_iff_eq_neg.mp e)) (fun e ↦ Or.inl
    (neg_inj.mp e))⟩, fun ⟨i, h⟩ ↦ ⟨i, h.elim (fun e ↦ Or.inr (by rw [e]))
      (fun e ↦ Or.inl (by rw [e, neg_neg]))⟩⟩

/-- Negation invariance `ag2FirstKappa ω (-τ) = ag2FirstKappa ω τ`. -/
@[simp] theorem ag2FirstKappa_neg (ω : ℂ) (τ : Fin 2 → ℂ) :
    ag2FirstKappa ω (-τ) = ag2FirstKappa ω τ := by
  classical
  unfold ag2FirstKappa; simp only [smul_neg, neg_mem_g2ShortRoots_iff, neg_mem_g2LongRoots_iff]

theorem ag2FirstKappa_two_smul_ag2Beta (ω : ℂ) (j : Fin 3) :
    ag2FirstKappa ω ((2 : ℂ) • ag2Beta ω j) = 3 :=
  ag2FirstKappa_of_mem_g2ShortRoots (mem_g2ShortRoots.mpr ⟨j, Or.inl rfl⟩)

theorem ag2FirstKappa_two_smul_ag2Alpha {ω : ℂ} (hω : ω ≠ 0) (j : Fin 3) :
    ag2FirstKappa ω ((2 : ℂ) • ag2Alpha ω j) = 1 :=
  ag2FirstKappa_of_mem_g2LongRoots hω (mem_g2LongRoots.mpr ⟨j, Or.inl rfl⟩)

private lemma ag2FirstKappa_weylGroup_of_subset {ω : ℂ} (hω : ω ≠ 0) {cfg : RootConfig 2}
    (hsub : cfg.roots ⊆ ag2Roots ω) {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    (hw : w ∈ weylGroup cfg) (τ : Fin 2 → ℂ) : ag2FirstKappa ω (w τ) = ag2FirstKappa ω τ := by
  classical
  unfold ag2FirstKappa
  simp only [← map_smul, weylGroup_mem_g2ShortRoots_iff_of_subset hω hsub hw,
    weylGroup_mem_g2LongRoots_iff_of_subset hω hsub hw]

theorem ag2FirstKappa_weylGroup {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)} (hw : w ∈ weylGroup (ag2Config ω hω m hm))
    (τ : Fin 2 → ℂ) : ag2FirstKappa ω (w τ) = ag2FirstKappa ω τ :=
  ag2FirstKappa_weylGroup_of_subset hω (by simp) hw τ

theorem ag2FirstKappa_ne_zero {ω : ℂ} {τ : Fin 2 → ℂ} (hτ : τ ∈ twoG2Shifts ω) :
    ag2FirstKappa ω τ ≠ 0 := by
  classical
  obtain ⟨u, hu, rfl⟩ := mem_twoG2Shifts.mp hτ
  unfold ag2FirstKappa; simp only [show (1 / 2 : ℂ) • ((2 : ℂ) • u) = u by rw [smul_smul]; norm_num]
  rcases mem_g2Roots.mp hu with hL | hS <;> [by_cases hS' : u ∈ g2ShortRoots ω; skip] <;> simp_all

/-- Rational inverse hyperplane term `c / ⟨γ, z⟩` in `RatFuncn 2`. -/
noncomputable def invDotTerm (γ : Fin 2 → ℂ) (c : ℂ) : RatFuncn 2 :=
  algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (MvPolynomial.C c) /
    algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (MvPolynomial.dotLinearForm γ)

theorem invDotTerm_def (γ : Fin 2 → ℂ) (c : ℂ) :
    invDotTerm γ c =
      algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (MvPolynomial.C c) /
        algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (MvPolynomial.dotLinearForm γ) := by
  rfl

private lemma invDotTerm_add (γ : Fin 2 → ℂ) (c₁ c₂ : ℂ) :
    invDotTerm γ c₁ + invDotTerm γ c₂ = invDotTerm γ (c₁ + c₂) := by
  rw [invDotTerm, invDotTerm, invDotTerm, ← add_div, ← map_add, ← map_add]

theorem invDotTerm_sub (γ : Fin 2 → ℂ) (c₁ c₂ : ℂ) :
    invDotTerm γ c₁ - invDotTerm γ c₂ = invDotTerm γ (c₁ - c₂) := by
  rw [invDotTerm, invDotTerm, invDotTerm, ← sub_div, ← map_sub, ← map_sub]

theorem invDotTerm_zero (γ : Fin 2 → ℂ) : invDotTerm γ 0 = 0 := by simp [invDotTerm]

private lemma invDotTerm_neg_vec (γ : Fin 2 → ℂ) (c : ℂ) :
    invDotTerm (-γ) (-c) = invDotTerm γ c := by
  have hdot : MvPolynomial.dotLinearForm (-γ) = -MvPolynomial.dotLinearForm γ := by
    rw [← neg_one_smul ℂ γ, MvPolynomial.dotLinearForm_smul, neg_one_smul]
  simp only [invDotTerm, hdot, map_neg, neg_div_neg_eq]

theorem algebraMap_C_mul_invDotTerm (k c : ℂ) (γ : Fin 2 → ℂ) :
    algebraMap ℂ (RatFuncn 2) k * invDotTerm γ c = invDotTerm γ (k * c) := by
  rw [invDotTerm, invDotTerm, mul_div_assoc',
    IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ) (RatFuncn 2),
    MvPolynomial.algebraMap_eq, ← map_mul, ← map_mul]

theorem sum_invDotTerm {ι : Type*} (s : Finset ι) (γ : Fin 2 → ℂ) (f : ι → ℂ) :
    ∑ i ∈ s, invDotTerm γ (f i) = invDotTerm γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [invDotTerm_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, invDotTerm_add]

theorem ratFuncDeg_invDotTerm_le {γ : Fin 2 → ℂ} (hγ : γ ≠ 0) (c : ℂ) :
    ratFuncDeg (invDotTerm γ c) ≤ ((-1 : ℤ) : WithBot ℤ) := by
  by_cases hc : c = 0
  · rw [hc, invDotTerm_zero, ratFuncDeg_zero]; exact bot_le
  · rw [invDotTerm, ratFuncDeg_div (by simpa using hc) (mt MvPolynomial.dotLinearForm_eq_zero_iff.mp
      hγ), MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_dotLinearForm hγ]; simp

private lemma exists_list_ratLinFactor_expanded (fs : List ((Fin 2 → ℂ) × ℂ × ℂ))
    (hne : ∀ p ∈ fs, p.1 ≠ 0) : ∃ R : RatFuncn 2, ratFuncDeg R ≤ ((-2 : ℤ) : WithBot ℤ) ∧
      (fs.map fun p ↦ ratLinFactor p.1 p.2.1 p.2.2).prod =
        1 - (fs.map fun p ↦ invDotTerm p.1 p.2.1).sum + R := by
  have hsum_deg : ∀ ls : List ((Fin 2 → ℂ) × ℂ × ℂ), (∀ p ∈ ls, p.1 ≠ 0) →
      ratFuncDeg (ls.map fun p ↦ invDotTerm p.1 p.2.1).sum ≤ ((-1 : ℤ) : WithBot ℤ) := by
    intro ls hls; induction ls with
    | nil => simp
    | cons q qs ih =>
      rw [List.map_cons, List.sum_cons]; exact (ratFuncDeg_add_le _ _).trans (max_le
        (ratFuncDeg_invDotTerm_le (hls q List.mem_cons_self) _)
        (ih fun p hp ↦ hls p (List.mem_cons_of_mem _ hp)))
  induction fs with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons hd tl ih =>
    obtain ⟨R_tl, hR_tl, hprod_tl⟩ := ih fun p hp ↦ hne p (List.mem_cons_of_mem _ hp)
    have hhd := hne hd List.mem_cons_self
    set L₀ := -invDotTerm hd.1 hd.2.1
    set R₀ := ratLinFactor hd.1 hd.2.1 hd.2.2 - (1 + L₀)
    have hR₀ : ratFuncDeg R₀ ≤ ((-2 : ℤ) : WithBot ℤ) := by
      simpa [R₀, L₀, invDotTerm, sub_eq_add_neg] using ratFuncDeg_ratLinFactor_sub_inv hhd hd.2.1
        hd.2.2
    set S_tl := -(tl.map fun p ↦ invDotTerm p.1 p.2.1).sum
    have hS_tl : ratFuncDeg S_tl ≤ ((-1 : ℤ) : WithBot ℤ) := by
      rw [ratFuncDeg_neg]; exact hsum_deg tl fun p hp ↦ hne p (List.mem_cons_of_mem _ hp)
    refine ⟨R_tl + R₀ * (1 + S_tl + R_tl) + L₀ * (S_tl + R_tl), ?_, ?_⟩
    · have h1SR : ratFuncDeg (1 + S_tl + R_tl) ≤ ((0 : ℤ) : WithBot ℤ) :=
        (ratFuncDeg_add_le _ _).trans (max_le
          ((ratFuncDeg_add_le _ _).trans (max_le (by simp) (hS_tl.trans (by decide))))
          (hR_tl.trans (by decide)))
      have hSR : ratFuncDeg (S_tl + R_tl) ≤ ((-1 : ℤ) : WithBot ℤ) :=
        (ratFuncDeg_add_le _ _).trans (max_le hS_tl (hR_tl.trans (by decide)))
      have hR₀m : ratFuncDeg (R₀ * (1 + S_tl + R_tl)) ≤ ((-2 : ℤ) : WithBot ℤ) := by
        rw [ratFuncDeg_mul]; exact (add_le_add hR₀ h1SR).trans_eq rfl
      have hL₀d : ratFuncDeg L₀ ≤ ((-1 : ℤ) : WithBot ℤ) := by
        rw [ratFuncDeg_neg]; exact ratFuncDeg_invDotTerm_le hhd hd.2.1
      have hL₀m : ratFuncDeg (L₀ * (S_tl + R_tl)) ≤ ((-2 : ℤ) : WithBot ℤ) := by
        rw [ratFuncDeg_mul]; exact (add_le_add hL₀d hSR).trans_eq rfl
      exact (ratFuncDeg_add_le _ _).trans (max_le ((ratFuncDeg_add_le _ _).trans
        (max_le hR_tl hR₀m)) hL₀m)
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, hprod_tl,
      show ratLinFactor hd.1 hd.2.1 hd.2.2 = 1 + L₀ + R₀ from by dsimp [R₀]; ring]
    dsimp only [S_tl, L₀]; ring

private lemma disjoint_g2LongPosRoots_g2ShortPosRoots {ω : ℂ} (hω : ω ≠ 0) :
    Disjoint (g2LongPosRoots ω) (g2ShortPosRoots ω) :=
  (disjoint_g2LongRoots_g2ShortRoots hω).mono (by rw [g2LongRoots_def]; exact
    Finset.subset_union_left) (by rw [g2ShortRoots_def]; exact Finset.subset_union_left)

private noncomputable def ag2AsympSum (ω : ℂ) (m : ℕ) (τ : Fin 2 → ℂ) : RatFuncn 2 :=
  ∑ γ ∈ g2PosRoots ω,
    invDotTerm γ (bilinPair τ γ * ((ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ) : ℕ) : ℂ))

private lemma ag2AsympSum_unrolled {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (τ : Fin 2 → ℂ) :
    ag2AsympSum ω m τ =
      invDotTerm (ag2Alpha ω 0) (bilinPair τ (ag2Alpha ω 0) * (m : ℂ)) +
      invDotTerm (ag2Alpha ω 1) (bilinPair τ (ag2Alpha ω 1) * (m : ℂ)) +
      invDotTerm (ag2Alpha ω 2) (bilinPair τ (ag2Alpha ω 2) * (m : ℂ)) +
      invDotTerm (ag2Beta ω 0) (bilinPair τ (ag2Beta ω 0) * (3 * (m : ℂ) + 1)) +
      invDotTerm (ag2Beta ω 1) (bilinPair τ (ag2Beta ω 1) * (3 * (m : ℂ) + 1)) +
      invDotTerm (ag2Beta ω 2) (bilinPair τ (ag2Beta ω 2) * (3 * (m : ℂ) + 1)) := by
  classical
  rw [ag2AsympSum, g2PosRoots_def, Finset.sum_union (disjoint_g2LongPosRoots_g2ShortPosRoots hω),
    g2LongPosRoots_def, g2ShortPosRoots_def,
    Finset.sum_image (fun i _ j _ hij ↦ ag2Alpha_injective hω hij),
    Finset.sum_image (fun i _ j _ hij ↦ ag2Beta_injective hω hij),
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [ag2Mult_ag2Alpha, ag2Mult_two_smul_ag2Alpha hω, add_zero, ag2Mult_ag2Beta hω,
    ag2Mult_two_smul_ag2Beta hω, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring

private lemma ratMapLinearEquiv_ag2AsympSum_of_subset {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    {cfg : RootConfig 2} (hsub : cfg.roots ⊆ ag2Roots ω)
    {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)} (hw : w ∈ weylGroup cfg) (τ : Fin 2 → ℂ) :
    ratMapLinearEquiv w (ag2AsympSum ω m τ) = ag2AsympSum ω m (w τ) := by
  classical
  have hw_ip := bilinPair_weylGroup hw
  let term : (Fin 2 → ℂ) → (Fin 2 → ℂ) → RatFuncn 2 := fun σ γ ↦
    invDotTerm γ (bilinPair σ γ * ((ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ) : ℕ) : ℂ))
  have hfull : ∀ σ : Fin 2 → ℂ,
      ag2AsympSum ω m σ = algebraMap ℂ (RatFuncn 2) (1 / 2 : ℂ) * ∑ γ ∈ g2Roots ω, term σ γ := by
    intro σ
    have hg2 : g2Roots ω = g2PosRoots ω ∪ (g2PosRoots ω).image Neg.neg := by
      rw [g2Roots_def, g2LongRoots_def, g2ShortRoots_def, g2PosRoots_def, Finset.image_union]
      ext v; simp only [Finset.mem_union]; tauto
    have hsub_pos : g2PosRoots ω ⊆ ag2PosRoots ω := by
      rw [ag2PosRoots_def]; exact Finset.subset_union_left
    have hdisj := (disjoint_ag2PosRoots_neg hω).mono hsub_pos (Finset.image_subset_image hsub_pos)
    have hneg_eq : ∀ γ : Fin 2 → ℂ, term σ (-γ) = term σ γ := fun γ ↦ by
      dsimp only [term]
      rw [bilinPair_neg_right, neg_mul, smul_neg, ag2Mult_neg, ag2Mult_neg, invDotTerm_neg_vec]
    rw [hg2, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ neg_injective h),
      Finset.sum_congr rfl fun γ _ ↦ hneg_eq γ, ← two_mul,
      show (2 : RatFuncn 2) = algebraMap ℂ (RatFuncn 2) 2 from
        (map_ofNat (algebraMap ℂ (RatFuncn 2)) 2).symm,
      ← mul_assoc, ← map_mul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, map_one, one_mul]; rfl
  rw [hfull τ, hfull (w τ), map_mul, AlgEquiv.commutes, map_sum]; congr 1
  refine Finset.sum_nbij' (fun γ ↦ w γ) (fun γ ↦ w.symm γ)
    (fun γ hγ ↦ (weylGroup_mem_g2Roots_iff_of_subset hω hsub hw).mpr hγ)
    (fun γ hγ ↦ (weylGroup_mem_g2Roots_iff_of_subset hω hsub (inv_mem hw)).mpr hγ)
    (fun γ _ ↦ w.symm_apply_apply γ) (fun γ _ ↦ w.apply_symm_apply γ) fun γ _ ↦ ?_
  dsimp only [term, invDotTerm]
  rw [map_div₀, ratMapLinearEquiv_algebraMap, ratMapLinearEquiv_algebraMap,
    ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq, hw_ip, ← map_smul,
    ag2Mult_weylGroup_of_subset hω m hsub hw, ag2Mult_weylGroup_of_subset hω m hsub hw,
    show polyMapLinearEquiv w (MvPolynomial.dotLinearForm γ) = MvPolynomial.dotLinearForm (w γ)
      from by simpa using polyMapLinearEquiv_affineLinearForm hw_ip γ 0]

theorem ag2Alpha_ne_zero {ω : ℂ} (hω : ω ≠ 0) (i : Fin 3) : ag2Alpha ω i ≠ 0 :=
  ne_zero_of_bilinPair_self_ne_zero (bilinPair_ag2Alpha_self_ne_zero hω i)

theorem ag2Beta_ne_zero {ω : ℂ} (hω : ω ≠ 0) (i : Fin 3) : ag2Beta ω i ≠ 0 :=
  ne_zero_of_bilinPair_self_ne_zero (bilinPair_ag2Beta_self_ne_zero hω i)

private lemma exists_firstCoeff_expanded_of_list {ω : ℂ} (m : ℕ) {τ : Fin 2 → ℂ}
    (L : List ((Fin 2 → ℂ) × ℤ × ℤ)) (hne : ∀ p ∈ L, p.1 ≠ 0)
    (hcoeff : ag2FirstCoeff ω m τ = algebraMap ℂ (RatFuncn 2) (ag2FirstKappa ω τ) *
      (L.map fun x ↦ ratLinFactor x.1 (((x.2.2 - x.2.1 : ℤ) : ℂ) * bilinPair x.1 x.1)
        ((x.2.1 : ℂ) * bilinPair x.1 x.1)).prod)
    (hsum : (L.map fun x ↦ invDotTerm x.1
      (((x.2.2 - x.2.1 : ℤ) : ℂ) * bilinPair x.1 x.1)).sum = ag2AsympSum ω m τ) :
    ∃ R : RatFuncn 2, ratFuncDeg R ≤ ((-2 : ℤ) : WithBot ℤ) ∧
      ag2FirstCoeff ω m τ = algebraMap ℂ (RatFuncn 2) (ag2FirstKappa ω τ) -
        algebraMap ℂ (RatFuncn 2) (ag2FirstKappa ω τ) * ag2AsympSum ω m τ + R := by
  obtain ⟨R₀, hR₀, hprod⟩ := exists_list_ratLinFactor_expanded (L.map fun x ↦ (x.1,
    ((x.2.2 - x.2.1 : ℤ) : ℂ) * bilinPair x.1 x.1, (x.2.1 : ℂ) * bilinPair x.1 x.1)) fun p hp ↦ by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp; exact hne x hx
  simp only [List.map_map, Function.comp_def, hsum] at hprod
  refine ⟨algebraMap ℂ (RatFuncn 2) (ag2FirstKappa ω τ) * R₀, ?_, by rw [hcoeff, hprod]; ring⟩
  by_cases hk : ag2FirstKappa ω τ = 0
  · simp [hk]
  · rw [ratFuncDeg_mul, ratFuncDeg_algebraMap_C_of_ne_zero hk, zero_add]; exact hR₀

private lemma exists_firstCoeff_expanded_two_beta_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) :
    ∃ R : RatFuncn 2, ratFuncDeg R ≤ ((-2 : ℤ) : WithBot ℤ) ∧
      ag2FirstCoeff ω m ((2 : ℂ) • ag2Beta ω 0) =
        algebraMap ℂ (RatFuncn 2) (ag2FirstKappa ω ((2 : ℂ) • ag2Beta ω 0)) -
        algebraMap ℂ (RatFuncn 2) (ag2FirstKappa ω ((2 : ℂ) • ag2Beta ω 0)) *
          ag2AsympSum ω m ((2 : ℂ) • ag2Beta ω 0) + R := by
  let L : List ((Fin 2 → ℂ) × ℤ × ℤ) :=
    [(ag2Beta ω 1, 0, 3 * (m : ℤ) + 2), (ag2Beta ω 1, -2, -(3 * (m : ℤ) + 2)),
     (ag2Beta ω 1, 1, 3 * (m : ℤ)), (ag2Beta ω 2, 0, -(3 * (m : ℤ) + 2)),
     (ag2Beta ω 2, 2, 3 * (m : ℤ) + 2), (ag2Beta ω 2, -1, -(3 * (m : ℤ))),
     (ag2Alpha ω 1, 0, -(m : ℤ)), (ag2Alpha ω 2, 0, (m : ℤ)),
     (ag2Beta ω 0, 0, 3 * (m : ℤ) + 2), (ag2Beta ω 0, -1, 3 * (m : ℤ) - 1)]
  refine exists_firstCoeff_expanded_of_list m L ?_ (by
    rw [ag2FirstCoeff_two_smul_ag2Beta_zero_eq_listProd hω m, ag2FirstKappa_two_smul_ag2Beta]) ?_
  · simp only [L, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> dsimp only <;>
      first | exact ag2Alpha_ne_zero hω _ | exact ag2Beta_ne_zero hω _
  · simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      bilinPair_ag2Alpha_self, bilinPair_ag2Beta_self]
    rw [ag2AsympSum_unrolled hω]
    simp only [bilinPair_smul_left, bilinPair_ag2Beta_ag2Alpha_same,
      bilinPair_comm (ag2Beta ω 0) (ag2Alpha ω 1), bilinPair_ag2Alpha_one_ag2Beta_zero,
      bilinPair_comm (ag2Beta ω 0) (ag2Alpha ω 2), bilinPair_ag2Alpha_two_ag2Beta_zero,
      bilinPair_ag2Beta_self, bilinPair_ag2Beta_zero_one, bilinPair_ag2Beta_zero_two,
      mul_zero, zero_mul, invDotTerm_zero, zero_add]; push_cast
    rw [show 2 * (-(3 / 2 : ℂ) * ω ^ 2) * (m : ℂ) = (-(m : ℂ) - 0) * (3 * ω ^ 2) by ring,
      show 2 * ((3 / 2 : ℂ) * ω ^ 2) * (m : ℂ) = ((m : ℂ) - 0) * (3 * ω ^ 2) by ring,
      show 2 * ((1 / 2 : ℂ) * ω ^ 2) * (3 * (m : ℂ) + 1) = ((3 * (m : ℂ) + 2 - 0) * ω ^ 2) +
        ((-(3 * (m : ℂ) + 2) - (-2)) * ω ^ 2) + ((3 * (m : ℂ) - 1) * ω ^ 2) by ring,
      show 2 * (-(1 / 2 : ℂ) * ω ^ 2) * (3 * (m : ℂ) + 1) = ((-(3 * (m : ℂ) + 2) - 0) * ω ^ 2) +
        ((3 * (m : ℂ) + 2 - 2) * ω ^ 2) + ((-(3 * (m : ℂ)) - (-1)) * ω ^ 2) by ring,
      show 2 * ω ^ 2 * (3 * (m : ℂ) + 1) =
        ((3 * (m : ℂ) + 2 - 0) * ω ^ 2) + ((3 * (m : ℂ) - 1 - (-1)) * ω ^ 2) by ring]
    simp only [← invDotTerm_add]; ring

private lemma exists_firstCoeff_expanded_two_alpha_zero {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) :
    ∃ R : RatFuncn 2, ratFuncDeg R ≤ ((-2 : ℤ) : WithBot ℤ) ∧
      ag2FirstCoeff ω m ((2 : ℂ) • ag2Alpha ω 0) =
        algebraMap ℂ (RatFuncn 2) (ag2FirstKappa ω ((2 : ℂ) • ag2Alpha ω 0)) -
        algebraMap ℂ (RatFuncn 2) (ag2FirstKappa ω ((2 : ℂ) • ag2Alpha ω 0)) *
          ag2AsympSum ω m ((2 : ℂ) • ag2Alpha ω 0) + R := by
  let L : List ((Fin 2 → ℂ) × ℤ × ℤ) :=
    [(ag2Beta ω 1, 0, 3 * (m : ℤ) + 2), (ag2Beta ω 1, -1, 3 * (m : ℤ)),
     (ag2Beta ω 1, -2, 3 * (m : ℤ) - 2), (ag2Beta ω 2, 0, 3 * (m : ℤ) + 2),
     (ag2Beta ω 2, -1, 3 * (m : ℤ)), (ag2Beta ω 2, -2, 3 * (m : ℤ) - 2),
     (ag2Alpha ω 1, 0, (m : ℤ)), (ag2Alpha ω 2, 0, (m : ℤ)),
     (ag2Alpha ω 0, 0, (m : ℤ)), (ag2Alpha ω 0, -1, (m : ℤ) - 1)]
  refine exists_firstCoeff_expanded_of_list m L ?_ (by
    rw [ag2FirstCoeff_two_smul_ag2Alpha_zero_eq_listProd hω m,
      ag2FirstKappa_two_smul_ag2Alpha hω, map_one, one_mul]) ?_
  · simp only [L, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> dsimp only <;>
      first | exact ag2Alpha_ne_zero hω _ | exact ag2Beta_ne_zero hω _
  · simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      bilinPair_ag2Alpha_self, bilinPair_ag2Beta_self]
    rw [ag2AsympSum_unrolled hω]
    simp only [bilinPair_smul_left, bilinPair_ag2Alpha_self, bilinPair_ag2Alpha_zero_one,
      bilinPair_ag2Alpha_zero_two, bilinPair_ag2Alpha_ag2Beta_same,
      bilinPair_ag2Alpha_zero_ag2Beta_one, bilinPair_ag2Alpha_zero_ag2Beta_two,
      mul_zero, zero_mul, invDotTerm_zero]; push_cast
    rw [show 2 * (3 * ω ^ 2) * (m : ℂ) =
        (((m : ℂ) - 0) * (3 * ω ^ 2)) + (((m : ℂ) - 1 - (-1)) * (3 * ω ^ 2)) by ring,
      show 2 * ((3 / 2 : ℂ) * ω ^ 2) * (m : ℂ) = (((m : ℂ) - 0) * (3 * ω ^ 2)) by ring,
      show 2 * ((3 / 2 : ℂ) * ω ^ 2) * (3 * (m : ℂ) + 1) = ((3 * (m : ℂ) + 2 - 0) * ω ^ 2) +
        ((3 * (m : ℂ) - (-1)) * ω ^ 2) + ((3 * (m : ℂ) - 2 - (-2)) * ω ^ 2) by ring]
    simp only [← invDotTerm_add]; ring

/-- **Lemma 5.1** (, eq. `(5.1)`): asymptotic expansion of
`ag2FirstCoeff ω m τ` across `twoG2Shifts ω`. -/
theorem exists_ag2FirstCoeff_expanded {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) {τ : Fin 2 → ℂ}
    (hτ : τ ∈ twoG2Shifts ω) :
    ∃ R : RatFuncn 2, ratFuncDeg R ≤ ((-2 : ℤ) : WithBot ℤ) ∧
      ag2FirstCoeff ω m τ =
        algebraMap ℂ (RatFuncn 2) (ag2FirstKappa ω τ) -
        algebraMap ℂ (RatFuncn 2) (ag2FirstKappa ω τ) *
          ∑ γ ∈ g2PosRoots ω,
            algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
              (MvPolynomial.C (bilinPair τ γ *
                ((ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ) : ℕ) : ℂ))) /
            algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
              (MvPolynomial.dotLinearForm γ) + R := by
  let E : (Fin 2 → ℂ) → Prop := fun v ↦
    ∃ R : RatFuncn 2, ratFuncDeg R ≤ ((-2 : ℤ) : WithBot ℤ) ∧ ag2FirstCoeff ω m ((2 : ℂ) • v) =
      algebraMap ℂ (RatFuncn 2) (ag2FirstKappa ω ((2 : ℂ) • v)) -
        algebraMap ℂ (RatFuncn 2) (ag2FirstKappa ω ((2 : ℂ) • v)) *
          ag2AsympSum ω m ((2 : ℂ) • v) + R
  have hsub : (ag2Config ω hω 1 le_rfl).roots ⊆ ag2Roots ω := by simp
  have htrans : ∀ {v₀ : Fin 2 → ℂ} {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)},
      w ∈ weylGroup (ag2Config ω hω 1 le_rfl) → E v₀ → E (w v₀) := by
    intro v₀ w hw ⟨R₀, hR₀, hexp₀⟩
    refine ⟨ratMapLinearEquiv w R₀, by rw [ratFuncDeg_ratMapLinearEquiv]; exact hR₀, ?_⟩
    have himg := congrArg (ratMapLinearEquiv w) hexp₀
    rwa [ratMapLinearEquiv_ag2FirstCoeff_of_subset hω m hsub hw, map_add, map_sub, map_mul,
      AlgEquiv.commutes, ← ag2FirstKappa_weylGroup_of_subset hω hsub hw,
      ratMapLinearEquiv_ag2AsympSum_of_subset hω m hsub hw, map_smul] at himg
  obtain ⟨u, hu, rfl⟩ := mem_twoG2Shifts.mp hτ
  rcases mem_g2Roots.mp hu with huL | huS
  · obtain ⟨w, hw, rfl⟩ := exists_weylGroup_ag2Alpha_zero hω 1 le_rfl huL
    exact htrans hw (exists_firstCoeff_expanded_two_alpha_zero hω m)
  · obtain ⟨w, hw, rfl⟩ := exists_weylGroup_ag2Beta_zero hω 1 le_rfl huS
    exact htrans hw (exists_firstCoeff_expanded_two_beta_zero hω m)

end FirstCoeffExpansion

/-! ### 2. Generalized Chalykh Functions and Repaired Seed Polynomial $Q(z)$ -/

section ChalykhDefsAndSeed

private lemma analyticOnNhd_bilinPair_left {n : ℕ} (τ : Fin n → ℂ) :
    AnalyticOnNhd ℂ (fun y : Fin n → ℂ ↦ bilinPair y τ) Set.univ := by
  simpa [bilinPair_comm] using analyticOnNhd_bilinPair_right τ

theorem analyticOnNhd_eval_mul_exp {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    AnalyticOnNhd ℂ (fun z : Fin n → ℂ ↦ MvPolynomial.eval z P * Complex.exp (bilinPair z x))
      Set.univ :=
  (AnalyticOnNhd.eval_mvPolynomial P).mul fun z hz ↦ (analyticOnNhd_bilinPair_left x z hz).cexp

/-- Chalykh eigenvalue function $\mu(x) = \sum_{\tau \in S} \kappa_\tau (e^{\langle x, \tau \rangle}
- 1)$. -/
noncomputable def chalykhMu (S : Finset (Fin 2 → ℂ)) (κ : (Fin 2 → ℂ) → ℂ)
    (x : Fin 2 → ℂ) : ℂ := ∑ τ ∈ S, κ τ * (Complex.exp (bilinPair x τ) - 1)

theorem chalykhMu_def (S : Finset (Fin 2 → ℂ)) (κ : (Fin 2 → ℂ) → ℂ) :
    chalykhMu S κ = fun x ↦ ∑ τ ∈ S, κ τ * (Complex.exp (bilinPair x τ) - 1) := by rfl

@[simp] theorem chalykhMu_apply (S : Finset (Fin 2 → ℂ)) (κ : (Fin 2 → ℂ) → ℂ) (x : Fin 2 → ℂ) :
    chalykhMu S κ x = ∑ τ ∈ S, κ τ * (Complex.exp (bilinPair x τ) - 1) := by rfl

theorem analyticOnNhd_chalykhMu (S : Finset (Fin 2 → ℂ)) (κ : (Fin 2 → ℂ) → ℂ) :
    AnalyticOnNhd ℂ (chalykhMu S κ) Set.univ := fun x _ ↦ Finset.analyticAt_fun_sum S fun τ _ ↦
  analyticAt_const.mul (((analyticOnNhd_bilinPair_left τ x (mem_univ x)).cexp).sub analyticAt_const)

/-- One-step directional factor
$F_\gamma(x) = \sum_{\tau \in S} \kappa_\tau \langle \tau, \gamma \rangle e^{\langle x, \tau
\rangle}$ appearing in Lemma 5.2. -/
noncomputable def chalykhFactor (S : Finset (Fin 2 → ℂ)) (κ : (Fin 2 → ℂ) → ℂ)
    (γ x : Fin 2 → ℂ) : ℂ := ∑ τ ∈ S, κ τ * bilinPair τ γ * Complex.exp (bilinPair x τ)

theorem chalykhFactor_def (S : Finset (Fin 2 → ℂ)) (κ : (Fin 2 → ℂ) → ℂ) (γ : Fin 2 → ℂ) :
    chalykhFactor S κ γ = fun x ↦ ∑ τ ∈ S, κ τ * bilinPair τ γ * Complex.exp (bilinPair x τ) := by
  rfl

@[simp] theorem chalykhFactor_apply (S : Finset (Fin 2 → ℂ)) (κ : (Fin 2 → ℂ) → ℂ)
    (γ x : Fin 2 → ℂ) :
    chalykhFactor S κ γ x = ∑ τ ∈ S, κ τ * bilinPair τ γ * Complex.exp (bilinPair x τ) := by rfl

theorem analyticOnNhd_chalykhFactor (S : Finset (Fin 2 → ℂ)) (κ : (Fin 2 → ℂ) → ℂ)
    (γ : Fin 2 → ℂ) : AnalyticOnNhd ℂ (chalykhFactor S κ γ) Set.univ := fun x _ ↦
  Finset.analyticAt_fun_sum S fun τ _ ↦
    analyticAt_const.mul ((analyticOnNhd_bilinPair_left τ x (mem_univ x)).cexp)

/-- Normalization factor $c(x) = \frac{(12m+3)!}{8} \prod_{\gamma \in G_{2,+}}
F_\gamma(x)^{m_\gamma + m_{2\gamma}}$ for the Chalykh construction of the $AG_2$ Baker–Akhiezer
function. -/
noncomputable def chalykhC (ω : ℂ) (m : ℕ) (S : Finset (Fin 2 → ℂ)) (κ : (Fin 2 → ℂ) → ℂ)
    (x : Fin 2 → ℂ) : ℂ := (((Nat.factorial (12 * m + 3) : ℕ) : ℂ) / 8) *
  ∏ γ ∈ g2PosRoots ω, chalykhFactor S κ γ x ^ (ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ))

theorem chalykhC_def (ω : ℂ) (m : ℕ) (S : Finset (Fin 2 → ℂ)) (κ : (Fin 2 → ℂ) → ℂ) :
    chalykhC ω m S κ = fun x ↦ (((Nat.factorial (12 * m + 3) : ℕ) : ℂ) / 8) * ∏ γ ∈ g2PosRoots ω,
      chalykhFactor S κ γ x ^ (ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ)) := by rfl

@[simp] theorem chalykhC_apply (ω : ℂ) (m : ℕ) (S : Finset (Fin 2 → ℂ)) (κ : (Fin 2 → ℂ) → ℂ)
    (x : Fin 2 → ℂ) :
    chalykhC ω m S κ x = (((Nat.factorial (12 * m + 3) : ℕ) : ℂ) / 8) * ∏ γ ∈ g2PosRoots ω,
      chalykhFactor S κ γ x ^ (ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ)) := by rfl

theorem analyticOnNhd_chalykhC (ω : ℂ) (m : ℕ) (S : Finset (Fin 2 → ℂ)) (κ : (Fin 2 → ℂ) → ℂ) :
    AnalyticOnNhd ℂ (chalykhC ω m S κ) Set.univ := fun x _ ↦ analyticAt_const.mul
  (Finset.analyticAt_fun_prod (g2PosRoots ω) fun γ _ ↦
    ((analyticOnNhd_chalykhFactor S κ γ x (mem_univ x)).pow _))

/-- Repaired seed polynomial
$Q(z) = \prod_{\gamma \in G_{2,+}} \prod_{s \in A_\gamma}
(\langle \gamma, z \rangle^2 - (s \langle \gamma, \gamma \rangle)^2)$, correcting the typo
$s^2 \gamma^2$ in the source paper. -/
noncomputable def ag2SeedPoly (ω : ℂ) (m : ℕ) : MvPolynomial (Fin 2) ℂ :=
  ∏ γ ∈ g2PosRoots ω, ∏ s ∈ Finset.Icc 1 (ag2Mult ω m γ) ∪
      (Finset.Icc 1 (ag2Mult ω m ((2 : ℂ) • γ))).image (fun t ↦ ag2Mult ω m γ + 2 * t),
    (MvPolynomial.dotLinearForm γ ^ 2 - MvPolynomial.C (((s : ℂ) * bilinPair γ γ) ^ 2))

theorem ag2SeedPoly_def (ω : ℂ) (m : ℕ) :
    ag2SeedPoly ω m = ∏ γ ∈ g2PosRoots ω, ∏ s ∈ Finset.Icc 1 (ag2Mult ω m γ) ∪
        (Finset.Icc 1 (ag2Mult ω m ((2 : ℂ) • γ))).image (fun t ↦ ag2Mult ω m γ + 2 * t),
      (MvPolynomial.dotLinearForm γ ^ 2 - MvPolynomial.C (((s : ℂ) * bilinPair γ γ) ^ 2)) := by
  rfl

@[simp] theorem eval_ag2SeedPoly (ω : ℂ) (m : ℕ) (z : Fin 2 → ℂ) :
    MvPolynomial.eval z (ag2SeedPoly ω m) = ∏ γ ∈ g2PosRoots ω, ∏ s ∈
        Finset.Icc 1 (ag2Mult ω m γ) ∪
          (Finset.Icc 1 (ag2Mult ω m ((2 : ℂ) • γ))).image (fun t ↦ ag2Mult ω m γ + 2 * t),
      (bilinPair γ z ^ 2 - ((s : ℂ) * bilinPair γ γ) ^ 2) := by
  rw [ag2SeedPoly_def, map_prod]; refine Finset.prod_congr rfl fun γ _ ↦ ?_
  rw [map_prod]; exact Finset.prod_congr rfl fun s _ ↦ by
    simp only [map_sub, map_pow, MvPolynomial.eval_C, eval_dotLinearForm_eq_bilinPair]

/-- For every `ω`, `m`, and `x`, the function $Q(z) e^{\langle z, x \rangle}$ belongs to the
quasi-invariant ring `ag2QuasiInvariantSubring ω m`. -/
theorem eval_ag2SeedPoly_mul_exp_mem (ω : ℂ) (m : ℕ) (x : Fin 2 → ℂ) :
    (fun z ↦ MvPolynomial.eval z (ag2SeedPoly ω m) * Complex.exp (bilinPair z x)) ∈
      ag2QuasiInvariantSubring ω m := by
  rw [mem_ag2QuasiInvariantSubring]
  have hvan : ∀ {γ : Fin 2 → ℂ}, γ ∈ g2PosRoots ω → ∀ {s : ℕ},
      s ∈ Finset.Icc 1 (ag2Mult ω m γ) ∪
        (Finset.Icc 1 (ag2Mult ω m ((2 : ℂ) • γ))).image (fun t ↦ ag2Mult ω m γ + 2 * t) →
      ∀ {z : Fin 2 → ℂ}, bilinPair γ z = 0 →
        MvPolynomial.eval (z + (s : ℂ) • γ) (ag2SeedPoly ω m) *
            Complex.exp (bilinPair (z + (s : ℂ) • γ) x) =
          MvPolynomial.eval (z - (s : ℂ) • γ) (ag2SeedPoly ω m) *
            Complex.exp (bilinPair (z - (s : ℂ) • γ) x) := by
    intro γ hγ s hs z hz
    have heq0 : ∀ ε : ℂ, ε = 1 ∨ ε = -1 →
        MvPolynomial.eval (z + (ε * (s : ℂ)) • γ) (ag2SeedPoly ω m) = 0 := fun ε hε ↦ by
      rw [eval_ag2SeedPoly]; refine Finset.prod_eq_zero hγ (Finset.prod_eq_zero hs ?_)
      rw [bilinPair_add_right, bilinPair_smul_right, hz, zero_add, mul_assoc, mul_pow]
      rcases hε with rfl | rfl <;> ring
    have h1 := heq0 1 (Or.inl rfl); have h2 := heq0 (-1) (Or.inr rfl)
    simp only [one_mul, neg_one_mul, neg_smul, ← sub_eq_add_neg] at h1 h2
    rw [h1, h2, zero_mul, zero_mul]
  refine ⟨analyticOnNhd_eval_mul_exp (ag2SeedPoly ω m) x, fun j s hs z hz ↦
    hvan (mem_g2PosRoots.mpr (Or.inl (mem_g2LongPosRoots.mpr ⟨j, rfl⟩)))
      (by rw [ag2Mult_ag2Alpha]; exact Finset.mem_union_left _ hs) hz, fun j s hs z hz ↦ ?_⟩
  by_cases hω : ω = 0
  · subst hω; have h0 : ag2Beta 0 j = 0 := by ext k; fin_cases j <;> fin_cases k <;> simp
    simp [h0]
  · exact hvan (mem_g2PosRoots.mpr (Or.inr (mem_g2ShortPosRoots.mpr ⟨j, rfl⟩)))
      (by rw [ag2Mult_ag2Beta hω, ag2Mult_two_smul_ag2Beta hω]; simpa using hs) hz

/-- Literal expression for $Q(z)$ printed at lines 986 and 1225 of the source paper, using
$s^2 \gamma^2$ instead of $(s \gamma^2)^2$. -/
noncomputable def ag2SeedPolyTeX (ω : ℂ) (m : ℕ) : MvPolynomial (Fin 2) ℂ :=
  ∏ γ ∈ g2PosRoots ω, ∏ s ∈ Finset.Icc 1 (ag2Mult ω m γ) ∪
      (Finset.Icc 1 (ag2Mult ω m ((2 : ℂ) • γ))).image (fun t ↦ ag2Mult ω m γ + 2 * t),
    (MvPolynomial.dotLinearForm γ ^ 2 - MvPolynomial.C ((s : ℂ) ^ 2 * bilinPair γ γ))

theorem ag2SeedPolyTeX_def (ω : ℂ) (m : ℕ) :
    ag2SeedPolyTeX ω m = ∏ γ ∈ g2PosRoots ω, ∏ s ∈ Finset.Icc 1 (ag2Mult ω m γ) ∪
        (Finset.Icc 1 (ag2Mult ω m ((2 : ℂ) • γ))).image (fun t ↦ ag2Mult ω m γ + 2 * t),
      (MvPolynomial.dotLinearForm γ ^ 2 - MvPolynomial.C ((s : ℂ) ^ 2 * bilinPair γ γ)) := by rfl

@[simp] theorem eval_ag2SeedPolyTeX (ω : ℂ) (m : ℕ) (z : Fin 2 → ℂ) :
    MvPolynomial.eval z (ag2SeedPolyTeX ω m) = ∏ γ ∈ g2PosRoots ω, ∏ s ∈
        Finset.Icc 1 (ag2Mult ω m γ) ∪
          (Finset.Icc 1 (ag2Mult ω m ((2 : ℂ) • γ))).image (fun t ↦ ag2Mult ω m γ + 2 * t),
      (bilinPair γ z ^ 2 - (s : ℂ) ^ 2 * bilinPair γ γ) := by
  rw [ag2SeedPolyTeX_def, map_prod]; refine Finset.prod_congr rfl fun γ _ ↦ ?_
  rw [map_prod]; exact Finset.prod_congr rfl fun s _ ↦ by
    simp only [map_sub, map_pow, MvPolynomial.eval_C, eval_dotLinearForm_eq_bilinPair]

private lemma ne_zero_of_sub_eq {a b s : ℕ} (hZ : (a : ℤ) ≠ b * (s : ℤ) ^ 2)
    (h : (a : ℂ) - (b : ℂ) * (s : ℂ) ^ 2 = 0) : False := hZ (by exact_mod_cast sub_eq_zero.mp h)

private lemma factor_ag2SeedPolyTeX_ne_zero {γ : Fin 2 → ℂ} (hγ : γ ∈ g2PosRoots 1)
    {s : ℕ} (hs1 : 1 ≤ s) :
    bilinPair γ (ag2Alpha 1 0) ^ 2 - (s : ℂ) ^ 2 * bilinPair γ γ ≠ 0 := by
  have hZ : (9 : ℤ) ≠ 3 * (s : ℤ) ^ 2 ∧ (9 : ℤ) ≠ 12 * (s : ℤ) ^ 2 ∧
      (9 : ℤ) ≠ 4 * (s : ℤ) ^ 2 := by
    rcases (by omega : (s : ℤ) = 1 ∨ 2 ≤ (s : ℤ)) with h | h <;> refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  rcases mem_g2PosRoots.mp hγ with hL | hS
  · obtain ⟨i, rfl⟩ := mem_g2LongPosRoots.mp hL
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [bilinPair_ag2Alpha_self]; norm_num
      exact fun h ↦ ne_zero_of_sub_eq hZ.1 (by push_cast; linear_combination h)
    · rw [bilinPair_comm, bilinPair_ag2Alpha_zero_one, bilinPair_ag2Alpha_self]; norm_num
      exact fun h ↦ ne_zero_of_sub_eq hZ.2.1 (by push_cast; linear_combination 4 * h)
    · rw [bilinPair_comm, bilinPair_ag2Alpha_zero_two, bilinPair_ag2Alpha_self]; norm_num
      exact fun h ↦ ne_zero_of_sub_eq hZ.2.1 (by push_cast; linear_combination 4 * h)
  · obtain ⟨i, rfl⟩ := mem_g2ShortPosRoots.mp hS
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [bilinPair_ag2Beta_ag2Alpha_same, bilinPair_ag2Beta_self]; simpa using (by omega : s ≠ 0)
    · rw [bilinPair_comm, bilinPair_ag2Alpha_zero_ag2Beta_one, bilinPair_ag2Beta_self]; norm_num
      exact fun h ↦ ne_zero_of_sub_eq hZ.2.2 (by push_cast; linear_combination 4 * h)
    · rw [bilinPair_comm, bilinPair_ag2Alpha_zero_ag2Beta_two, bilinPair_ag2Beta_self]; norm_num
      exact fun h ↦ ne_zero_of_sub_eq hZ.2.2 (by push_cast; linear_combination 4 * h)

/-- Counterexample for the literal source polynomial `ag2SeedPolyTeX` (Case-1 source discrepancy at
lines 986, 1000, and 1225): for every `m ≥ 1`, `ag2SeedPolyTeX 1 m * exp⟨·, ![0, 1]⟩` fails
quasi-invariance along `⟨α₁, z⟩ = 0` at `z = 0`, `s = 1`. -/
theorem ag2SeedPolyTeX_mul_exp_notMem_ag2QuasiInvariantSubring {m : ℕ} (hm : 1 ≤ m) :
    (fun z ↦ MvPolynomial.eval z (ag2SeedPolyTeX 1 m) * Complex.exp (bilinPair z ![0, 1])) ∉
      ag2QuasiInvariantSubring 1 m := by
  intro hmem
  have hcond := (mem_ag2QuasiInvariantSubring.mp hmem).2.1 0 1
    (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩) 0 (by simp)
  simp only [zero_add, zero_sub, Nat.cast_one, one_smul] at hcond
  have heven : MvPolynomial.eval (-ag2Alpha 1 0) (ag2SeedPolyTeX 1 m) =
      MvPolynomial.eval (ag2Alpha 1 0) (ag2SeedPolyTeX 1 m) := by
    simp only [eval_ag2SeedPolyTeX, bilinPair_neg_right, neg_sq]
  rw [heven] at hcond
  have hQ_ne : MvPolynomial.eval (ag2Alpha 1 0) (ag2SeedPolyTeX 1 m) ≠ 0 := by
    rw [eval_ag2SeedPolyTeX, Finset.prod_ne_zero_iff]
    refine fun γ hγ ↦ Finset.prod_ne_zero_iff.mpr fun s hs ↦ factor_ag2SeedPolyTeX_ne_zero hγ ?_
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image] at hs
    rcases hs with ⟨hs1, _⟩ | ⟨t, ⟨ht1, _⟩, rfl⟩ <;> omega
  have hexp_eq := mul_left_cancel₀ hQ_ne hcond
  have hb1 : bilinPair (ag2Alpha 1 0) ![0, 1] = sqrt3C := by
    rw [bilinPair_def, Fin.sum_univ_two]; simp
  rw [hb1, bilinPair_neg_left, hb1] at hexp_eq
  have hreal : Real.exp (Real.sqrt 3) = Real.exp (-Real.sqrt 3) :=
    Complex.ofReal_injective (by simpa [sqrt3C_def, Complex.ofReal_exp] using hexp_eq)
  have hsqrt : -Real.sqrt 3 < Real.sqrt 3 := by
    have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3); linarith
  exact (Real.exp_strictMono hsqrt).ne hreal.symm

private lemma homogeneousComponent_mul_of_totalDegree_le {n : ℕ}
    {q₁ q₂ : MvPolynomial (Fin n) ℂ} {d₁ d₂ : ℕ}
    (hq₁ : q₁.totalDegree ≤ d₁) (hq₂ : q₂.totalDegree ≤ d₂) :
    (q₁ * q₂).homogeneousComponent (d₁ + d₂) =
      q₁.homogeneousComponent d₁ * q₂.homogeneousComponent d₂ := by
  ext μ
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with hμ
  · refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hdeg_sum : ab.1.degree + ab.2.degree = μ.degree := by
      rw [← map_add, Finset.mem_antidiagonal.mp hab]
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    by_cases h1 : q₁.coeff ab.1 = 0; · simp [h1]
    by_cases h2 : q₂.coeff ab.2 = 0; · simp [h2]
    have hle1 : ab.1.degree ≤ d₁ := (Finsupp.degree_apply _).trans_le
      ((MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h1)).trans hq₁)
    have hle2 : ab.2.degree ≤ d₂ := (Finsupp.degree_apply _).trans_le
      ((MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h2)).trans hq₂)
    simp [show ab.1.degree = d₁ by omega, show ab.2.degree = d₂ by omega]
  · symm; refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hdeg_sum : ab.1.degree + ab.2.degree = μ.degree := by
      rw [← map_add, Finset.mem_antidiagonal.mp hab]
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    split_ifs <;> [omega; simp; simp; simp]

private lemma finset_prod_totalDegree_and_homogeneousComponent {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℂ) (d : ι → ℕ) (hdeg : ∀ i ∈ s, (f i).totalDegree ≤ d i) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, d i ∧
      (∏ i ∈ s, f i).homogeneousComponent (∑ i ∈ s, d i) =
        ∏ i ∈ s, (f i).homogeneousComponent (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_one _ ℂ)]
  | insert a s ha ih =>
    obtain ⟨hs_deg, hs_hot⟩ := ih fun i hi ↦ hdeg i (Finset.mem_insert_of_mem hi)
    have ha_deg := hdeg a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact ⟨(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ha_deg hs_deg),
      by rw [homogeneousComponent_mul_of_totalDegree_le ha_deg hs_deg, hs_hot]⟩

private lemma card_ag2_axiomShifts_eq (ω : ℂ) (m : ℕ) (γ : Fin 2 → ℂ) :
    (Finset.Icc 1 (ag2Mult ω m γ) ∪ (Finset.Icc 1 (ag2Mult ω m ((2 : ℂ) • γ))).image
        (fun t ↦ ag2Mult ω m γ + 2 * t)).card = ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ) := by
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]; simp
  · rw [Finset.disjoint_left]; intro s hs₁ hs₂
    rw [Finset.mem_Icc] at hs₁; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs₂
    rw [Finset.mem_Icc] at ht; omega

theorem sum_g2PosRoots_mult_add_two_smul {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) :
    ∑ γ ∈ g2PosRoots ω, (ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ)) = 12 * m + 3 := by
  classical
  rw [g2PosRoots_def, Finset.sum_union (disjoint_g2LongPosRoots_g2ShortPosRoots hω),
    g2LongPosRoots_def, g2ShortPosRoots_def,
    Finset.sum_image (fun i _ j _ hij ↦ ag2Alpha_injective hω hij),
    Finset.sum_image (fun i _ j _ hij ↦ ag2Beta_injective hω hij)]
  simp only [ag2Mult_ag2Alpha, ag2Mult_two_smul_ag2Alpha hω, ag2Mult_ag2Beta hω,
    ag2Mult_two_smul_ag2Beta hω, Finset.sum_const, Finset.card_fin, smul_eq_mul]; omega

private lemma ag2SeedPoly_deg_and_hot {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) :
    (ag2SeedPoly ω m).totalDegree ≤ 2 * (12 * m + 3) ∧
      (ag2SeedPoly ω m).homogeneousComponent (2 * (12 * m + 3)) = ∏ γ ∈ g2PosRoots ω,
        MvPolynomial.dotLinearForm γ ^ (2 * (ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ))) := by
  let A_γ : (Fin 2 → ℂ) → Finset ℕ := fun γ ↦ Finset.Icc 1 (ag2Mult ω m γ) ∪
    (Finset.Icc 1 (ag2Mult ω m ((2 : ℂ) • γ))).image (fun t ↦ ag2Mult ω m γ + 2 * t)
  let fac : (Fin 2 → ℂ) → ℕ → MvPolynomial (Fin 2) ℂ := fun γ s ↦
    MvPolynomial.dotLinearForm γ ^ 2 - MvPolynomial.C (((s : ℂ) * bilinPair γ γ) ^ 2)
  have hinner : ∀ γ ∈ g2PosRoots ω,
      (∏ s ∈ A_γ γ, fac γ s).totalDegree ≤ 2 * (ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ)) ∧
      (∏ s ∈ A_γ γ, fac γ s).homogeneousComponent
        (2 * (ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ))) =
        MvPolynomial.dotLinearForm γ ^ (2 * (ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ))) := by
    intro γ _
    obtain ⟨hd, hh⟩ := finset_prod_totalDegree_and_homogeneousComponent (A_γ γ) (fac γ)
      (fun _ ↦ 2) fun s _ ↦ (MvPolynomial.totalDegree_sub _ _).trans (max_le
        ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2
          (MvPolynomial.isHomogeneous_dotLinearForm γ).totalDegree_le))
        (by rw [MvPolynomial.totalDegree_C]; omega))
    have hsum2 : ∑ _s ∈ A_γ γ, 2 = 2 * (ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ)) := by
      rw [Finset.sum_const, smul_eq_mul, card_ag2_axiomShifts_eq, mul_comm]
    rw [hsum2] at hd hh
    refine ⟨hd, hh.trans ?_⟩
    have hhot : ∀ s, (fac γ s).homogeneousComponent 2 = MvPolynomial.dotLinearForm γ ^ 2 :=
      fun s ↦ by rw [map_sub, MvPolynomial.homogeneousComponent_eq_self
        (by simpa using (MvPolynomial.isHomogeneous_dotLinearForm γ).pow 2),
        MvPolynomial.homogeneousComponent_eq_zero 2 _ (by rw [MvPolynomial.totalDegree_C]; omega),
        sub_zero]
    simp_rw [hhot]; rw [Finset.prod_const, card_ag2_axiomShifts_eq, ← pow_mul]
  obtain ⟨hdeg, hhot⟩ := finset_prod_totalDegree_and_homogeneousComponent
    (g2PosRoots ω) (fun γ ↦ ∏ s ∈ A_γ γ, fac γ s)
    (fun γ ↦ 2 * (ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ))) (fun γ hγ ↦ (hinner γ hγ).1)
  have hsum_tot : ∑ γ ∈ g2PosRoots ω, 2 * (ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ)) =
      2 * (12 * m + 3) := by rw [← Finset.mul_sum, sum_g2PosRoots_mult_add_two_smul hω m]
  rw [hsum_tot] at hdeg hhot
  exact ⟨hdeg, hhot.trans (Finset.prod_congr rfl fun γ hγ ↦ (hinner γ hγ).2)⟩

theorem totalDegree_ag2SeedPoly_le {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) :
    (ag2SeedPoly ω m).totalDegree ≤ 2 * (12 * m + 3) := (ag2SeedPoly_deg_and_hot hω m).1

theorem homogeneousComponent_ag2SeedPoly {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) :
    (ag2SeedPoly ω m).homogeneousComponent (2 * (12 * m + 3)) = ∏ γ ∈ g2PosRoots ω,
      MvPolynomial.dotLinearForm γ ^ (2 * (ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ))) :=
  (ag2SeedPoly_deg_and_hot hω m).2

/-- Exact `1/8` factor comparing the $G_{2,+}$-product $\prod_{\gamma \in G_{2,+}} \langle \gamma, z
\rangle^{m_\gamma + m_{2\gamma}}$ to `(ag2Config ω hω m hm).topHomogeneous`. -/
theorem prod_g2PosRoots_eq_one_eighth_topHomogeneous {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    ∏ γ ∈ g2PosRoots ω,
        MvPolynomial.dotLinearForm γ ^ (ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ)) =
      MvPolynomial.C (1 / 8 : ℂ) * (ag2Config ω hω m hm).topHomogeneous := by
  classical
  have hsub : g2PosRoots ω ⊆ g2Roots ω := by
    rw [g2Roots_def]
    exact Finset.union_subset_union (by rw [g2LongRoots_def]; exact Finset.subset_union_left)
      (by rw [g2ShortRoots_def]; exact Finset.subset_union_left)
  have hdisj_ga := (disjoint_g2Roots_a2Roots hω).mono hsub Finset.subset_union_left
  have htop : (ag2Config ω hω m hm).topHomogeneous =
      (∏ γ ∈ g2PosRoots ω, MvPolynomial.dotLinearForm γ ^ ag2Mult ω m γ) *
      (∏ γ ∈ a2PosRoots ω, MvPolynomial.dotLinearForm γ ^ ag2Mult ω m γ) := by
    rw [RootConfig.topHomogeneous_def, ag2Config_posRoots, ag2PosRoots_def,
      Finset.prod_union hdisj_ga]; rfl
  have ha2 : ∏ γ ∈ a2PosRoots ω, MvPolynomial.dotLinearForm γ ^ ag2Mult ω m γ =
      MvPolynomial.C (8 : ℂ) *
        ∏ γ ∈ g2PosRoots ω, MvPolynomial.dotLinearForm γ ^ ag2Mult ω m ((2 : ℂ) • γ) := by
    rw [a2PosRoots_def, Finset.prod_image (fun i _ j _ hij ↦ ag2Beta_injective hω
      (smul_right_injective (Fin 2 → ℂ) (by norm_num : (2 : ℂ) ≠ 0) hij))]
    have hL1 : ∏ γ ∈ g2LongPosRoots ω,
        MvPolynomial.dotLinearForm γ ^ ag2Mult ω m ((2 : ℂ) • γ) = 1 := by
      rw [g2LongPosRoots_def, Finset.prod_image (fun i _ j _ hij ↦ ag2Alpha_injective hω hij)]
      simp [ag2Mult_two_smul_ag2Alpha hω]
    rw [g2PosRoots_def, Finset.prod_union (disjoint_g2LongPosRoots_g2ShortPosRoots hω), hL1,
      one_mul, g2ShortPosRoots_def,
      Finset.prod_image (fun i _ j _ hij ↦ ag2Beta_injective hω hij)]
    simp only [ag2Mult_two_smul_ag2Beta hω, pow_one, MvPolynomial.dotLinearForm_smul,
      MvPolynomial.smul_eq_C_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    congr 1; rw [← map_pow]; norm_num
  have h18 : (MvPolynomial.C (1 / 8 : ℂ) * MvPolynomial.C (8 : ℂ) :
      MvPolynomial (Fin 2) ℂ) = 1 := by rw [← map_mul]; norm_num
  rw [htop, ha2, mul_left_comm (∏ γ ∈ g2PosRoots ω, _), ← mul_assoc, h18, one_mul,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun γ _ ↦ pow_add _ _ _

end ChalykhDefsAndSeed

end Papers.arxiv_2204_03677
