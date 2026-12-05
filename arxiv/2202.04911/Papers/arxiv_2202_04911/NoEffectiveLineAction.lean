module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengkui Ye, Yanxin Zhao, "The group of
   quasi-isometries of the real line cannot act effectively on the line", arXiv:2202.04911,
   https://arxiv.org/abs/2202.04911, DOI: https://doi.org/10.2140/agt.2023.23.3835. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04911.DiffeomorphismSubgroups
public import Papers.arxiv_2202_04911.AffineSubgroup
public import Papers.arxiv_2202_04911.LeftOrderability

/-!
# Non-Local-Indicability and Non-Effectiveness of Line Actions of $\mathrm{QI}^+(\mathbb{R})$

This module completes the subgroup compatibility, non-local-indicability, and line-action
obstruction results of Ye and Zhao (`arXiv:2202.04911`), under standard Lean axioms:
1. Compatibility of the dilation one-parameter subgroup in `BigAffineGroup` with smooth
   translations in $\mathrm{Diff}_{\mathbb{Z}}(\mathbb{R})$ and
   $\widetilde{\mathrm{PSL}}(2, \mathbb{R})$, yielding the full embedding of `BigAffineGroup`
   into $H \rtimes \mathrm{Diff}_{\mathbb{Z}}(\mathbb{R}) \le \mathrm{QI}([0, \infty))$.
2. Non-local-indicability of $\mathrm{QI}([0, \infty))$, $\mathrm{QI}^+(\mathbb{R})$, and
   $\mathrm{QI}(\mathbb{R})$ via the embedded $(2, 3, 7)$ hyperbolic triangle lift inside
   $\widetilde{\mathrm{PSL}}(2, \mathbb{R})$.
3. Non-existence of effective homeomorphism actions of $\mathrm{QI}^+(\mathbb{R})$ (as well as
   $\mathrm{QI}([0, \infty))$ and $\mathrm{QI}(\mathbb{R})$) on the real line $\mathbb{R}$.

## Main declarations

- `diffZToQIPos_diffeoTranslate`,
  `bigAffineToQIPos_expToBigAffine_eq_psl2CoverToQIPos_translate`,
  `bigAffineToDiffZSemidirect`, `injective_bigAffineToDiffZSemidirect`, `lemma_2_6`:
  compatibility of `BigAffineGroup` with `diffeoTranslate` and `UniversalCoverPSL2.translate`,
  and faithful factorization through $H \rtimes \mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R})$.
- `exists_fg_subgroup_hom_real_eq_one_qiPos`, `lemma_3_2`,
  `not_isLocallyIndicable_orientationPreservingQI`,
  `not_isLocallyIndicable_quasiIsometryGroup_real`: non-local-indicability of
  $\mathrm{QI}([0, \infty))$, $\mathrm{QI}^+(\mathbb{R})$, and $\mathrm{QI}(\mathbb{R})$.
- `not_injective_quasiIsometryGroup_pos_homeomorph`, `theorem_1_3`,
  `not_injective_quasiIsometryGroup_real_homeomorph`: non-effectiveness of actions of
  $\mathrm{QI}([0, \infty))$, $\mathrm{QI}^+(\mathbb{R})$, and $\mathrm{QI}(\mathbb{R})$ on
  $\mathbb{R}$ by homeomorphisms.

## Source correspondence

- `main.tex`:
  - Section 1 (`\label{th2}`, lines 88–91; proof lines 734–750): `theorem_1_3`,
    `not_injective_quasiIsometryGroup_pos_homeomorph`,
    `not_injective_quasiIsometryGroup_real_homeomorph`.
  - Section 2.2 (`\label{lema1}`, lines 285–378): `diffZToQIPos_diffeoTranslate`,
    `bigAffineToDiffZSemidirect`, `injective_bigAffineToDiffZSemidirect`, `lemma_2_6`.
  - Section 3 (Lemma 3.2, lines 449–461): `exists_fg_subgroup_hom_real_eq_one_qiPos`,
    `lemma_3_2`, `not_isLocallyIndicable_orientationPreservingQI`.

-/

public section

open Filter Function Set Topology
open scoped ContDiff DirectSum Manifold NNReal

namespace Papers.arxiv_2202_04911

/-! ### Compatibility of Affine Dilations and Periodic-Lift Translations -/

section AffineSemidirectCompatibility

/-- Conjugating the translation $x \mapsto x + a$ in $\mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R})$
($k \ge 1$) into $\mathrm{QI}([0, \infty))$ yields the dilation class $[x \mapsto e^a x]$. -/
theorem diffZToQIPos_diffeoTranslate {k : ℕ∞ω} (hk : 1 ≤ k) (a : ℝ) :
    diffZToQIPos hk (diffeoTranslate k a) =
      posScaleQIHom ⟨Real.exp a, Real.exp_pos a⟩ := by
  obtain ⟨fa, hfa⟩ := Metric.QuasiIsometryGroup.exists_rep (diffZToQIPos hk (diffeoTranslate k a))
  obtain ⟨B, hB⟩ := diffZToQIPos_approx hk (diffeoTranslate k a) fa hfa
  obtain ⟨L, C, hqi⟩ := fa.isQuasiIsometry
  let fa0 : ℝ := (fa ⟨0, Set.mem_Ici.mpr le_rfl⟩ : ℝ)
  have hfa0_nn : 0 ≤ fa0 := Set.mem_Ici.mp (fa ⟨0, Set.mem_Ici.mpr le_rfl⟩).2
  rw [← hfa, posScaleQIHom_def, Metric.QuasiIsometryGroup.mk_eq_iff]
  refine ⟨max B (L * Real.exp 1 + C + fa0 + Real.exp a * Real.exp 1), fun x ↦ ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq, posScaleSelfQI_apply, posScaleHomeo_apply]
  by_cases hx : Real.exp 1 ≤ x.1
  · have hBx := hB x.1 hx
    rw [diffeoTranslate_apply, Real.exp_add,
      Real.exp_log ((Real.exp_pos 1).trans_le hx), mul_comm] at hBx
    have hxeq : (⟨x.1, (Real.exp_pos 1).le.trans hx⟩ : Set.Ici (0 : ℝ)) = x := Subtype.ext rfl
    rw [hxeq] at hBx
    exact hBx.trans (le_max_left _ _)
  · push Not at hx
    have hx0 : 0 ≤ x.1 := Set.mem_Ici.mp x.2
    have hhi := hqi.1.dist_le x ⟨0, Set.mem_Ici.mpr le_rfl⟩
    rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg hx0] at hhi
    change |(fa x : ℝ) - fa0| ≤ L * x.1 + C at hhi
    have hfax_nn : 0 ≤ (fa x : ℝ) := Set.mem_Ici.mp (fa x).2
    have hfax_le : (fa x : ℝ) ≤ L * Real.exp 1 + C + fa0 := by
      have hLx : L * x.1 ≤ L * Real.exp 1 := mul_le_mul_of_nonneg_left hx.le hqi.1.pos.le
      linarith [(abs_sub_le_iff.mp hhi).1]
    have hscale_nn : 0 ≤ Real.exp a * x.1 := mul_nonneg (Real.exp_pos a).le hx0
    have hscale_le : Real.exp a * x.1 ≤ Real.exp a * Real.exp 1 :=
      mul_le_mul_of_nonneg_left hx.le (Real.exp_pos a).le
    have habs : |(fa x : ℝ) - Real.exp a * x.1| ≤
        L * Real.exp 1 + C + fa0 + Real.exp a * Real.exp 1 := by
      rw [abs_le]
      exact ⟨by linarith [hqi.1.pos, Real.exp_pos 1], by linarith [Real.exp_pos a, Real.exp_pos 1]⟩
    exact habs.trans (le_max_right _ _)

/-- Every positive-ray dilation `posScaleQIHom t` equals the image of `diffeoTranslate k (ln t)`
under `diffZToQIPos hk`. -/
theorem posScaleQIHom_eq_diffZToQIPos_log {k : ℕ∞ω} (hk : 1 ≤ k) (t : {t : ℝ // 0 < t}) :
    posScaleQIHom t = diffZToQIPos hk (diffeoTranslate k (Real.log t.1)) := by
  rw [diffZToQIPos_diffeoTranslate hk (Real.log t.1)]
  congr 1
  exact Subtype.ext (Real.exp_log t.2).symm

/-- The exponential one-parameter subgroup `expToBigAffine` in `BigAffineGroup` maps to the same
elements in $\mathrm{QI}([0, \infty))$ as the translation one-parameter subgroup
`UniversalCoverPSL2.translate` in $\widetilde{\mathrm{PSL}}(2, \mathbb{R})$. -/
theorem bigAffineToQIPos_expToBigAffine_eq_psl2CoverToQIPos_translate (a : Multiplicative ℝ) :
    bigAffineToQIPos (expToBigAffine a) =
      psl2CoverToQIPos (Dynamics.UniversalCoverPSL2.translate a) := by
  obtain ⟨r, rfl⟩ := Multiplicative.ofAdd.surjective a
  rw [bigAffineToQIPos_expToBigAffine, psl2CoverToQIPos_def, psl2CoverToDiffZ_translate,
    diffZToQIPos_diffeoTranslate]

private noncomputable def bigAffineToDiffZSemidirectFun {k : ℕ∞ω} (hk : 1 ≤ k)
    (g : BigAffineGroup) :
    sublinearQISubgroup ⋊[diffZConjSublinearAut hk] periodicLiftDiffeoSubgroup k :=
  SemidirectProduct.inl ⟨directSumToQIPos g.left, directSumToQIPos_mem_sublinearQISubgroup g.left⟩ *
    SemidirectProduct.inr (diffeoTranslate k (Real.log g.right.1))

private lemma diffZSemidirectToQIPos_bigAffineFun {k : ℕ∞ω} (hk : 1 ≤ k) (g : BigAffineGroup) :
    diffZSemidirectToQIPos hk (bigAffineToDiffZSemidirectFun hk g) = bigAffineToQIPos g := by
  dsimp only [bigAffineToDiffZSemidirectFun]
  rw [map_mul, diffZSemidirectToQIPos_inl, diffZSemidirectToQIPos_inr,
    ← posScaleQIHom_eq_diffZToQIPos_log hk g.right, bigAffineToQIPos_apply]

/-- Canonical group homomorphism embedding `BigAffineGroup` into the semidirect product
$H \rtimes \mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R})$ ($k \ge 1$). -/
noncomputable def bigAffineToDiffZSemidirect {k : ℕ∞ω} (hk : 1 ≤ k) :
    BigAffineGroup →*
      (sublinearQISubgroup ⋊[diffZConjSublinearAut hk] periodicLiftDiffeoSubgroup k) where
  toFun := bigAffineToDiffZSemidirectFun hk
  map_one' := (injective_diffZSemidirectToQIPos hk) (by
    rw [diffZSemidirectToQIPos_bigAffineFun, map_one, map_one])
  map_mul' g₁ g₂ := (injective_diffZSemidirectToQIPos hk) (by
    rw [diffZSemidirectToQIPos_bigAffineFun, map_mul, map_mul,
      diffZSemidirectToQIPos_bigAffineFun, diffZSemidirectToQIPos_bigAffineFun])

/-- `bigAffineToQIPos` factors through `bigAffineToDiffZSemidirect hk` and
`diffZSemidirectToQIPos hk`. -/
@[simp]
theorem diffZSemidirectToQIPos_comp_bigAffineToDiffZSemidirect {k : ℕ∞ω} (hk : 1 ≤ k) :
    (diffZSemidirectToQIPos hk).comp (bigAffineToDiffZSemidirect hk) = bigAffineToQIPos := by
  ext g
  exact diffZSemidirectToQIPos_bigAffineFun hk g

/-- `bigAffineToDiffZSemidirect hk` is injective for every $k \ge 1$. -/
theorem injective_bigAffineToDiffZSemidirect {k : ℕ∞ω} (hk : 1 ≤ k) :
    Function.Injective (bigAffineToDiffZSemidirect hk) :=
  Function.Injective.of_comp (f := diffZSemidirectToQIPos hk) (by
    change Function.Injective ((diffZSemidirectToQIPos hk).comp (bigAffineToDiffZSemidirect hk))
    rw [diffZSemidirectToQIPos_comp_bigAffineToDiffZSemidirect]
    exact injective_bigAffineToQIPos)

/-- Both $\mathrm{QI}([0, \infty))$ and the semidirect product
$H \rtimes \mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R})$ ($k \ge 1$) contain an isomorphic copy of
$\mathbb{R}_{>0} \ltimes \bigoplus_{i \in [1, \infty)} \mathbb{R}$ (`BigAffineGroup`), whose
generators $A_t$ (`posScaleQIHom t`) and $B_{i, s}$ (`posSublinearQI i s`) satisfy all four
defining relations. -/
theorem lemma_2_6 {k : ℕ∞ω} (hk : 1 ≤ k) :
    Function.Injective bigAffineToQIPos ∧
      Function.Injective (bigAffineToDiffZSemidirect hk) ∧
      (diffZSemidirectToQIPos hk).comp (bigAffineToDiffZSemidirect hk) = bigAffineToQIPos ∧
      (∀ (t : {t : ℝ // 0 < t}) (i : Set.Ici (1 : ℝ)) (s : ℝ),
        posScaleQIHom t * posSublinearQI i s * (posScaleQIHom t)⁻¹ =
          posSublinearQI i (s * t.1 ^ (i.1 / (i.1 + 1)))) ∧
      (∀ (i : Set.Ici (1 : ℝ)) (s₁ s₂ : ℝ),
        posSublinearQI i s₁ * posSublinearQI i s₂ = posSublinearQI i (s₁ + s₂)) ∧
      (∀ (i j : Set.Ici (1 : ℝ)) (s₁ s₂ : ℝ),
        posSublinearQI i s₁ * posSublinearQI j s₂ = posSublinearQI j s₂ * posSublinearQI i s₁) ∧
      (∀ t₁ t₂ : {t : ℝ // 0 < t},
        posScaleQIHom t₁ * posScaleQIHom t₂ = posScaleQIHom ⟨t₁.1 * t₂.1, mul_pos t₁.2 t₂.2⟩) :=
  ⟨injective_bigAffineToQIPos, injective_bigAffineToDiffZSemidirect hk,
    diffZSemidirectToQIPos_comp_bigAffineToDiffZSemidirect hk,
    posScaleQIHom_conj_posSublinearQI, posSublinearQI_add, posSublinearQI_comm, posScaleQIHom_mul⟩

end AffineSemidirectCompatibility

/-! ### Non-Local-Indicability of $\mathrm{QI}([0, \infty))$ and $\mathrm{QI}^+(\mathbb{R})$ -/

section NonLocalIndicability

/-- $\mathrm{QI}([0, \infty))$ contains a finitely generated nontrivial subgroup admitting no
nontrivial homomorphism to $(\mathbb{R}, +)$ (`Multiplicative ℝ`) or to $\mathbb{Z}$
(`Multiplicative ℤ`). -/
theorem exists_fg_subgroup_hom_real_eq_one_qiPos :
    ∃ H : Subgroup (Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ))),
      H.FG ∧ Nontrivial H ∧
        (∀ f : H →* Multiplicative ℤ, f = 1) ∧
        (∀ φ : H →* Multiplicative ℝ, φ = 1) := by
  obtain ⟨K, hKfg, hKnt, hKhom⟩ := Dynamics.UniversalCoverPSL2.exists_fg_nonIndicable_subgroup
  let H : Subgroup (Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ))) := K.map psl2CoverToQIPos
  have : Group.FG K := hKfg
  have hHfg : H.FG := Group.fg_of_surjective (psl2CoverToQIPos.subgroupMap_surjective K)
  obtain ⟨x, y, hxy⟩ := hKnt
  have hHnt : Nontrivial H :=
    ⟨⟨psl2CoverToQIPos x.1, x.1, x.2, rfl⟩, ⟨psl2CoverToQIPos y.1, y.1, y.2, rfl⟩,
      fun heq ↦ hxy (Subtype.ext (injective_psl2CoverToQIPos (congrArg Subtype.val heq)))⟩
  have hZ : ∀ f : H →* Multiplicative ℤ, f = 1 := by
    intro f
    let π : K →* H := psl2CoverToQIPos.subgroupMap K
    have hπ_surj : Surjective π := psl2CoverToQIPos.subgroupMap_surjective K
    have hcomp : f.comp π = 1 := hKhom (f.comp π)
    ext z
    obtain ⟨u, rfl⟩ := hπ_surj z
    exact DFunLike.congr_fun hcomp u
  refine ⟨H, hHfg, hHnt, hZ, fun φ ↦ ?_⟩
  by_contra hφ_ne
  have hex : ∃ z : H, φ z ≠ 1 := by
    by_contra! hall; exact hφ_ne (by ext z; exact hall z)
  obtain ⟨z₀, hz₀⟩ := hex
  have : Group.FG H := hHfg
  have : Group.FG φ.range := Group.fg_of_surjective φ.rangeRestrict_surjective
  have : Nontrivial φ.range := ⟨⟨1, ⟨φ z₀, z₀, rfl⟩, hz₀.symm ∘ congrArg Subtype.val⟩⟩
  obtain ⟨q, hq_surj⟩ := Group.IsIndicable.of_biOrdered_fg φ.range
  have htriv := hZ (q.comp φ.rangeRestrict)
  obtain ⟨w, hw⟩ := hq_surj.comp φ.rangeRestrict_surjective (Multiplicative.ofAdd (1 : ℤ))
  have h1 : Multiplicative.ofAdd (1 : ℤ) = 1 := hw.symm.trans (DFunLike.congr_fun htriv w)
  exact one_ne_zero (Multiplicative.ofAdd.injective h1)

/-- $\mathrm{QI}([0, \infty))$ is not locally indicable. -/
theorem lemma_3_2 : ¬ Group.IsLocallyIndicable (Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ))) := by
  intro hLI
  obtain ⟨H, hHfg, hHnt, hZ, _⟩ := exists_fg_subgroup_hom_real_eq_one_qiPos
  have hH_ne_bot : H ≠ ⊥ := by
    intro hbot
    obtain ⟨x, y, hxy⟩ := hHnt
    have hx1 : (x : Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ))) = 1 :=
      Subgroup.mem_bot.mp (hbot ▸ x.2)
    have hy1 : (y : Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ))) = 1 :=
      Subgroup.mem_bot.mp (hbot ▸ y.2)
    exact hxy (Subtype.ext (hx1.trans hy1.symm))
  obtain ⟨f, hf_surj⟩ := hLI H hHfg hH_ne_bot
  rw [hZ f] at hf_surj
  obtain ⟨_, h⟩ := hf_surj (Multiplicative.ofAdd (1 : ℤ))
  exact one_ne_zero (Multiplicative.ofAdd.injective h.symm)

private lemma not_isLocallyIndicable_of_injective {A B : Type*} [Group A] [Group B]
    (hnotA : ¬ Group.IsLocallyIndicable A) (ι : A →* B) (hι : Function.Injective ι) :
    ¬ Group.IsLocallyIndicable B := by
  intro hLI
  refine hnotA fun K hKfg hK_ne ↦ ?_
  have : Group.FG K := hKfg
  obtain ⟨a₀, ha₀⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hK_ne
  have hmap_ne : K.map ι ≠ ⊥ := by
    intro hbot
    have hmem : ι a₀ ∈ (⊥ : Subgroup B) := hbot ▸ ⟨a₀, a₀.2, rfl⟩
    exact ha₀ (Subtype.ext (hι ((Subgroup.mem_bot.mp hmem).trans ι.map_one.symm)))
  have hmap_fg : (K.map ι).FG := Group.fg_of_surjective (ι.subgroupMap_surjective K)
  obtain ⟨f, hf_surj⟩ := hLI (K.map ι) hmap_fg hmap_ne
  exact ⟨f.comp (ι.subgroupMap K), hf_surj.comp (ι.subgroupMap_surjective K)⟩

/-- Canonical injective homomorphism embedding $\mathrm{QI}([0, \infty))$ into
`orientationPreservingQI`. -/
noncomputable def extPosToOrientationPreservingQI :
    Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)) →* orientationPreservingQI :=
  extPosHom.codRestrict orientationPreservingQI extPosHom_mem_orientationPreservingQI

/-- `extPosToOrientationPreservingQI` is injective. -/
theorem injective_extPosToOrientationPreservingQI :
    Function.Injective extPosToOrientationPreservingQI :=
  fun _ _ h ↦ injective_extPosHom (congrArg Subtype.val h)

/-- $\mathrm{QI}^+(\mathbb{R})$ is not locally indicable. -/
theorem not_isLocallyIndicable_orientationPreservingQI :
    ¬ Group.IsLocallyIndicable orientationPreservingQI :=
  not_isLocallyIndicable_of_injective lemma_3_2 extPosToOrientationPreservingQI
    injective_extPosToOrientationPreservingQI

/-- $\mathrm{QI}(\mathbb{R})$ is not locally indicable. -/
theorem not_isLocallyIndicable_quasiIsometryGroup_real :
    ¬ Group.IsLocallyIndicable (Metric.QuasiIsometryGroup ℝ) :=
  not_isLocallyIndicable_of_injective lemma_3_2 extPosHom injective_extPosHom

end NonLocalIndicability

/-! ### Non-Effectiveness of Line Actions -/

section MainObstruction

/-- $\mathrm{QI}([0, \infty))$ cannot act effectively on the real line $\mathbb{R}$ by
homeomorphisms. -/
theorem not_injective_quasiIsometryGroup_pos_homeomorph
    (φ : Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)) →* (ℝ ≃ₜ ℝ)) :
    ¬ Function.Injective φ := by
  intro hφ
  let ψ : Dynamics.UniversalCoverPSL2 →* (ℝ ≃ₜ ℝ) := φ.comp psl2CoverToQIPos
  have hψ : Function.Injective ψ := hφ.comp injective_psl2CoverToQIPos
  rcases lemma_4_3 ψ hψ with ⟨hstrict, ι, I, f, hIo, hId, hf, houtside⟩
  have hdiag_trans : IsTopologicallyDiagonalEmbedding Homeomorph.addRightHom
      (ψ.comp Dynamics.UniversalCoverPSL2.translate) := by
    refine ⟨fun a ↦ hstrict _, ι, I, f, hIo, hId, fun a n x hx ↦ ?_,
      fun a x hx ↦ houtside _ x hx⟩
    have h1 := hf (Dynamics.UniversalCoverPSL2.translate a) n x hx
    have htr : Dynamics.UniversalCoverPSL2.toHomeomorphHom
        (Dynamics.UniversalCoverPSL2.translate a) = Homeomorph.addRightHom a := by
      obtain ⟨r, rfl⟩ := Multiplicative.ofAdd.surjective a
      ext t
      rw [Dynamics.UniversalCoverPSL2.toHomeomorphHom_apply,
        Dynamics.UniversalCoverPSL2.translate_ofAdd_apply,
        Homeomorph.addRightHom_apply, toAdd_ofAdd, add_comm]
    rwa [htr] at h1
  let ρ : BigAffineGroup →* (ℝ ≃ₜ ℝ) := φ.comp bigAffineToQIPos
  have hcomp_eq : ρ.comp expToBigAffine = ψ.comp Dynamics.UniversalCoverPSL2.translate := by
    refine MonoidHom.ext fun a ↦ ?_
    dsimp only [ρ, ψ, MonoidHom.comp_apply]
    rw [bigAffineToQIPos_expToBigAffine_eq_psl2CoverToQIPos_translate]
  rw [← hcomp_eq] at hdiag_trans
  exact theorem_4_8 ρ hdiag_trans (hφ.comp injective_bigAffineToQIPos)

/-- The orientation-preserving quasi-isometry group $\mathrm{QI}^+(\mathbb{R})$ cannot act
effectively on the real line $\mathbb{R}$ by homeomorphisms. -/
theorem theorem_1_3 (φ : orientationPreservingQI →* (ℝ ≃ₜ ℝ)) :
    ¬ Function.Injective φ := fun hφ ↦
  not_injective_quasiIsometryGroup_pos_homeomorph
    (φ.comp extPosToOrientationPreservingQI)
    (hφ.comp injective_extPosToOrientationPreservingQI)

/-- The full quasi-isometry group $\mathrm{QI}(\mathbb{R})$ cannot act effectively on the real line
$\mathbb{R}$ by homeomorphisms. -/
theorem not_injective_quasiIsometryGroup_real_homeomorph
    (φ : Metric.QuasiIsometryGroup ℝ →* (ℝ ≃ₜ ℝ)) :
    ¬ Function.Injective φ := fun hφ ↦
  not_injective_quasiIsometryGroup_pos_homeomorph (φ.comp extPosHom) (hφ.comp injective_extPosHom)

end MainObstruction

end Papers.arxiv_2202_04911

end
