module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihua Wang, Gongxiang Liu, Libin Li,
   "Invariants from the Sweedler power maps on integrals", arXiv:2201.10710v1,
   https://arxiv.org/abs/2201.10710, DOI: https://doi.org/10.1016/j.jalgebra.2022.05.022.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Bialgebra.SweedlerFour
public import PaperLib.Algebra.HopfAlgebra.GaugeEquivalence
public import Mathlib.RingTheory.HopfAlgebra.Quotient
public import Mathlib.RingTheory.Jacobson.Radical
public import Papers.arxiv_2201_10710.TwistedCointegrals

/-!
# Chevalley Property Character Vanishing, Hopf Order, and Section 5 Gauge Invariants

This module formalizes Proposition 4.5, the Hopf order of a nonzero left integral and its gauge
invariance from Section 4, and the full gauge-equivalence statements of Theorem 5.3 and
Corollary 5.5 of Wang–Liu–Li (`arXiv:2201.10710v1`):

1. **Proposition 4.5 (`main.tex` lines 522–526)**:
   `leftIntegral_mem_jacobson_of_not_isSemisimpleRing`, `sweedlerPower_mem_hopfIdeal`,
   `character_eq_zero_of_mem_jacobson`, and `character_sweedlerPower_eq_zero_of_chevalley`.
2. **Hopf order and gauge invariance (`main.tex` lines 528–533)**: `hopfOrder`,
   `hopfOrder_eq_top_iff`, `hopfOrder_eq_natCast_iff`, `hopfOrder_smul`,
   `sweedlerPower_eq_zero_power_iff_of_isGaugeEquivalent`, and `hopfOrder_eq_of_isGaugeEquivalent`.
3. **Section 5 gauge invariants (`main.tex` lines 607–637, 703–705)**: **Theorem 5.3**
   (`nthIndicator_eq_of_isGaugeEquivalent`) and **Corollary 5.5**
   (`finrank_killingRadical_eq_of_isGaugeEquivalent`).
4. **Concrete witnesses**: `HopfAlgebra.SweedlerFour ℚ`
   (`sweedlerFour_chevalley_and_hopfOrder_witness`) and `kleinFourDrinfeldTwist`
   (`kleinFour_gaugeInvariance_witness`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_10710

open Bialgebra Coalgebra HopfAlgebra TensorProduct

universe u v

/-! ### 1. Proposition 4.5: Chevalley Property and Vanishing of Characters on $P_n(\Lambda)$ -/

section Proposition45

private lemma mem_jacobson_of_forall_mul_sq_eq_zero {R : Type*} [Ring R] {x : R}
    (hsq : ∀ y : R, (y * x) * (y * x) = 0) : x ∈ Ring.jacobson R := by
  refine Submodule.mem_sInf.mpr fun m hm ↦ ?_
  by_contra hxm
  have hlt : m < m ⊔ Submodule.span R {x} := lt_of_le_of_ne le_sup_left fun h ↦
    hxm (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hm.2 _ hlt ▸ Submodule.mem_top : (1 : R) ∈ _)
  obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have hu' : 1 - y * x ∈ m := by
    rwa [show 1 - y * x = u by rw [← huv, smul_eq_mul, add_sub_cancel_right]]
  have hprod := m.smul_mem (1 + y * x) hu'
  rw [smul_eq_mul, add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hsq y, sub_zero,
    sub_add_cancel] at hprod
  exact hm.1 (Submodule.eq_top_iff'.mpr fun a ↦ by simpa using m.smul_mem a hprod)

/-- Every left integral $\Lambda$ of a non-semisimple Hopf algebra $A$ over a field $k$ lies in the
Jacobson radical `Ring.jacobson A` (`arXiv:2201.10710v1`, proof of Proposition 4.5, line 526). -/
theorem leftIntegral_mem_jacobson_of_not_isSemisimpleRing {k : Type u} {A : Type v} [Field k]
    [Ring A] [HopfAlgebra k A] (hns : ¬ IsSemisimpleRing A) {Λ : A}
    (hΛ : Λ ∈ TauCeti.leftIntegral k A) : Λ ∈ Ring.jacobson A := by
  have hcounit : Coalgebra.counit (R := k) Λ = 0 := by
    by_contra hne
    exact hns ((HopfAlgebra.isSemisimpleRing_iff_exists_leftIntegral_counit_ne_zero k).mpr
      ⟨Λ, hΛ, hne⟩)
  refine mem_jacobson_of_forall_mul_sq_eq_zero fun y ↦ ?_
  rw [TauCeti.mem_leftIntegral_iff.mp hΛ y, smul_mul_assoc, mul_smul_comm,
    TauCeti.mem_leftIntegral_iff.mp hΛ Λ, hcounit, zero_smul, smul_zero, smul_zero]

private lemma bialgHom_sweedlerPower_of_antipode {R A B : Type*} [CommSemiring R] [Semiring A]
    [HopfAlgebra R A] [Semiring B] [HopfAlgebra R B] (f : A →ₐc[R] B)
    (hfS : ∀ x : A, f (HopfAlgebra.antipode R x) = HopfAlgebra.antipode R (f x)) (n : ℤ) (x : A) :
    f (sweedlerPower R A n x) = sweedlerPower R B n (f x) := by
  classical
  have hrepr (y : A) : Coalgebra.comul (R := R) (f y) =
      ∑ i ∈ (ℛ R y).index, f ((ℛ R y).left i) ⊗ₜ[R] f ((ℛ R y).right i) := by
    rw [← CoalgHomClass.map_comp_comul_apply f y, ← (ℛ R y).eq, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  induction n using Int.induction_on generalizing x with
  | zero =>
      rw [sweedlerPower_zero, sweedlerPower_zero, map_smul, map_one,
        CoalgHomClass.counit_comp_apply]
  | succ m ih =>
      let rf : Coalgebra.Repr R (f x) _ :=
        ⟨(ℛ R x).index, fun i ↦ f ((ℛ R x).left i), fun i ↦ f ((ℛ R x).right i), (hrepr x).symm⟩
      rw [sweedlerPower_add_one_sum m (ℛ R x), sweedlerPower_add_one_sum m rf, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, ih]
  | pred m ih =>
      let rf : Coalgebra.Repr R (f x) _ :=
        ⟨(ℛ R x).index, fun i ↦ f ((ℛ R x).left i), fun i ↦ f ((ℛ R x).right i), (hrepr x).symm⟩
      rw [sweedlerPower_sub_one_sum (-(m : ℤ)) (ℛ R x), sweedlerPower_sub_one_sum (-(m : ℤ)) rf,
        map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, ih, hfS]

/-- Every two-sided Hopf ideal $I$ of a Hopf algebra $A$ over a commutative ring $k$ is stable under
all integer Sweedler power maps $P_n$ ($n \in \mathbb{Z}$). -/
theorem sweedlerPower_mem_hopfIdeal {k : Type u} {A : Type v} [CommRing k] [Ring A]
    [HopfAlgebra k A] (I : Ideal A) [I.IsTwoSided] [I.IsHopfIdeal k] {a : A} (ha : a ∈ I)
    (n : ℤ) : sweedlerPower k A n a ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  let π : A →ₐc[k] A ⧸ I := Bialgebra.Quotient.mkBialgHom I
  have hπ := bialgHom_sweedlerPower_of_antipode π
    (fun x ↦ (HopfAlgebra.Quotient.antipode_mk I x).symm) n a
  have ha0 : π a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  simpa only [π, Bialgebra.Quotient.mkBialgHom_apply, ha0, map_zero] using hπ

private lemma character_eq_zero_of_submodule_lt_top {k : Type u} {A : Type v} [Field k] [Ring A]
    [Algebra k A] {M : Bialgebra.FDModCat k A} {j : A} (W : Submodule A M) (hW_lt : W < ⊤)
    (hjW : ∀ m : M, j • m ∈ W)
    (ih : ∀ U : Bialgebra.FDModCat k A, Module.finrank k U < Module.finrank k M →
      Bialgebra.FDModCat.character U j = 0) :
    Bialgebra.FDModCat.character M j = 0 := by
  have _ : Module.Finite k ↥W :=
    Module.Finite.of_injective (W.subtype.restrictScalars k) Subtype.val_injective
  let MW : Bialgebra.FDModCat k A := Bialgebra.FDModCat.of k A ↥W
  let ι : MW →ₗ[k] M := W.subtype.restrictScalars k
  have hWk_ne : W.restrictScalars k ≠ ⊤ := fun htop ↦
    hW_lt.ne (eq_top_iff.mpr fun m _ ↦ show m ∈ W.restrictScalars k from htop ▸ Submodule.mem_top)
  have hrange : LinearMap.range ι = W.restrictScalars k := by
    ext x; exact LinearMap.mem_range.trans ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have hfin_lt : Module.finrank k MW < Module.finrank k M := by
    rw [(LinearEquiv.ofInjective ι Subtype.val_injective).finrank_eq, hrange]
    exact Submodule.finrank_lt hWk_ne
  let g : M →ₗ[k] MW :=
    { toFun := fun m ↦ ⟨j • m, hjW m⟩
      map_add' := fun x y ↦ Subtype.ext (smul_add j x y)
      map_smul' := fun c m ↦ Subtype.ext <| by
        change j • (c • m) = c • (j • m)
        rw [← IsScalarTower.algebraMap_smul A c m, ← mul_smul, ← Algebra.commutes c j, mul_smul,
          IsScalarTower.algebraMap_smul] }
  have hfg_eq : ι ∘ₗ g = Algebra.lsmul k k M j := LinearMap.ext fun _ ↦ rfl
  have hgf_eq : g ∘ₗ ι = Algebra.lsmul k k MW j := LinearMap.ext fun _ ↦ Subtype.ext rfl
  rw [Bialgebra.FDModCat.character_def, ← hfg_eq, LinearMap.trace_comp_comm' g ι, hgf_eq,
    ← Bialgebra.FDModCat.character_def]
  exact ih MW hfin_lt

/-- Every element $j \in \mathrm{rad}(A)$ of the Jacobson radical has vanishing trace character on
every finite-dimensional left $A$-module $V$ over a field $k$. -/
theorem character_eq_zero_of_mem_jacobson {k : Type u} {A : Type v} [Field k] [Ring A]
    [Algebra k A] (V : Bialgebra.FDModCat k A) {j : A} (hj : j ∈ Ring.jacobson A) :
    Bialgebra.FDModCat.character V j = 0 := by
  suffices ∀ (d : ℕ) (M : Bialgebra.FDModCat k A),
      Module.finrank k M = d → Bialgebra.FDModCat.character M j = 0 from
    this (Module.finrank k V) V rfl
  intro d; refine Nat.strongRecOn d fun d ih M hd ↦ ?_
  by_cases hnt : Nontrivial M
  · obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k) (M := M)
    have hsub : Submodule.span k (s : Set M) ≤ (Submodule.span A (s : Set M)).restrictScalars k :=
      Submodule.span_le.mpr Submodule.subset_span
    have hfg : (⊤ : Submodule A M).FG :=
      ⟨s, le_antisymm le_top fun m _ ↦ hsub (hs.symm ▸ Submodule.mem_top)⟩
    exact character_eq_zero_of_submodule_lt_top (Ring.jacobson A • (⊤ : Submodule A M))
      (Submodule.FG.jacobson_smul_lt top_ne_bot hfg)
      (fun _ ↦ Submodule.smul_mem_smul hj Submodule.mem_top)
      (fun U hlt ↦ ih (Module.finrank k U) (hd ▸ hlt) U rfl)
  · have _ : Subsingleton M := not_nontrivial_iff_subsingleton.mp hnt
    have hf0 : Algebra.lsmul k k M j = 0 := LinearMap.ext fun _ ↦ Subsingleton.elim _ _
    rw [Bialgebra.FDModCat.character_def, hf0, map_zero]

/-- **Proposition 4.5** (`arXiv:2201.10710v1`, lines 522–526): if $A$ is a non-semisimple Hopf
algebra over a field $k$ with the Chevalley property (`(Ring.jacobson A).IsHopfIdeal k`), then for
every left integral $\Lambda \in \int_A^\ell$, every finite-dimensional left $A$-module $V$, and
every $n \in \mathbb{Z}$, $\chi_V(P_n(\Lambda)) = 0$. -/
theorem character_sweedlerPower_eq_zero_of_chevalley {k : Type u} {A : Type v} [Field k] [Ring A]
    [HopfAlgebra k A] (hns : ¬ IsSemisimpleRing A) [(Ring.jacobson A).IsHopfIdeal k] {Λ : A}
    (hΛ : Λ ∈ TauCeti.leftIntegral k A) (V : Bialgebra.FDModCat k A) (n : ℤ) :
    Bialgebra.FDModCat.character V (sweedlerPower k A n Λ) = 0 :=
  character_eq_zero_of_mem_jacobson V (sweedlerPower_mem_hopfIdeal (Ring.jacobson A)
    (leftIntegral_mem_jacobson_of_not_isSemisimpleRing hns hΛ) n)

end Proposition45

/-! ### 2. Hopf Order of a Nonzero Left Integral and Gauge Invariance -/

section HopfOrder

/-- The Hopf order of $\Lambda \in A$ (`arXiv:2201.10710v1`, line 528, following Larson–Montgomery–
Sweedler): the least positive integer $m \ge 1$ such that $P_m(\Lambda) = P_0(\Lambda)$, or `⊤` if
no such positive integer exists. -/
noncomputable def hopfOrder (k A : Type*) [Field k] [Ring A] [HopfAlgebra k A] (Λ : A) : ℕ∞ :=
  sInf {(n : ℕ∞) | ∃ m : ℕ, 1 ≤ m ∧ n = m ∧ sweedlerPower k A m Λ = sweedlerPower k A 0 Λ}

section HopfOrderBasic

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]

/-- `hopfOrder k A Λ = ⊤` if and only if $P_m(\Lambda) \neq P_0(\Lambda)$ for all $m \ge 1$. -/
theorem hopfOrder_eq_top_iff {Λ : A} :
    hopfOrder k A Λ = ⊤ ↔ ∀ m : ℕ, 1 ≤ m → sweedlerPower k A m Λ ≠ sweedlerPower k A 0 Λ := by
  rw [hopfOrder, sInf_eq_top]
  refine ⟨fun h m hm heq ↦ ENat.natCast_ne_top m (h m ⟨m, hm, rfl, heq⟩), ?_⟩
  rintro h _ ⟨m, hm, rfl, heq⟩; exact False.elim (h m hm heq)

/-- For $m \in \mathbb{N}$, `hopfOrder k A Λ = m` if and only if $1 \le m$,
$P_m(\Lambda) = P_0(\Lambda)$, and $P_d(\Lambda) \neq P_0(\Lambda)$ for every $1 \le d < m$. -/
theorem hopfOrder_eq_natCast_iff {Λ : A} {m : ℕ} :
    hopfOrder k A Λ = m ↔ 1 ≤ m ∧ sweedlerPower k A m Λ = sweedlerPower k A 0 Λ ∧
      ∀ d : ℕ, 1 ≤ d → d < m → sweedlerPower k A d Λ ≠ sweedlerPower k A 0 Λ := by
  have hbwd {r : ℕ} (hr1 : 1 ≤ r) (hreq : sweedlerPower k A r Λ = sweedlerPower k A 0 Λ)
      (hrmin : ∀ d : ℕ, 1 ≤ d → d < r → sweedlerPower k A d Λ ≠ sweedlerPower k A 0 Λ) :
      hopfOrder k A Λ = r := by
    refine le_antisymm (sInf_le ⟨r, hr1, rfl, hreq⟩) (le_sInf ?_)
    rintro _ ⟨d, hd1, rfl, hdeq⟩
    exact Nat.cast_le.mpr (le_of_not_gt fun hlt ↦ hrmin d hd1 hlt hdeq)
  refine ⟨fun h ↦ ?_, fun ⟨hm1, hmeq, hmin⟩ ↦ hbwd hm1 hmeq hmin⟩
  classical
  have hex : ∃ d : ℕ, 1 ≤ d ∧ sweedlerPower k A d Λ = sweedlerPower k A 0 Λ := by
    by_contra! hall; exact ENat.natCast_ne_top m (h.symm.trans (hopfOrder_eq_top_iff.mpr hall))
  let m₀ := Nat.find hex
  obtain ⟨hm₀1, hm₀eq⟩ := Nat.find_spec hex
  have hm₀min : ∀ d : ℕ, 1 ≤ d → d < m₀ → sweedlerPower k A d Λ ≠ sweedlerPower k A 0 Λ :=
    fun d hd1 hlt hdeq ↦ Nat.find_min hex hlt ⟨hd1, hdeq⟩
  have hm₀_eq : m₀ = m := Nat.cast_injective (R := ℕ∞) ((hbwd hm₀1 hm₀eq hm₀min).symm.trans h)
  subst hm₀_eq; exact ⟨hm₀1, hm₀eq, hm₀min⟩

/-- Scaling $\Lambda$ by any nonzero scalar $c \in k$ preserves `hopfOrder`. -/
theorem hopfOrder_smul {c : k} (hc : c ≠ 0) (Λ : A) : hopfOrder k A (c • Λ) = hopfOrder k A Λ := by
  simp only [hopfOrder, map_smul, smul_right_inj hc]

end HopfOrderBasic

section HopfOrderGaugeInvariance

variable {k : Type u} {A A' : Type v} [Field k]
  [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring A'] [HopfAlgebra k A'] [FiniteDimensional k A']

/-- Gauge invariance of $P_n(\Lambda) = P_0(\Lambda)$ (`arXiv:2201.10710v1`, lines 529–531): if $A$
and $A'$ are gauge-equivalent finite-dimensional Hopf algebras over $k$ with nonzero left integrals
$\Lambda \in \int_A^\ell$ and $\Lambda' \in \int_{A'}^\ell$, then for every $n \in \mathbb{Z}$,
$P'_n(\Lambda') = P'_0(\Lambda')$ if and only if $P_n(\Lambda) = P_0(\Lambda)$. -/
theorem sweedlerPower_eq_zero_power_iff_of_isGaugeEquivalent
    (hge : HopfAlgebra.IsGaugeEquivalent k A A')
    {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) (hΛ0 : Λ ≠ 0)
    {Λ' : A'} (hΛ' : Λ' ∈ TauCeti.leftIntegral k A') (hΛ'0 : Λ' ≠ 0) (n : ℤ) :
    sweedlerPower k A' n Λ' = sweedlerPower k A' 0 Λ' ↔
      sweedlerPower k A n Λ = sweedlerPower k A 0 Λ := by
  obtain ⟨J, ⟨σ⟩⟩ := HopfAlgebra.isGaugeEquivalent_iff_exists_drinfeldTwist_bialgEquiv.mp hge
  let eJ := TwistDeform.algEquiv J
  let Λ₁ : A := eJ (σ Λ')
  have hσΛ' : σ Λ' = eJ.symm Λ₁ := (eJ.symm_apply_apply (σ Λ')).symm
  have hΛ₁ : Λ₁ ∈ TauCeti.leftIntegral k A :=
    (TwistDeform.ofHopf_mem_leftIntegral_iff J Λ₁).mp
      (σ.apply_mem_leftIntegral_iff.mpr hΛ')
  have hΛ₁0 : Λ₁ ≠ 0 := fun h0 ↦ hΛ'0 (σ.injective (eJ.injective (by simpa [Λ₁] using h0)))
  let t₀ : TauCeti.leftIntegral k A := ⟨Λ, hΛ⟩
  have hspan := (finrank_eq_one_iff_of_ne_zero' t₀ (fun h ↦ hΛ0 (congrArg Subtype.val h))).mp
    (HopfAlgebra.finrank_leftIntegral k A)
  obtain ⟨μ, hμ⟩ := hspan ⟨Λ₁, hΛ₁⟩
  have hμ_val : μ • Λ = Λ₁ := congrArg Subtype.val hμ
  have hμ0 : μ ≠ 0 := fun h0 ↦ hΛ₁0 (by rw [← hμ_val, h0, zero_smul])
  have htrans (m : ℤ) : eJ (σ (sweedlerPower k A' m Λ')) = μ • (twistT J * sweedlerPower k A m Λ) :=
    calc eJ (σ (sweedlerPower k A' m Λ'))
        = eJ (sweedlerPower k (TwistDeform J) m (σ Λ')) :=
          congrArg eJ (map_sweedlerPower σ m Λ')
      _ = μ • eJ (sweedlerPower k (TwistDeform J) m (TwistDeform.ofHopf J Λ)) := by
          rw [hσΛ', ← hμ_val, map_smul, map_smul, map_smul]; rfl
      _ = μ • (twistT J * sweedlerPower k A m Λ) := by
          rw [sweedlerPower_drinfeldTwistDeform_eq_twistT_mul J hΛ m]
  rw [← (eJ.injective.comp σ.injective).eq_iff]
  change eJ (σ (sweedlerPower k A' n Λ')) = eJ (σ (sweedlerPower k A' 0 Λ')) ↔ _
  rw [htrans n, htrans 0, smul_right_inj hμ0, (isUnit_twistT J).mul_right_inj]

/-- Gauge invariance of the Hopf order of a nonzero left integral (`arXiv:2201.10710v1`, lines
528–531): if $A$ and $A'$ are gauge-equivalent finite-dimensional Hopf algebras over $k$ with
nonzero left integrals $\Lambda$ and $\Lambda'$, then `hopfOrder k A Λ = hopfOrder k A' Λ'`. -/
theorem hopfOrder_eq_of_isGaugeEquivalent
    (hge : HopfAlgebra.IsGaugeEquivalent k A A')
    {Λ : A} (hΛ : Λ ∈ TauCeti.leftIntegral k A) (hΛ0 : Λ ≠ 0)
    {Λ' : A'} (hΛ' : Λ' ∈ TauCeti.leftIntegral k A') (hΛ'0 : Λ' ≠ 0) :
    hopfOrder k A Λ = hopfOrder k A' Λ' := by
  simp only [hopfOrder, sweedlerPower_eq_zero_power_iff_of_isGaugeEquivalent hge hΛ hΛ0 hΛ' hΛ'0]

end HopfOrderGaugeInvariance

end HopfOrder

/-! ### 3. Full Gauge-Equivalence Statements of Section 5 (Theorem 5.3 & Corollary 5.5) -/

section Section5GaugeEquivalence

variable {k : Type u} {A A' : Type v} [Field k]
  [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring A'] [HopfAlgebra k A'] [FiniteDimensional k A']

/-- **Theorem 5.3** (`arXiv:2201.10710v1`, lines 607–637): for any gauge-equivalent
finite-dimensional Hopf algebras $A$ and $A'$ over a field $k$ and any $n \in \mathbb{Z}$, the
$n$-th Sweedler–Kashina–Montgomery–Ng–Shimizu indicators coincide: $\nu_n(A) = \nu_n(A')$. -/
theorem nthIndicator_eq_of_isGaugeEquivalent
    (hge : HopfAlgebra.IsGaugeEquivalent k A A') (n : ℤ) :
    nthIndicator k A n = nthIndicator k A' n := by
  obtain ⟨J, ⟨σ⟩⟩ := HopfAlgebra.isGaugeEquivalent_iff_exists_drinfeldTwist_bialgEquiv.mp hge
  exact ((nthIndicator_congr σ n).trans (nthIndicator_drinfeldTwistDeform J n)).symm

/-- **Corollary 5.5** (`arXiv:2201.10710v1`, lines 703–705): the dimension $\dim_k(A^\perp)$ of the
Killing radical is a gauge invariant of finite-dimensional Hopf algebras over $k$. -/
theorem finrank_killingRadical_eq_of_isGaugeEquivalent
    (hge : HopfAlgebra.IsGaugeEquivalent k A A') :
    Module.finrank k (HopfAlgebra.killingRadical k A) =
      Module.finrank k (HopfAlgebra.killingRadical k A') := by
  obtain ⟨J, ⟨σ⟩⟩ := HopfAlgebra.isGaugeEquivalent_iff_exists_drinfeldTwist_bialgEquiv.mp hge
  exact (finrank_killingRadical_eq_of_bialgEquiv_drinfeldTwistDeform J σ).symm

end Section5GaugeEquivalence

/-! ### 4. Concrete Intended-Domain Witnesses on `SweedlerFour ℚ` and `kleinFourDrinfeldTwist` -/

section ConcreteWitnesses

private lemma mem_span_x_sweedlerFour_iff (u : SweedlerFour ℚ) :
    u ∈ Ideal.span ({SweedlerFour.x} : Set (SweedlerFour ℚ)) ↔ u.c1 = 0 ∧ u.cg = 0 := by
  let K : Ideal (SweedlerFour ℚ) :=
    { carrier := {w | w.c1 = 0 ∧ w.cg = 0}
      add_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun _ _ hw ↦ ⟨by simp [hw.1, hw.2], by simp [hw.1, hw.2]⟩ }
  have hle : Ideal.span ({SweedlerFour.x} : Set (SweedlerFour ℚ)) ≤ K :=
    Ideal.span_le.mpr (by rintro _ rfl; exact ⟨rfl, rfl⟩)
  refine ⟨fun hu ↦ hle hu, fun ⟨hc1, hcg⟩ ↦ ?_⟩
  have hdecomp : (u.cx • (1 : SweedlerFour ℚ) + u.cgx • SweedlerFour.g) * SweedlerFour.x = u := by
    ext <;> simp [hc1, hcg]
  exact hdecomp ▸ Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self SweedlerFour.x)

private lemma isMaximal_ker_of_algHom_rat {R : Type*} [Ring R] [Algebra ℚ R] (φ : R →ₐ[ℚ] ℚ) :
    (RingHom.ker φ.toRingHom).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨fun h1 ↦ by simp at h1, fun J b hker hb hbj ↦ ?_⟩
  have hmem : ((φ b)⁻¹ • b - 1) ∈ J := hker <| by
    change φ ((φ b)⁻¹ • b - 1) = 0
    rw [map_sub, map_smul, map_one, smul_eq_mul, inv_mul_cancel₀ (show φ b ≠ 0 from hb), sub_self]
  have hb' : (φ b)⁻¹ • b ∈ J := by rw [← IsScalarTower.algebraMap_smul R]; exact J.smul_mem _ hbj
  have hsub := J.sub_mem hb' hmem
  rwa [sub_sub_cancel] at hsub

/-- On `HopfAlgebra.SweedlerFour ℚ`, the Jacobson radical `Ring.jacobson (SweedlerFour ℚ)` equals
the ideal `Ideal.span {SweedlerFour.x}` spanned over `ℚ` by `x` and `gx`. -/
theorem jacobson_sweedlerFour_eq_span_x :
    Ring.jacobson (SweedlerFour ℚ) = Ideal.span {SweedlerFour.x} := by
  refine le_antisymm (fun u hu ↦ (mem_span_x_sweedlerFour_iff u).mpr ?_) fun u hu ↦ ?_
  · let εPos : SweedlerFour ℚ →ₐ[ℚ] ℚ :=
      SweedlerFour.liftAlgHom 1 0 (by simp) (by norm_num) (by norm_num)
    let εNeg : SweedlerFour ℚ →ₐ[ℚ] ℚ :=
      SweedlerFour.liftAlgHom (-1) 0 (by simp) (by norm_num) (by norm_num)
    have _ := isMaximal_ker_of_algHom_rat εPos
    have _ := isMaximal_ker_of_algHom_rat εNeg
    have h1 : u.c1 + u.cg = 0 := by
      simpa [εPos, SweedlerFour.liftAlgHom_def] using
        Ring.jacobson_le_of_isMaximal (RingHom.ker εPos.toRingHom) hu
    have h2 : u.c1 - u.cg = 0 := by
      simpa [εNeg, SweedlerFour.liftAlgHom_def, sub_eq_add_neg] using
        Ring.jacobson_le_of_isMaximal (RingHom.ker εNeg.toRingHom) hu
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨hc1, hcg⟩ := (mem_span_x_sweedlerFour_iff u).mp hu
    exact mem_jacobson_of_forall_mul_sq_eq_zero fun _ ↦ by ext <;> simp [hc1, hcg]

/-- `Ring.jacobson (SweedlerFour ℚ)` is nilpotent (`Ring.jacobson (SweedlerFour ℚ) ^ 2 = ⊥`). -/
theorem isNilpotent_jacobson_sweedlerFour :
    IsNilpotent (Ring.jacobson (SweedlerFour ℚ)) := by
  refine ⟨2, eq_bot_iff.mpr ?_⟩
  rw [Submodule.pow_succ, Submodule.pow_one, Submodule.mul_le]
  intro u hu v hv
  rw [jacobson_sweedlerFour_eq_span_x, mem_span_x_sweedlerFour_iff] at hu hv
  rw [Submodule.mem_bot]; ext <;> simp [hu.1, hu.2, hv.1, hv.2]

/-- `HopfAlgebra.SweedlerFour ℚ` satisfies the Chevalley property: its Jacobson radical
`Ring.jacobson (SweedlerFour ℚ)` is a Hopf ideal over `ℚ`. -/
theorem isHopfIdeal_jacobson_sweedlerFour :
    (Ring.jacobson (SweedlerFour ℚ)).IsHopfIdeal ℚ := by
  have hmem (u : SweedlerFour ℚ) :
      u ∈ Ring.jacobson (SweedlerFour ℚ) ↔ u.c1 = 0 ∧ u.cg = 0 := by
    rw [jacobson_sweedlerFour_eq_span_x, mem_span_x_sweedlerFour_iff]
  have hqx : ((Ring.jacobson (SweedlerFour ℚ)).restrictScalars ℚ).mkQ SweedlerFour.x = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ((hmem _).mpr ⟨rfl, rfl⟩)
  have hqgx : ((Ring.jacobson (SweedlerFour ℚ)).restrictScalars ℚ).mkQ SweedlerFour.gx = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ((hmem _).mpr ⟨rfl, rfl⟩)
  refine { counit_eq_zero := fun u hu ↦ ?_, map_mkQ_comul_eq_zero := fun u hu ↦ ?_,
           antipode_mem := fun u hu ↦ ?_ }
  · obtain ⟨hc1, hcg⟩ := (hmem u).mp hu
    have hdec := SweedlerFour.basis_decomp u
    rw [hc1, hcg, zero_smul, zero_smul, add_zero, zero_add] at hdec
    rw [← hdec, map_add, map_smul, map_smul, SweedlerFour.counit_x, SweedlerFour.counit_gx,
      smul_zero, smul_zero, add_zero]
  · obtain ⟨hc1, hcg⟩ := (hmem u).mp hu
    have hdec := SweedlerFour.basis_decomp u
    rw [hc1, hcg, zero_smul, zero_smul, add_zero, zero_add] at hdec
    rw [← hdec, map_add, map_smul, map_smul, SweedlerFour.comul_x, SweedlerFour.comul_gx,
      map_add, map_smul, map_smul, map_add, map_add, TensorProduct.map_tmul,
      TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, hqx, hqgx,
      tmul_zero, zero_tmul, add_zero, smul_zero, zero_add, tmul_zero, zero_tmul, add_zero,
      smul_zero]
  · obtain ⟨hc1, hcg⟩ := (hmem u).mp hu; exact (hmem _).mpr ⟨hc1, hcg⟩

local instance instIsHopfIdealJacobsonSweedlerFour :
    (Ring.jacobson (SweedlerFour ℚ)).IsHopfIdeal ℚ :=
  isHopfIdeal_jacobson_sweedlerFour

private noncomputable def sweedlerFourQuotJacobsonBialgEquiv :
    (SweedlerFour ℚ ⧸ Ring.jacobson (SweedlerFour ℚ)) ≃ₐc[ℚ]
      MonoidAlgebra ℚ (Multiplicative (ZMod 2)) := by
  let J₄ := Ring.jacobson (SweedlerFour ℚ)
  let G₂ := Multiplicative (ZMod 2)
  let g₂ : MonoidAlgebra ℚ G₂ := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1
  have h01 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
  have hg₂_sq : g₂ ^ 2 = 1 := by
    rw [sq, MonoidAlgebra.single_mul_single, ← ofAdd_add,
      show (1 + 1 : ZMod 2) = 0 by decide, ofAdd_zero, mul_one, MonoidAlgebra.one_def]
  let φ₀ : SweedlerFour ℚ →ₐ[ℚ] MonoidAlgebra ℚ G₂ :=
    SweedlerFour.liftAlgHom g₂ 0 (by simp) hg₂_sq (by simp)
  have hker : ∀ u ∈ J₄, φ₀ u = 0 := fun u hu ↦ by
    obtain ⟨hc1, hcg⟩ := (mem_span_x_sweedlerFour_iff u).mp (jacobson_sweedlerFour_eq_span_x ▸ hu)
    simp [φ₀, SweedlerFour.liftAlgHom_def, hc1, hcg]
  let fwd : (SweedlerFour ℚ ⧸ J₄) →ₐ[ℚ] MonoidAlgebra ℚ G₂ := Ideal.Quotient.liftₐ J₄ φ₀ hker
  let gQ : SweedlerFour ℚ ⧸ J₄ := Ideal.Quotient.mk J₄ SweedlerFour.g
  let gMonHom : G₂ →* (SweedlerFour ℚ ⧸ J₄) :=
    { toFun := fun z ↦ if Multiplicative.toAdd z = 0 then 1 else gQ
      map_one' := rfl
      map_mul' := fun z₁ z₂ ↦ by
        rw [toAdd_mul]
        have hsq : gQ * gQ = 1 := by
          change Ideal.Quotient.mkₐ ℚ J₄ SweedlerFour.g *
            Ideal.Quotient.mkₐ ℚ J₄ SweedlerFour.g = 1
          rw [← map_mul, SweedlerFour.g_mul_g, map_one]
        rcases h01 (Multiplicative.toAdd z₁) with h₁ | h₁ <;>
          rcases h01 (Multiplicative.toAdd z₂) with h₂ | h₂ <;> rw [h₁, h₂]
        · simp
        · simp [show (1 : ZMod 2) ≠ 0 by decide]
        · simp [show (1 : ZMod 2) ≠ 0 by decide]
        · simp [show (1 + 1 : ZMod 2) = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide, hsq] }
  let bwd : MonoidAlgebra ℚ G₂ →ₐ[ℚ] (SweedlerFour ℚ ⧸ J₄) :=
    MonoidAlgebra.lift ℚ (SweedlerFour ℚ ⧸ J₄) G₂ gMonHom
  have hx0 : Ideal.Quotient.mk J₄ SweedlerFour.x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr <|
    show SweedlerFour.x ∈ Ring.jacobson (SweedlerFour ℚ) from
      jacobson_sweedlerFour_eq_span_x ▸ Ideal.mem_span_singleton_self _
  have hfwd_gQ : fwd gQ = g₂ := SweedlerFour.liftAlgHom_g g₂ 0 (by simp) hg₂_sq (by simp)
  have hfb : bwd.comp fwd = AlgHom.id ℚ (SweedlerFour ℚ ⧸ J₄) := by
    refine Ideal.Quotient.algHom_ext ℚ (SweedlerFour.algHom_ext ?_ ?_)
    · change bwd (fwd gQ) = gQ
      rw [hfwd_gQ]; change bwd (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) = gQ
      rw [MonoidAlgebra.lift_single, one_smul]; rfl
    · change bwd (fwd (Ideal.Quotient.mk J₄ SweedlerFour.x)) = Ideal.Quotient.mk J₄ SweedlerFour.x
      rw [hx0, map_zero, map_zero]
  have hbf : fwd.comp bwd = AlgHom.id ℚ (MonoidAlgebra ℚ G₂) := by
    apply AlgHom.toLinearMap_injective
    refine (MonoidAlgebra.basis G₂ ℚ).ext fun z ↦ ?_
    rw [MonoidAlgebra.basis_apply]
    change fwd (bwd (MonoidAlgebra.single z 1)) = MonoidAlgebra.single z 1
    rw [MonoidAlgebra.lift_single, one_smul]
    rcases h01 (Multiplicative.toAdd z) with ha | ha
    · have hz : z = 1 := Multiplicative.toAdd.injective ha
      subst hz; change fwd 1 = MonoidAlgebra.single 1 1; rw [map_one, MonoidAlgebra.one_def]
    · have hz : z = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective ha
      subst hz; change fwd (if (1 : ZMod 2) = 0 then 1 else gQ) = g₂
      simpa [show (1 : ZMod 2) ≠ 0 by decide] using hfwd_gQ
  let eAlg : (SweedlerFour ℚ ⧸ J₄) ≃ₐ[ℚ] MonoidAlgebra ℚ G₂ := AlgEquiv.ofAlgHom fwd bwd hbf hfb
  have hcounit : (Bialgebra.counitAlgHom ℚ (MonoidAlgebra ℚ G₂)).comp (eAlg : _ →ₐ[ℚ] _) =
      Bialgebra.counitAlgHom ℚ (SweedlerFour ℚ ⧸ J₄) := by
    refine Ideal.Quotient.algHom_ext ℚ (SweedlerFour.algHom_ext ?_ ?_)
    · change Coalgebra.counit (R := ℚ) (fwd gQ) = Coalgebra.counit (R := ℚ) gQ
      rw [hfwd_gQ, Bialgebra.Quotient.counit_mk, SweedlerFour.counit_g]
      exact (MonoidAlgebra.isGroupLikeElem_single_one (R := ℚ)
        (Multiplicative.ofAdd 1)).counit_eq_one
    · change Coalgebra.counit (R := ℚ) (eAlg (Ideal.Quotient.mk J₄ SweedlerFour.x)) =
        Coalgebra.counit (R := ℚ) (Ideal.Quotient.mk J₄ SweedlerFour.x)
      rw [hx0, map_zero, map_zero, map_zero]
  have hcomul : (Algebra.TensorProduct.map (eAlg : _ →ₐ[ℚ] _) (eAlg : _ →ₐ[ℚ] _)).comp
        (Bialgebra.comulAlgHom ℚ (SweedlerFour ℚ ⧸ J₄)) =
      (Bialgebra.comulAlgHom ℚ (MonoidAlgebra ℚ G₂)).comp (eAlg : _ →ₐ[ℚ] _) := by
    refine Ideal.Quotient.algHom_ext ℚ (SweedlerFour.algHom_ext ?_ ?_)
    · change (Algebra.TensorProduct.map fwd fwd) (Coalgebra.comul (R := ℚ) gQ) =
        Coalgebra.comul (R := ℚ) (fwd gQ)
      rw [Bialgebra.Quotient.comul_mk, SweedlerFour.comul_g, TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul]
      change fwd gQ ⊗ₜ[ℚ] fwd gQ = Coalgebra.comul (R := ℚ) (fwd gQ)
      rw [hfwd_gQ]
      exact ((MonoidAlgebra.isGroupLikeElem_single_one (R := ℚ)
        (Multiplicative.ofAdd (1 : ZMod 2))).comul_eq_tmul_self).symm
    · change (Algebra.TensorProduct.map fwd fwd)
          (Coalgebra.comul (R := ℚ) (Ideal.Quotient.mk J₄ SweedlerFour.x)) =
        Coalgebra.comul (R := ℚ) (eAlg (Ideal.Quotient.mk J₄ SweedlerFour.x))
      rw [hx0, map_zero, map_zero, map_zero, map_zero]
  exact BialgEquiv.ofAlgEquiv eAlg hcounit hcomul

private lemma sweedlerPower_sweedlerFour_nat_coords :
    ∀ m : ℕ, sweedlerPower ℚ (SweedlerFour ℚ) m (1 : SweedlerFour ℚ) = 1 ∧
      sweedlerPower ℚ (SweedlerFour ℚ) m (SweedlerFour.g : SweedlerFour ℚ) = SweedlerFour.g ^ m ∧
      (sweedlerPower ℚ (SweedlerFour ℚ) m (SweedlerFour.x : SweedlerFour ℚ)).cx +
        (sweedlerPower ℚ (SweedlerFour ℚ) m (SweedlerFour.x : SweedlerFour ℚ)).cgx = m ∧
      ((sweedlerPower ℚ (SweedlerFour ℚ) m (SweedlerFour.gx : SweedlerFour ℚ)).cx +
        (sweedlerPower ℚ (SweedlerFour ℚ) m (SweedlerFour.gx : SweedlerFour ℚ)).cgx =
          if Even m then 0 else 1)
  | 0 => by simp
  | m + 1 => by
      obtain ⟨h1, hg, hx, hgx⟩ := sweedlerPower_sweedlerFour_nat_coords m
      let r1 : Coalgebra.Repr ℚ (1 : SweedlerFour ℚ) Unit :=
        ⟨{()}, fun _ ↦ 1, fun _ ↦ 1, by simp [Algebra.TensorProduct.one_def]⟩
      let rg : Coalgebra.Repr ℚ (SweedlerFour.g : SweedlerFour ℚ) Unit :=
        ⟨{()}, fun _ ↦ SweedlerFour.g, fun _ ↦ SweedlerFour.g, by simp⟩
      let rx : Coalgebra.Repr ℚ (SweedlerFour.x : SweedlerFour ℚ) Bool :=
        ⟨Finset.univ, fun b ↦ if b then SweedlerFour.g else SweedlerFour.x,
          fun b ↦ if b then SweedlerFour.x else 1, by simp [Fintype.univ_bool]⟩
      let rgx : Coalgebra.Repr ℚ (SweedlerFour.gx : SweedlerFour ℚ) Bool :=
        ⟨Finset.univ, fun b ↦ if b then 1 else SweedlerFour.gx,
          fun b ↦ if b then SweedlerFour.gx else SweedlerFour.g, by simp [Fintype.univ_bool]⟩
      have h1' : sweedlerPower ℚ (SweedlerFour ℚ) ((m + 1 : ℕ) : ℤ) 1 = 1 := by
        rw [Nat.cast_add, Nat.cast_one, sweedlerPower_add_one_left_sum m r1]
        change ∑ _ ∈ ({()} : Finset Unit),
          (1 : SweedlerFour ℚ) * sweedlerPower ℚ (SweedlerFour ℚ) m 1 = 1
        rw [Finset.sum_singleton, h1, one_mul]
      have hg' : sweedlerPower ℚ (SweedlerFour ℚ) ((m + 1 : ℕ) : ℤ) SweedlerFour.g =
          SweedlerFour.g ^ (m + 1) := by
        rw [Nat.cast_add, Nat.cast_one, sweedlerPower_add_one_left_sum m rg]
        change ∑ _ ∈ ({()} : Finset Unit),
          SweedlerFour.g * sweedlerPower ℚ (SweedlerFour ℚ) m SweedlerFour.g = _
        rw [Finset.sum_singleton, hg, pow_succ']
      have hx_step : sweedlerPower ℚ (SweedlerFour ℚ) ((m + 1 : ℕ) : ℤ) SweedlerFour.x =
          SweedlerFour.g * sweedlerPower ℚ (SweedlerFour ℚ) m SweedlerFour.x + SweedlerFour.x := by
        rw [Nat.cast_add, Nat.cast_one, sweedlerPower_add_one_left_sum m rx]
        simp [rx, Fintype.univ_bool, h1]
      have hgx_step : sweedlerPower ℚ (SweedlerFour ℚ) ((m + 1 : ℕ) : ℤ) SweedlerFour.gx =
          sweedlerPower ℚ (SweedlerFour ℚ) m SweedlerFour.gx +
            SweedlerFour.gx * SweedlerFour.g ^ m := by
        rw [Nat.cast_add, Nat.cast_one, sweedlerPower_add_one_left_sum m rgx]
        simp [rgx, Fintype.univ_bool, hg]
      refine ⟨h1', hg', ?_, ?_⟩
      · rw [hx_step]
        simp only [SweedlerFour.add_cx, SweedlerFour.add_cgx, SweedlerFour.mul_cx,
          SweedlerFour.mul_cgx, SweedlerFour.g_c1, SweedlerFour.g_cg, SweedlerFour.g_cx,
          SweedlerFour.g_cgx, SweedlerFour.x_cx, SweedlerFour.x_cgx, Nat.cast_add, Nat.cast_one]
        linarith
      · rw [hgx_step, SweedlerFour.add_cx, SweedlerFour.add_cgx,
          show ∀ a b c d : ℚ, (a + b) + (c + d) = (a + c) + (b + d) by intros; ring, hgx]
        rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
        · have hgpow : (SweedlerFour.g : SweedlerFour ℚ) ^ (2 * q) = 1 := by
            rw [pow_mul, sq, SweedlerFour.g_mul_g, one_pow]
          simp [hgpow, show Even (2 * q) from ⟨q, by ring⟩,
            show ¬ Even (2 * q + 1) by rintro ⟨r, hr⟩; omega]
        · have hgpow : (SweedlerFour.g : SweedlerFour ℚ) ^ (2 * q + 1) = SweedlerFour.g := by
            rw [pow_add, pow_mul, sq, SweedlerFour.g_mul_g, one_pow, one_mul, pow_one]
          simp [hgpow, show ¬ Even (2 * q + 1) by rintro ⟨r, hr⟩; omega,
            show Even (2 * q + 1 + 1) from ⟨q + 1, by ring⟩]

/-- **Concrete Chevalley & Hopf-order witness on `HopfAlgebra.SweedlerFour ℚ`**:
`SweedlerFour ℚ` is non-semisimple, its Jacobson radical `Ideal.span {SweedlerFour.x}` is a
nilpotent two-sided Hopf ideal whose quotient Hopf algebra is isomorphic to the semisimple group
algebra $\mathbb{Q}[\mathbb{Z}/2\mathbb{Z}]$, Proposition 4.5 applies unconditionally to the
nonzero left integral $\Lambda = (1 + g) x$, and `hopfOrder ℚ (SweedlerFour ℚ) ((1 + g) * x) = ⊤`.
-/
theorem sweedlerFour_chevalley_and_hopfOrder_witness :
    let H₄ := SweedlerFour ℚ
    let Λ₄ : H₄ := (1 + SweedlerFour.g) * SweedlerFour.x
    ¬ IsSemisimpleRing H₄ ∧
      Ring.jacobson H₄ = Ideal.span {SweedlerFour.x} ∧
      IsNilpotent (Ring.jacobson H₄) ∧
      (Ring.jacobson H₄).IsHopfIdeal ℚ ∧
      Nonempty ((H₄ ⧸ Ring.jacobson H₄) ≃ₐc[ℚ] MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ∧
      IsSemisimpleRing (H₄ ⧸ Ring.jacobson H₄) ∧
      Λ₄ ∈ TauCeti.leftIntegral ℚ H₄ ∧ Λ₄ ≠ 0 ∧
      (∀ (V : Bialgebra.FDModCat ℚ H₄) (n : ℤ),
        Bialgebra.FDModCat.character V (sweedlerPower ℚ H₄ n Λ₄) = 0) ∧
      hopfOrder ℚ H₄ Λ₄ = ⊤ := by
  let Λ₄ : SweedlerFour ℚ := (1 + SweedlerFour.g) * SweedlerFour.x
  have hns : ¬ IsSemisimpleRing (SweedlerFour ℚ) :=
    HopfAlgebra.exists_not_isSemisimpleRing_sweedlerFour.2
  let hequiv := sweedlerFourQuotJacobsonBialgEquiv
  have hss_quot : IsSemisimpleRing (SweedlerFour ℚ ⧸ Ring.jacobson (SweedlerFour ℚ)) := by
    obtain ⟨t, ht, ht1⟩ := (HopfAlgebra.isSemisimpleRing_iff_exists_leftIntegral_counit_eq_one ℚ).mp
      HopfAlgebra.exists_isSemisimpleRing_monoidAlgebra.2
    exact (HopfAlgebra.isSemisimpleRing_iff_exists_leftIntegral_counit_eq_one ℚ).mpr
      ⟨hequiv.symm t, hequiv.symm.apply_mem_leftIntegral_iff.mpr ht,
        (CoalgHomClass.counit_comp_apply hequiv.symm t).trans ht1⟩
  have hΛ₄ : Λ₄ ∈ TauCeti.leftIntegral ℚ (SweedlerFour ℚ) :=
    SweedlerFour.one_add_g_mul_x_mem_leftIntegral
  have hΛ₄_eq : Λ₄ = SweedlerFour.x + SweedlerFour.gx := by ext <;> simp [Λ₄]
  have hΛ₄_ne : Λ₄ ≠ 0 := fun h ↦ by
    have hc := congrArg SweedlerFour.cx (hΛ₄_eq.symm.trans h); simp at hc
  have hord : hopfOrder ℚ (SweedlerFour ℚ) Λ₄ = ⊤ := by
    rw [hopfOrder_eq_top_iff]; intro m hm heq
    have h0 : sweedlerPower ℚ (SweedlerFour ℚ) 0 Λ₄ = 0 := by
      rw [sweedlerPower_zero, hΛ₄_eq, map_add, SweedlerFour.counit_x, SweedlerFour.counit_gx,
        add_zero, zero_smul]
    obtain ⟨_, _, hx, hgx⟩ := sweedlerPower_sweedlerFour_nat_coords m
    have hsum : (sweedlerPower ℚ (SweedlerFour ℚ) m Λ₄).cx +
        (sweedlerPower ℚ (SweedlerFour ℚ) m Λ₄).cgx =
        (m : ℚ) + (if Even m then 0 else 1) := by
      rw [hΛ₄_eq, map_add, SweedlerFour.add_cx, SweedlerFour.add_cgx]; linarith
    rw [heq, h0, SweedlerFour.zero_cx, SweedlerFour.zero_cgx, add_zero] at hsum
    have hnn : (0 : ℚ) ≤ if Even m then 0 else 1 := by split_ifs <;> norm_num
    have hm_pos : (1 : ℚ) ≤ m := Nat.one_le_cast.mpr hm
    linarith
  exact ⟨hns, jacobson_sweedlerFour_eq_span_x, isNilpotent_jacobson_sweedlerFour,
    isHopfIdeal_jacobson_sweedlerFour, ⟨hequiv⟩, hss_quot, hΛ₄, hΛ₄_ne,
    character_sweedlerPower_eq_zero_of_chevalley hns hΛ₄, hord⟩

/-- **Concrete gauge-invariance witness on `kleinFourDrinfeldTwist`**: instantiates
`hopfOrder_eq_of_isGaugeEquivalent` (with finite Hopf order `2`),
`nthIndicator_eq_of_isGaugeEquivalent`, and `finrank_killingRadical_eq_of_isGaugeEquivalent` on the
non-trivial Drinfeld twist deformation of $\mathbb{Q}[V_4]$ ($J \neq 1$, $Q_J \neq 1$). -/
theorem kleinFour_gaugeInvariance_witness :
    let V4 := Multiplicative (ZMod 2 × ZMod 2)
    let A := MonoidAlgebra ℚ V4
    let J := HopfAlgebra.kleinFourDrinfeldTwist
    let Λ : A := ∑ g : V4, MonoidAlgebra.single g (1 : ℚ)
    let Λ' : TwistDeform J := TwistDeform.ofHopf J Λ
    HopfAlgebra.IsGaugeEquivalent ℚ A (TwistDeform J) ∧
      J ≠ TwistCocycle.trivial ℚ A ∧ J.qElem ≠ 1 ∧
      hopfOrder ℚ A Λ = 2 ∧ hopfOrder ℚ (TwistDeform J) Λ' = 2 ∧
      (∀ n : ℤ, nthIndicator ℚ A n = nthIndicator ℚ (TwistDeform J) n) ∧
      Module.finrank ℚ (HopfAlgebra.killingRadical ℚ A) =
        Module.finrank ℚ (HopfAlgebra.killingRadical ℚ (TwistDeform J)) := by
  let V4 := Multiplicative (ZMod 2 × ZMod 2)
  let A := MonoidAlgebra ℚ V4
  let J := HopfAlgebra.kleinFourDrinfeldTwist
  let Λ : A := ∑ g : V4, MonoidAlgebra.single g (1 : ℚ)
  let Λ' : TwistDeform J := TwistDeform.ofHopf J Λ
  have _ : Module.Finite ℚ A := Module.Finite.of_basis (MonoidAlgebra.basis V4 ℚ)
  obtain ⟨hge, hJ_ne, hQ_ne⟩ := HopfAlgebra.kleinFour_isGaugeEquivalent_twistDeform
  have hΛ : Λ ∈ TauCeti.leftIntegral ℚ A := TauCeti.mem_leftIntegral_iff.mpr <| fun x ↦ by
    have hlin : LinearMap.mulRight ℚ Λ =
        LinearMap.smulRight (Coalgebra.counit (R := ℚ)) Λ :=
      (MonoidAlgebra.basis V4 ℚ).ext fun h ↦ by
        rw [MonoidAlgebra.basis_apply, LinearMap.mulRight_apply, LinearMap.smulRight_apply,
          (MonoidAlgebra.isGroupLikeElem_single_one (R := ℚ) h).counit_eq_one, one_smul]
        dsimp only [Λ]; rw [Finset.mul_sum]; simp_rw [MonoidAlgebra.single_mul_single, one_mul]
        exact Equiv.sum_comp (Equiv.mulLeft h) (fun g ↦ MonoidAlgebra.single g (1 : ℚ))
    exact LinearMap.congr_fun hlin x
  have hcoord (g h : V4) : (MonoidAlgebra.basis V4 ℚ).coord g (MonoidAlgebra.single h 1) =
      if h = g then 1 else 0 := by
    rw [← MonoidAlgebra.basis_apply ℚ h, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
  have hΛ0 : Λ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg ((MonoidAlgebra.basis V4 ℚ).coord 1) h0; simp [Λ, map_sum, hcoord] at h1
  have hΛ' : Λ' ∈ TauCeti.leftIntegral ℚ (TwistDeform J) :=
    (TwistDeform.ofHopf_mem_leftIntegral_iff J Λ).mpr hΛ
  have hΛ'0 : Λ' ≠ 0 := fun h0 ↦ hΛ0 (congrArg TwistDeform.toHopf h0)
  have hcard : Fintype.card V4 = 4 := by
    rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_prod]; decide
  have hP0 : sweedlerPower ℚ A 0 Λ = (4 : ℚ) • (1 : A) := by
    have hcounit : Coalgebra.counit (R := ℚ) Λ = 4 := by
      dsimp only [Λ]; rw [map_sum]
      simp_rw [(MonoidAlgebra.isGroupLikeElem_single_one (R := ℚ) _).counit_eq_one]
      rw [Finset.sum_const, Finset.card_univ, hcard]; norm_num
    rw [sweedlerPower_zero, hcounit]
  have hP2 : sweedlerPower ℚ A ((2 : ℕ) : ℤ) Λ = sweedlerPower ℚ A 0 Λ := by
    have hsq (g : V4) : g ^ ((2 : ℕ) : ℤ) = 1 := Multiplicative.toAdd.injective <| by
      rw [zpow_natCast, sq, toAdd_mul, toAdd_one]
      generalize Multiplicative.toAdd g = p; revert p; decide
    rw [hP0]
    change sweedlerPower ℚ (MonoidAlgebra ℚ V4) ((2 : ℕ) : ℤ)
      (∑ g : V4, MonoidAlgebra.single g (1 : ℚ)) = (4 : ℚ) • (1 : MonoidAlgebra ℚ V4)
    rw [map_sum]; simp_rw [sweedlerPower_monoidAlgebra_single, hsq, ← MonoidAlgebra.one_def]
    rw [Finset.sum_const, Finset.card_univ, hcard, ← Nat.cast_smul_eq_nsmul ℚ 4]; push_cast; rfl
  have hP1 : sweedlerPower ℚ A ((1 : ℕ) : ℤ) Λ ≠ sweedlerPower ℚ A 0 Λ := by
    rw [Nat.cast_one, sweedlerPower_one, hP0]; intro heq
    let g₁ : V4 := Multiplicative.ofAdd (1, 0)
    have hg₁ : (1 : V4) ≠ g₁ := fun h ↦ by
      have := congrArg Multiplicative.toAdd h; revert this; decide
    have heval := congrArg ((MonoidAlgebra.basis V4 ℚ).coord g₁) heq
    rw [show (1 : A) = MonoidAlgebra.single 1 1 from MonoidAlgebra.one_def, map_smul,
      hcoord g₁ 1] at heval
    simp [Λ, map_sum, hcoord, hg₁] at heval
  have hordA : hopfOrder ℚ A Λ = (2 : ℕ) :=
    (hopfOrder_eq_natCast_iff (m := 2)).mpr ⟨by omega, hP2, fun d hd1 hd2 ↦ by
      have hd : d = 1 := by omega
      subst hd; exact hP1⟩
  have hordJ : hopfOrder ℚ (TwistDeform J) Λ' = 2 :=
    (hopfOrder_eq_of_isGaugeEquivalent hge hΛ hΛ0 hΛ' hΛ'0).symm.trans hordA
  exact ⟨hge, hJ_ne, hQ_ne, hordA, hordJ, nthIndicator_eq_of_isGaugeEquivalent hge,
    finrank_killingRadical_eq_of_isGaugeEquivalent hge⟩

end ConcreteWitnesses

end Papers.arxiv_2201_10710
