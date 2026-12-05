module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makiko Sasada, Ryosuke Uozumi, "Yang-Baxter
   maps and independence preserving property", arXiv:2212.00963,
   https://arxiv.org/abs/2212.00963, DOI: https://doi.org/10.1214/24-ejp1107. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00963.Maps
public import PaperLib.Analysis.Real.OpenInterval
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.FiniteMeasure.WithDensity
import TauCeti.Probability.Density

/-!
# Independence Preserving Property, IP-Equivalence, and Transfer Engines

Open-interval measurable bijections (`\mathfrak{F}`), non-Dirac detailed balance, the IP property,
IP-equivalence (`df:IPeq`), the 2D Jacobian criterion (`sec:proof`), and weak-limit IP transfer,
under standard Lean axioms. Source: Sasada & Uozumi (`arXiv:2212.00963`).
-/

public section

namespace Papers.arxiv_2212_00963
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

/-! ### Open intervals and measurable bijections `𝔉` -/

/-- A nonempty open interval in `ℝ`. -/
@[ext] structure OpenInterval where
  /-- The underlying subset of `ℝ`. -/
  carrier : Set ℝ
  /-- Witness that `carrier` is a nonempty open interval (`Real.IsOpenInterval`). -/
  isOpenInterval' : Real.IsOpenInterval carrier

instance : SetLike OpenInterval ℝ where
  coe := OpenInterval.carrier; coe_injective p q h := by cases p; cases q; congr

namespace OpenInterval
theorem isOpenInterval (I : OpenInterval) : Real.IsOpenInterval I.carrier := I.isOpenInterval'
theorem isOpen (I : OpenInterval) : IsOpen I.carrier := I.isOpenInterval'.isOpen
theorem ordConnected (I : OpenInterval) : OrdConnected I.carrier := I.isOpenInterval'.ordConnected
theorem nonempty (I : OpenInterval) : I.carrier.Nonempty := I.isOpenInterval'.nonempty
theorem measurableSet (I : OpenInterval) : MeasurableSet I.carrier := I.isOpen.measurableSet
end OpenInterval

/-- The open ray `(a, ∞)` as an `OpenInterval`. -/
def openIntervalIoi (a : ℝ) : OpenInterval := ⟨Ioi a, Real.isOpenInterval_Ioi a⟩
/-- The open ray `(-∞, b)` as an `OpenInterval`. -/
def openIntervalIio (b : ℝ) : OpenInterval := ⟨Iio b, Real.isOpenInterval_Iio b⟩
/-- The bounded open interval `(a, b)` for `a < b` as an `OpenInterval`. -/
def openIntervalIoo {a b : ℝ} (hab : a < b) : OpenInterval :=
  ⟨Ioo a b, Real.isOpenInterval_Ioo hab⟩
/-- The whole real line `ℝ` as an `OpenInterval`. -/
def openIntervalUniv : OpenInterval := ⟨univ, Real.isOpenInterval_univ⟩
/-- The positive half-line `ℝ₊ = (0, ∞)` as an `OpenInterval`. -/
def openIntervalPos : OpenInterval := openIntervalIoi 0
@[simp] theorem openIntervalIoi_carrier (a : ℝ) : (openIntervalIoi a).carrier = Ioi a := by rfl
@[simp] theorem openIntervalIio_carrier (b : ℝ) : (openIntervalIio b).carrier = Iio b := by rfl
@[simp] theorem openIntervalIoo_carrier {a b : ℝ} (hab : a < b) :
    (openIntervalIoo hab).carrier = Ioo a b := by rfl
@[simp] theorem openIntervalUniv_carrier : openIntervalUniv.carrier = univ := by rfl
@[simp] theorem openIntervalPos_carrier : openIntervalPos.carrier = Ioi 0 := by rfl

/-- An element of `𝔉`: a measurable bijection `I₁ × I₂ ≃ᵐ J₁ × J₂` between products of open
intervals of `ℝ`. -/
structure IntervalBijection where
  /-- First domain open interval. -/
  I₁ : OpenInterval
  /-- Second domain open interval. -/
  I₂ : OpenInterval
  /-- First codomain open interval. -/
  J₁ : OpenInterval
  /-- Second codomain open interval. -/
  J₂ : OpenInterval
  /-- The underlying measurable bijection between domain and codomain products. -/
  toEquiv : ↥(I₁.carrier ×ˢ I₂.carrier) ≃ᵐ ↥(J₁.carrier ×ˢ J₂.carrier)

private lemma ae_prod_mem_prod {μ ν : Measure ℝ} {A B : Set ℝ} (hA : μ Aᶜ = 0)
    (hB : ν Bᶜ = 0) : ∀ᵐ z ∂(μ.prod ν), z ∈ A ×ˢ B :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_iff.mpr hA)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_iff.mpr hB))

private def swapDomainEquiv (I₁ I₂ : OpenInterval) :
    ↥(I₂.carrier ×ˢ I₁.carrier) ≃ᵐ ↥(I₁.carrier ×ˢ I₂.carrier) :=
  (MeasurableEquiv.Set.prod _ _).trans
    (MeasurableEquiv.prodComm.trans (MeasurableEquiv.Set.prod _ _).symm)

private def prodIntervalEquiv {A₁ A₂ B₁ B₂ : OpenInterval}
    (e₁ : ↥A₁.carrier ≃ᵐ ↥B₁.carrier) (e₂ : ↥A₂.carrier ≃ᵐ ↥B₂.carrier) :
    ↥(A₁.carrier ×ˢ A₂.carrier) ≃ᵐ ↥(B₁.carrier ×ˢ B₂.carrier) :=
  (MeasurableEquiv.Set.prod _ _).trans
    ((e₁.prodCongr e₂).trans (MeasurableEquiv.Set.prod _ _).symm)

/-- Ambient measurable extension of a 1D interval measurable equivalence `I ≃ᵐ J`. -/
def extendIntervalMap {I J : OpenInterval} (e : ↥I.carrier ≃ᵐ ↥J.carrier) : ℝ → ℝ :=
  Function.extend Subtype.val (fun x ↦ (e x).1) (fun _ ↦ 0)
@[fun_prop] theorem measurable_extendIntervalMap {I J : OpenInterval}
    (e : ↥I.carrier ≃ᵐ ↥J.carrier) : Measurable (extendIntervalMap e) :=
  (MeasurableEmbedding.subtype_coe I.measurableSet).measurable_extend
    (measurable_subtype_coe.comp e.measurable) measurable_const
theorem extendIntervalMap_eq {I J : OpenInterval} (e : ↥I.carrier ≃ᵐ ↥J.carrier) {x : ℝ}
    (hx : x ∈ I.carrier) : extendIntervalMap e x = (e ⟨x, hx⟩).1 :=
  Subtype.val_injective.extend_apply (fun w ↦ (e w).1) (fun _ ↦ 0) ⟨x, hx⟩
theorem extendIntervalMap_mem {I J : OpenInterval} (e : ↥I.carrier ≃ᵐ ↥J.carrier) {x : ℝ}
    (hx : x ∈ I.carrier) : extendIntervalMap e x ∈ J.carrier := by
  rw [extendIntervalMap_eq e hx]; exact (e ⟨x, hx⟩).2
@[simp] theorem extendIntervalMap_symm_apply {I J : OpenInterval} (e : ↥I.carrier ≃ᵐ ↥J.carrier)
    {x : ℝ} (hx : x ∈ I.carrier) : extendIntervalMap e.symm (extendIntervalMap e x) = x := by
  rw [extendIntervalMap_eq e hx, extendIntervalMap_eq e.symm (e ⟨x, hx⟩).2]; simp
@[simp] theorem extendIntervalMap_apply_symm {I J : OpenInterval} (e : ↥I.carrier ≃ᵐ ↥J.carrier)
    {y : ℝ} (hy : y ∈ J.carrier) : extendIntervalMap e (extendIntervalMap e.symm y) = y :=
  extendIntervalMap_symm_apply e.symm hy

namespace IntervalBijection

/-- Extension of an `IntervalBijection` to a measurable map `ℝ × ℝ → ℝ × ℝ`. -/
def toFun (F : IntervalBijection) : ℝ × ℝ → ℝ × ℝ :=
  Function.extend Subtype.val (fun z ↦ (F.toEquiv z).1) (fun _ ↦ (0, 0))
theorem toFun_def (F : IntervalBijection) :
    F.toFun = Function.extend Subtype.val (fun z ↦ (F.toEquiv z).1) (fun _ ↦ (0, 0)) := by rfl
theorem toFun_eq (F : IntervalBijection) {z : ℝ × ℝ} (hz : z ∈ F.I₁.carrier ×ˢ F.I₂.carrier) :
    F.toFun z = (F.toEquiv ⟨z, hz⟩).1 :=
  Subtype.val_injective.extend_apply (fun w ↦ (F.toEquiv w).1) (fun _ ↦ (0, 0)) ⟨z, hz⟩
theorem toFun_mem (F : IntervalBijection) {z : ℝ × ℝ} (hz : z ∈ F.I₁.carrier ×ˢ F.I₂.carrier) :
    F.toFun z ∈ F.J₁.carrier ×ˢ F.J₂.carrier := by rw [F.toFun_eq hz]; exact (F.toEquiv ⟨z, hz⟩).2
@[fun_prop] theorem measurable_toFun (F : IntervalBijection) : Measurable F.toFun :=
  (MeasurableEmbedding.subtype_coe (F.I₁.measurableSet.prod F.I₂.measurableSet)).measurable_extend
    (measurable_subtype_coe.comp F.toEquiv.measurable) measurable_const
theorem ext {F G : IntervalBijection} (hI₁ : F.I₁ = G.I₁) (hI₂ : F.I₂ = G.I₂)
    (hJ₁ : F.J₁ = G.J₁) (hJ₂ : F.J₂ = G.J₂)
    (hfun : ∀ z ∈ F.I₁.carrier ×ˢ F.I₂.carrier, F.toFun z = G.toFun z) : F = G := by
  rcases F with ⟨I₁, I₂, J₁, J₂, eF⟩; rcases G with ⟨I₁', I₂', J₁', J₂', eG⟩
  subst hI₁ hI₂ hJ₁ hJ₂; congr 1
  exact MeasurableEquiv.ext (funext fun z ↦ Subtype.ext (by simpa [toFun_eq] using hfun z.1 z.2))

/-- Construct an `IntervalBijection` from mutually inverse measurable ambient maps
`F, Finv : ℝ × ℝ → ℝ × ℝ` between `I₁ ×ˢ I₂` and `J₁ ×ˢ J₂`. -/
def ofMapsTo {I₁ I₂ J₁ J₂ : OpenInterval} (F Finv : ℝ × ℝ → ℝ × ℝ) (hFm : Measurable F)
    (hFinvm : Measurable Finv)
    (hmap : MapsTo F (I₁.carrier ×ˢ I₂.carrier) (J₁.carrier ×ˢ J₂.carrier))
    (hmap_inv : MapsTo Finv (J₁.carrier ×ˢ J₂.carrier) (I₁.carrier ×ˢ I₂.carrier))
    (hleft : LeftInvOn Finv F (I₁.carrier ×ˢ I₂.carrier))
    (hright : RightInvOn Finv F (J₁.carrier ×ˢ J₂.carrier)) : IntervalBijection :=
  ⟨I₁, I₂, J₁, J₂, {
    toFun := fun z ↦ ⟨F z.1, hmap z.2⟩, invFun := fun w ↦ ⟨Finv w.1, hmap_inv w.2⟩,
    left_inv := fun z ↦ Subtype.ext (hleft z.2), right_inv := fun w ↦ Subtype.ext (hright w.2),
    measurable_toFun := (hFm.comp measurable_subtype_coe).subtype_mk,
    measurable_invFun := (hFinvm.comp measurable_subtype_coe).subtype_mk }⟩
@[simp] theorem toFun_ofMapsTo {I₁ I₂ J₁ J₂ : OpenInterval} (F Finv : ℝ × ℝ → ℝ × ℝ)
    (hFm : Measurable F) (hFinvm : Measurable Finv)
    (hmap : MapsTo F (I₁.carrier ×ˢ I₂.carrier) (J₁.carrier ×ˢ J₂.carrier))
    (hmap_inv : MapsTo Finv (J₁.carrier ×ˢ J₂.carrier) (I₁.carrier ×ˢ I₂.carrier))
    (hleft : LeftInvOn Finv F (I₁.carrier ×ˢ I₂.carrier))
    (hright : RightInvOn Finv F (J₁.carrier ×ˢ J₂.carrier)) {z : ℝ × ℝ}
    (hz : z ∈ I₁.carrier ×ˢ I₂.carrier) :
    (ofMapsTo F Finv hFm hFinvm hmap hmap_inv hleft hright).toFun z = F z := toFun_eq _ hz

theorem map_eq_subtype_map (F : IntervalBijection) {μ ν : Measure ℝ} (hμ : μ F.I₁.carrierᶜ = 0)
    (hν : ν F.I₂.carrierᶜ = 0) : (μ.prod ν).map F.toFun = (((μ.prod ν).comap
      (Subtype.val : ↥(F.I₁.carrier ×ˢ F.I₂.carrier) → ℝ × ℝ)).map F.toEquiv).map
      Subtype.val := by
  have hSub := (map_comap_subtype_coe (F.I₁.measurableSet.prod F.I₂.measurableSet)
    (μ.prod ν)).trans (Measure.restrict_eq_self_of_ae_mem (ae_prod_mem_prod hμ hν))
  rw [Measure.map_map measurable_subtype_coe F.toEquiv.measurable,
    show (Subtype.val ∘ F.toEquiv) = F.toFun ∘ Subtype.val from
      funext fun z ↦ (F.toFun_eq z.2).symm,
    ← Measure.map_map F.measurable_toFun measurable_subtype_coe, hSub]

/-- The inverse interval bijection `F⁻¹ : J₁ × J₂ ≃ᵐ I₁ × I₂`. -/
def symm (F : IntervalBijection) : IntervalBijection := ⟨F.J₁, F.J₂, F.I₁, F.I₂, F.toEquiv.symm⟩
@[simp] theorem symm_I₁ (F : IntervalBijection) : F.symm.I₁ = F.J₁ := by rfl
@[simp] theorem symm_I₂ (F : IntervalBijection) : F.symm.I₂ = F.J₂ := by rfl
@[simp] theorem symm_J₁ (F : IntervalBijection) : F.symm.J₁ = F.I₁ := by rfl
@[simp] theorem symm_J₂ (F : IntervalBijection) : F.symm.J₂ = F.I₂ := by rfl
@[simp] theorem symm_symm (F : IntervalBijection) : F.symm.symm = F := by cases F; rfl
@[simp] theorem symm_toFun_toFun (F : IntervalBijection) {z : ℝ × ℝ}
    (hz : z ∈ F.I₁.carrier ×ˢ F.I₂.carrier) : F.symm.toFun (F.toFun z) = z := by
  rw [F.symm.toFun_eq (F.toFun_mem hz)]
  exact congrArg Subtype.val <| (congrArg F.toEquiv.symm (Subtype.ext (F.toFun_eq hz))).trans
    (F.toEquiv.symm_apply_apply ⟨z, hz⟩)
@[simp] theorem toFun_symm_toFun (F : IntervalBijection) {w : ℝ × ℝ}
    (hw : w ∈ F.J₁.carrier ×ˢ F.J₂.carrier) : F.toFun (F.symm.toFun w) = w :=
  F.symm.symm_toFun_toFun hw

/-- The domain-transposed interval bijection `F ∘ π : I₂ × I₁ ≃ᵐ J₁ × J₂`. -/
def swapDomain (F : IntervalBijection) : IntervalBijection :=
  ⟨F.I₂, F.I₁, F.J₁, F.J₂, (swapDomainEquiv F.I₁ F.I₂).trans F.toEquiv⟩
@[simp] theorem swapDomain_I₁ (F : IntervalBijection) : F.swapDomain.I₁ = F.I₂ := by rfl
@[simp] theorem swapDomain_I₂ (F : IntervalBijection) : F.swapDomain.I₂ = F.I₁ := by rfl
@[simp] theorem swapDomain_J₁ (F : IntervalBijection) : F.swapDomain.J₁ = F.J₁ := by rfl
@[simp] theorem swapDomain_J₂ (F : IntervalBijection) : F.swapDomain.J₂ = F.J₂ := by rfl
@[simp] theorem swapDomain_toFun (F : IntervalBijection) {z : ℝ × ℝ}
    (hz : z ∈ F.I₂.carrier ×ˢ F.I₁.carrier) : F.swapDomain.toFun z = F.toFun (swapMap z) := by
  have hz_sw : swapMap z ∈ F.I₁.carrier ×ˢ F.I₂.carrier := by rw [swapMap_def]; exact ⟨hz.2, hz.1⟩
  rw [F.swapDomain.toFun_eq hz, F.toFun_eq hz_sw, (Subtype.ext (by
    dsimp only; rw [swapMap_def]; rfl) : ⟨swapMap z, hz_sw⟩ = swapDomainEquiv F.I₁ F.I₂ ⟨z, hz⟩)]
  rfl
@[simp] theorem swapDomain_swapDomain (F : IntervalBijection) : F.swapDomain.swapDomain = F :=
  IntervalBijection.ext rfl rfl rfl rfl fun z hz ↦ by
    rw [F.swapDomain.swapDomain_toFun hz,
      F.swapDomain_toFun (by rw [swapMap_def]; exact ⟨hz.2, hz.1⟩), swapMap_swapMap]

/-- Coordinate-wise conjugation `(h₁ × h₂) ∘ F ∘ (g₁ × g₂)` of an `IntervalBijection`. -/
def conj (F : IntervalBijection) {A₁ A₂ B₁ B₂ : OpenInterval}
    (g₁ : ↥A₁.carrier ≃ᵐ ↥F.I₁.carrier) (g₂ : ↥A₂.carrier ≃ᵐ ↥F.I₂.carrier)
    (h₁ : ↥F.J₁.carrier ≃ᵐ ↥B₁.carrier) (h₂ : ↥F.J₂.carrier ≃ᵐ ↥B₂.carrier) : IntervalBijection :=
  ⟨A₁, A₂, B₁, B₂, (prodIntervalEquiv g₁ g₂).trans (F.toEquiv.trans (prodIntervalEquiv h₁ h₂))⟩

theorem conj_toFun (F : IntervalBijection) {A₁ A₂ B₁ B₂ : OpenInterval}
    (g₁ : ↥A₁.carrier ≃ᵐ ↥F.I₁.carrier) (g₂ : ↥A₂.carrier ≃ᵐ ↥F.I₂.carrier)
    (h₁ : ↥F.J₁.carrier ≃ᵐ ↥B₁.carrier) (h₂ : ↥F.J₂.carrier ≃ᵐ ↥B₂.carrier) {z : ℝ × ℝ}
    (hz : z ∈ A₁.carrier ×ˢ A₂.carrier) : (F.conj g₁ g₂ h₁ h₂).toFun z =
      Prod.map (extendIntervalMap h₁) (extendIntervalMap h₂)
        (F.toFun (Prod.map (extendIntervalMap g₁) (extendIntervalMap g₂) z)) := by
  have hgz : Prod.map (extendIntervalMap g₁) (extendIntervalMap g₂) z ∈
      F.I₁.carrier ×ˢ F.I₂.carrier :=
    ⟨extendIntervalMap_mem g₁ hz.1, extendIntervalMap_mem g₂ hz.2⟩
  rw [(F.conj g₁ g₂ h₁ h₂).toFun_eq hz, Prod.map_apply', extendIntervalMap_eq h₁
    (F.toFun_mem hgz).1, extendIntervalMap_eq h₂ (F.toFun_mem hgz).2]
  change ((prodIntervalEquiv h₁ h₂) (F.toEquiv ((prodIntervalEquiv g₁ g₂) ⟨z, hz⟩))).1 = _
  rw [(Subtype.ext (Prod.ext (extendIntervalMap_eq g₁ hz.1).symm
      (extendIntervalMap_eq g₂ hz.2).symm) : prodIntervalEquiv g₁ g₂ ⟨z, hz⟩ = ⟨_, hgz⟩),
    (Subtype.ext (F.toFun_eq hgz).symm : F.toEquiv ⟨_, hgz⟩ = ⟨_, F.toFun_mem hgz⟩)]; rfl

end IntervalBijection

/-! ### Non-Dirac measures, detailed balance, and the IP property -/

/-- A measure on `ℝ` is non-Dirac if it is not equal to any point mass `δ_a`. -/
def IsNonDirac (μ : Measure ℝ) : Prop := ∀ a : ℝ, μ ≠ Measure.dirac a
theorem isNonDirac_def : IsNonDirac = fun μ : Measure ℝ ↦ ∀ a : ℝ, μ ≠ Measure.dirac a := by rfl
theorem isNonDirac_iff (μ : Measure ℝ) : IsNonDirac μ ↔ ∀ a : ℝ, μ ≠ Measure.dirac a := by rfl
theorem isNonDirac_of_nullSingletonClass (μ : Measure ℝ) [NullSingletonClass μ] :
    IsNonDirac μ := fun a h ↦ by
  have h1 : μ {a} = 0 := NullSingletonClass.measure_singleton a
  rw [h, Measure.dirac_apply' a (measurableSet_singleton a)] at h1; simp at h1
theorem isNonDirac_of_eq_withDensity_volume {μ : Measure ℝ} {S : Set ℝ} {f : ℝ → ℝ≥0∞}
    (hμ : μ = (volume.restrict S).withDensity f) : IsNonDirac μ :=
  have : NullSingletonClass μ := by rw [hμ]; infer_instance
  isNonDirac_of_nullSingletonClass μ

private lemma map_map_eq_self {μ : Measure ℝ} {a b : ℝ → ℝ} (ha : Measurable a)
    (hb : Measurable b) (hinv : ∀ᵐ x ∂μ, a (b x) = x) : (μ.map b).map a = μ :=
  (Measure.map_map ha hb).trans ((Measure.map_congr hinv).trans Measure.map_id)

theorem isNonDirac_map_of_ae_leftInv {μ : Measure ℝ} (hμ : IsNonDirac μ) {g gInv : ℝ → ℝ}
    (hg : Measurable g) (hgInv : Measurable gInv) (hinv : ∀ᵐ x ∂μ, g (gInv x) = x) :
    IsNonDirac (μ.map gInv) := fun a ha ↦ hμ (g a) (by
  have hm := map_map_eq_self hg hgInv hinv; rw [ha, Measure.map_dirac' hg a] at hm; exact hm.symm)

theorem isNonDirac_map_iff_not_ae_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) :
    IsNonDirac (P.map X) ↔ ∀ a : ℝ, ¬ (X =ᵐ[P] fun _ ↦ a) := by
  refine ⟨fun h a ha ↦ h a (by rw [Measure.map_congr ha, Measure.map_const, measure_univ,
    one_smul]), fun h a ha ↦ h a ?_⟩
  rw [EventuallyEq, ae_iff]; have hm := (measurableSet_singleton a).compl
  exact le_antisymm ((le_of_eq (Measure.map_apply_of_aemeasurable hX hm).symm).trans_eq
    (by rw [ha, Measure.dirac_apply' a hm]; simp)) bot_le

/-- The detailed balance equation `(μ × ν) ∘ F⁻¹ = μ' × ν'` for non-Dirac probability measures
`μ, ν, μ', ν'` on `ℝ`. -/
def IsDetailedBalanceSolution (F : ℝ × ℝ → ℝ × ℝ) (μ ν μ' ν' : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ IsProbabilityMeasure μ' ∧
  IsProbabilityMeasure ν' ∧ IsNonDirac μ ∧ IsNonDirac ν ∧ IsNonDirac μ' ∧ IsNonDirac ν' ∧
  (μ.prod ν).map F = μ'.prod ν'
theorem isDetailedBalanceSolution_def : IsDetailedBalanceSolution = fun F μ ν μ' ν' ↦
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ IsProbabilityMeasure μ' ∧
    IsProbabilityMeasure ν' ∧ IsNonDirac μ ∧ IsNonDirac ν ∧ IsNonDirac μ' ∧ IsNonDirac ν' ∧
    (μ.prod ν).map F = μ'.prod ν' := by rfl

/-- Detailed balance solution supported on the domain and codomain intervals of an
`IntervalBijection`. -/
def IsDetailedBalanceIntervalSolution (F : IntervalBijection) (μ ν μ' ν' : Measure ℝ) : Prop :=
  IsDetailedBalanceSolution F.toFun μ ν μ' ν' ∧
  μ F.I₁.carrierᶜ = 0 ∧ ν F.I₂.carrierᶜ = 0 ∧ μ' F.J₁.carrierᶜ = 0 ∧ ν' F.J₂.carrierᶜ = 0
theorem isDetailedBalanceIntervalSolution_def :
    IsDetailedBalanceIntervalSolution = fun F μ ν μ' ν' ↦
      IsDetailedBalanceSolution F.toFun μ ν μ' ν' ∧ μ F.I₁.carrierᶜ = 0 ∧
      ν F.I₂.carrierᶜ = 0 ∧ μ' F.J₁.carrierᶜ = 0 ∧ ν' F.J₂.carrierᶜ = 0 := by rfl

theorem isDetailedBalanceIntervalSolution_of_domain_support (F : IntervalBijection)
    {μ ν μ' ν' : Measure ℝ} (hDB : IsDetailedBalanceSolution F.toFun μ ν μ' ν')
    (hμ : μ F.I₁.carrierᶜ = 0) (hν : ν F.I₂.carrierᶜ = 0) :
    IsDetailedBalanceIntervalSolution F μ ν μ' ν' := by
  have ⟨_, _, hμ'p, hν'p, _, _, _, _, hmap⟩ := hDB
  have hT : (μ'.prod ν') (F.J₁.carrier ×ˢ F.J₂.carrier)ᶜ = 0 := by
    rw [← hmap, Measure.map_apply F.measurable_toFun
      (F.J₁.measurableSet.prod F.J₂.measurableSet).compl]
    exact ae_iff.mp ((ae_prod_mem_prod hμ hν).mono fun _ hz ↦ by simpa using F.toFun_mem hz)
  refine ⟨hDB, hμ, hν, le_antisymm ?_ bot_le, le_antisymm ?_ bot_le⟩
  · simpa [Measure.prod_prod] using (measure_mono (μ := μ'.prod ν')
      (s := F.J₁.carrierᶜ ×ˢ univ) (t := (F.J₁.carrier ×ˢ F.J₂.carrier)ᶜ)
      fun _ hw ⟨h, _⟩ ↦ hw.1 h).trans_eq hT
  · simpa [Measure.prod_prod] using (measure_mono (μ := μ'.prod ν')
      (s := univ ×ˢ F.J₂.carrierᶜ) (t := (F.J₁.carrier ×ˢ F.J₂.carrier)ᶜ)
      fun _ hw ⟨_, h⟩ ↦ hw.2 h).trans_eq hT

/-- A map `F : ℝ × ℝ → ℝ × ℝ` has the independence preserving (IP) property on
`I₁ × I₂ → J₁ × J₂`. -/
def HasIPPropertyOn (F : ℝ × ℝ → ℝ × ℝ) (I₁ I₂ J₁ J₂ : Set ℝ) : Prop :=
  ∃ μ ν μ' ν' : Measure ℝ, IsDetailedBalanceSolution F μ ν μ' ν' ∧
    μ I₁ᶜ = 0 ∧ ν I₂ᶜ = 0 ∧ μ' J₁ᶜ = 0 ∧ ν' J₂ᶜ = 0
theorem hasIPPropertyOn_def : HasIPPropertyOn = fun F I₁ I₂ J₁ J₂ ↦ ∃ μ ν μ' ν' : Measure ℝ,
    IsDetailedBalanceSolution F μ ν μ' ν' ∧ μ I₁ᶜ = 0 ∧ ν I₂ᶜ = 0 ∧
    μ' J₁ᶜ = 0 ∧ ν' J₂ᶜ = 0 := by rfl

/-- An interval bijection `F ∈ 𝔉` has the independence preserving (IP) property if there exists
a non-Dirac detailed balance solution supported on its domain and codomain intervals. -/
def HasIPProperty (F : IntervalBijection) : Prop :=
  ∃ μ ν μ' ν' : Measure ℝ, IsDetailedBalanceIntervalSolution F μ ν μ' ν'
theorem hasIPProperty_def : HasIPProperty = fun F ↦
    ∃ μ ν μ' ν' : Measure ℝ, IsDetailedBalanceIntervalSolution F μ ν μ' ν' := by rfl
theorem hasIPProperty_iff_hasIPPropertyOn (F : IntervalBijection) : HasIPProperty F ↔
    HasIPPropertyOn F.toFun F.I₁.carrier F.I₂.carrier F.J₁.carrier F.J₂.carrier := by rfl

private lemma hasLaw_coord_of_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ × ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hZ : AEMeasurable Z P) (hmap : P.map Z = μ.prod ν) :
    HasLaw (fun ω ↦ (Z ω).1) μ P ∧ HasLaw (fun ω ↦ (Z ω).2) ν P := by
  have hl {π : ℝ × ℝ → ℝ} {ρ : Measure ℝ} (hm : Measurable π) (hp : (μ.prod ν).map π = ρ) :
      HasLaw (fun ω ↦ π (Z ω)) ρ P := ⟨hm.aemeasurable.comp_aemeasurable hZ, by
    change P.map (π ∘ Z) = ρ
    rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hZ, hmap, hp]⟩
  exact ⟨hl measurable_fst (by rw [Measure.map_fst_prod, measure_univ, one_smul]),
    hl measurable_snd (by rw [Measure.map_snd_prod, measure_univ, one_smul])⟩

/-- Direct equivalence between `(μ × ν) ∘ F⁻¹ = μ' × ν'` and independence + law preservation
for any independent random variables `(X, Y)` with laws `(μ, ν)`. -/
theorem detailedBalance_iff_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℝ × ℝ → ℝ × ℝ} (hFm : Measurable F) {μ ν μ' ν' : Measure ℝ}
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] {X Y : Ω → ℝ} (hX : HasLaw X μ P)
    (hY : HasLaw Y ν P) (hXY : IndepFun X Y P) : (μ.prod ν).map F = μ'.prod ν' ↔
      HasLaw (fun ω ↦ (F (X ω, Y ω)).1) μ' P ∧ HasLaw (fun ω ↦ (F (X ω, Y ω)).2) ν' P ∧
      IndepFun (fun ω ↦ (F (X ω, Y ω)).1) (fun ω ↦ (F (X ω, Y ω)).2) P := by
  have hF_ae := hFm.aemeasurable.comp_aemeasurable (hX.aemeasurable.prodMk hY.aemeasurable)
  have hF_law : P.map (fun ω ↦ F (X ω, Y ω)) = (μ.prod ν).map F := by
    change P.map (F ∘ fun ω ↦ (X ω, Y ω)) = (μ.prod ν).map F
    rw [← AEMeasurable.map_map_of_aemeasurable hFm.aemeasurable
        (hX.aemeasurable.prodMk hY.aemeasurable),
      hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hX.map_eq, hY.map_eq]
  refine ⟨fun hDB ↦ ?_, fun ⟨hU, hV, hUV⟩ ↦ ?_⟩
  · obtain ⟨hU, hV⟩ := hasLaw_coord_of_prod hF_ae (hF_law.trans hDB)
    exact ⟨hU, hV, (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).mpr
      (by rw [hU.map_eq, hV.map_eq, ← hDB]; exact hF_law)⟩
  · exact hF_law.symm.trans (by
      simpa [hU.map_eq, hV.map_eq] using
        hUV.map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable)

/-- Equivalence between `HasIPProperty F` and the existence of a probability space with
independent a.e.-non-constant random variables `(X, Y)` in `I₁ × I₂` whose image
`(U, V) = F(X, Y)` has independent a.e.-non-constant coordinates in `J₁ × J₂`. -/
theorem hasIPProperty_iff_exists_indepFun (F : IntervalBijection) : HasIPProperty F ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X Y : Ω → ℝ), Measurable X ∧ Measurable Y ∧ (∀ ω, X ω ∈ F.I₁.carrier) ∧
        (∀ ω, Y ω ∈ F.I₂.carrier) ∧ IndepFun X Y P ∧ (∀ a : ℝ, ¬ X =ᵐ[P] fun _ ↦ a) ∧
        (∀ a : ℝ, ¬ Y =ᵐ[P] fun _ ↦ a) ∧
        IndepFun (fun ω ↦ (F.toFun (X ω, Y ω)).1) (fun ω ↦ (F.toFun (X ω, Y ω)).2) P ∧
        (∀ a : ℝ, ¬ (fun ω ↦ (F.toFun (X ω, Y ω)).1) =ᵐ[P] fun _ ↦ a) ∧
        (∀ a : ℝ, ¬ (fun ω ↦ (F.toFun (X ω, Y ω)).2) =ᵐ[P] fun _ ↦ a) := by
  constructor
  · rintro ⟨μ, ν, μ', ν', ⟨_, _, _, _, hμnd, hνnd, hμ'nd, hν'nd, hDB⟩, hμs, hνs, _, _⟩
    let Ω := ↥(F.I₁.carrier ×ˢ F.I₂.carrier); let P : Measure Ω := (μ.prod ν).comap Subtype.val
    have hS := F.I₁.measurableSet.prod F.I₂.measurableSet
    have : IsProbabilityMeasure P :=
      (MeasurableEmbedding.subtype_coe hS).isProbabilityMeasure_comap
        (by simpa [Subtype.range_coe_subtype] using ae_prod_mem_prod hμs hνs)
    have hP : P.map Subtype.val = μ.prod ν := (map_comap_subtype_coe hS _).trans
      (Measure.restrict_eq_self_of_ae_mem (ae_prod_mem_prod hμs hνs))
    have hXm : Measurable fun ω : Ω ↦ ω.1.1 := measurable_fst.comp measurable_subtype_coe
    have hYm : Measurable fun ω : Ω ↦ ω.1.2 := measurable_snd.comp measurable_subtype_coe
    obtain ⟨hXL, hYL⟩ := hasLaw_coord_of_prod measurable_subtype_coe.aemeasurable hP
    have hXY := (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable).mpr
      (by rw [hXL.map_eq, hYL.map_eq]; exact hP)
    have hUV := (detailedBalance_iff_indepFun F.measurable_toFun hXL hYL hXY).mp hDB
    have hnc {Z : Ω → ℝ} {ρ : Measure ℝ} (hL : HasLaw Z ρ P) (hnd : IsNonDirac ρ) :
        ∀ a : ℝ, ¬ Z =ᵐ[P] fun _ ↦ a :=
      (isNonDirac_map_iff_not_ae_const hL.aemeasurable).mp (hL.map_eq ▸ hnd)
    exact ⟨Ω, inferInstance, P, inferInstance, _, _, hXm, hYm, fun ω ↦ ω.2.1, fun ω ↦ ω.2.2,
      hXY, hnc hXL hμnd, hnc hYL hνnd, hUV.2.2, hnc hUV.1 hμ'nd, hnc hUV.2.1 hν'nd⟩
  · rintro ⟨Ω, _, P, _, X, Y, hXm, hYm, hXI, hYI, hXY, hXnc, hYnc, hUV, hUnc, hVnc⟩
    have hUm := measurable_fst.comp (F.measurable_toFun.comp (hXm.prodMk hYm))
    have hVm := measurable_snd.comp (F.measurable_toFun.comp (hXm.prodMk hYm))
    have hsupp {Z : Ω → ℝ} {S : Set ℝ} (hm : Measurable Z) (hs : MeasurableSet S)
        (hz : ∀ ω, Z ω ∈ S) : (P.map Z) Sᶜ = 0 :=
      ae_iff.mp ((ae_map_iff hm.aemeasurable hs).mpr (Eventually.of_forall hz))
    have hnd {Z : Ω → ℝ} (hm : Measurable Z) (hnc : ∀ a : ℝ, ¬ Z =ᵐ[P] fun _ ↦ a) :
        IsNonDirac (P.map Z) := (isNonDirac_map_iff_not_ae_const hm.aemeasurable).mpr hnc
    exact ⟨_, _, _, _, isDetailedBalanceIntervalSolution_of_domain_support F ⟨inferInstance,
      inferInstance, inferInstance, inferInstance, hnd hXm hXnc, hnd hYm hYnc, hnd hUm hUnc,
      hnd hVm hVnc, (detailedBalance_iff_indepFun F.measurable_toFun (hasLaw_map hXm.aemeasurable)
        (hasLaw_map hYm.aemeasurable) hXY).mpr ⟨hasLaw_map hUm.aemeasurable,
          hasLaw_map hVm.aemeasurable, hUV⟩⟩
      (hsupp hXm F.I₁.measurableSet hXI) (hsupp hYm F.I₂.measurableSet hYI)⟩

/-! ### IP-equivalence (`df:IPeq`) and invariance of the IP property -/

/-- One-step IP-equivalence relation `F ~ Ftilde` on `IntervalBijection`. -/
def IPRelStep (F Ftilde : IntervalBijection) : Prop :=
  (∃ (g₁ : ↥Ftilde.I₁.carrier ≃ᵐ ↥F.I₁.carrier) (g₂ : ↥Ftilde.I₂.carrier ≃ᵐ ↥F.I₂.carrier)
     (h₁ : ↥F.J₁.carrier ≃ᵐ ↥Ftilde.J₁.carrier) (h₂ : ↥F.J₂.carrier ≃ᵐ ↥Ftilde.J₂.carrier),
     Ftilde = F.conj g₁ g₂ h₁ h₂) ∨ Ftilde = F.symm ∨ Ftilde = F.swapDomain
theorem ipRelStep_def : IPRelStep = fun F Ftilde : IntervalBijection ↦
    (∃ (g₁ : ↥Ftilde.I₁.carrier ≃ᵐ ↥F.I₁.carrier) (g₂ : ↥Ftilde.I₂.carrier ≃ᵐ ↥F.I₂.carrier)
       (h₁ : ↥F.J₁.carrier ≃ᵐ ↥Ftilde.J₁.carrier) (h₂ : ↥F.J₂.carrier ≃ᵐ ↥Ftilde.J₂.carrier),
       Ftilde = F.conj g₁ g₂ h₁ h₂) ∨ Ftilde = F.symm ∨ Ftilde = F.swapDomain := by rfl

theorem ipRelStep_symm {F Ftilde : IntervalBijection} (h : IPRelStep F Ftilde) :
    IPRelStep Ftilde F := by
  rcases h with ⟨g₁, g₂, h₁, h₂, hF⟩ | rfl | rfl
  · refine Or.inl ⟨g₁.symm, g₂.symm, h₁.symm, h₂.symm, IntervalBijection.ext rfl rfl rfl rfl
      fun z hz ↦ ?_⟩
    rw [Ftilde.conj_toFun g₁.symm g₂.symm h₁.symm h₂.symm hz,
      congrFun (congrArg IntervalBijection.toFun hF) _, F.conj_toFun g₁ g₂ h₁ h₂
        ⟨extendIntervalMap_mem g₁.symm hz.1, extendIntervalMap_mem g₂.symm hz.2⟩]
    simp only [Prod.map_apply', extendIntervalMap_apply_symm g₁ hz.1,
      extendIntervalMap_apply_symm g₂ hz.2, extendIntervalMap_symm_apply h₁ (F.toFun_mem hz).1,
      extendIntervalMap_symm_apply h₂ (F.toFun_mem hz).2]
  · exact Or.inr (Or.inl F.symm_symm.symm)
  · exact Or.inr (Or.inr F.swapDomain_swapDomain.symm)

/-- IP-equivalence on `IntervalBijection`: reflexive-transitive closure of `IPRelStep`. -/
def IPEquiv : IntervalBijection → IntervalBijection → Prop := Relation.ReflTransGen IPRelStep
theorem ipEquiv_def : IPEquiv = Relation.ReflTransGen IPRelStep := by rfl
theorem equivalence_ipEquiv : Equivalence IPEquiv where
  refl _ := Relation.ReflTransGen.refl; trans h₁ h₂ := Relation.ReflTransGen.trans h₁ h₂
  symm h := (@Relation.ReflTransGen.stdSymm _ IPRelStep ⟨fun _ _ ↦ ipRelStep_symm⟩).symm _ _ h

private lemma aemeasurable_of_map_prod_eq {F : ℝ × ℝ → ℝ × ℝ} {μ ν μ' ν' : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hμ'nd : IsNonDirac μ') (hmap : (μ.prod ν).map F = μ'.prod ν') :
    AEMeasurable F (μ.prod ν) := by
  by_contra hnot
  have h0 := congrArg (Measure.map Prod.fst) (hmap ▸
    Measure.map_of_not_aemeasurable_of_ne_zero hnot (IsProbabilityMeasure.ne_zero _))
  rw [Measure.map_fst_prod, measure_univ, one_smul, Measure.map_dirac' measurable_fst] at h0
  exact hμ'nd _ h0

/-- Concrete transfer of a detailed balance solution on `ℝ × ℝ` across coordinate-wise measurable
conjugation `(h₁ × h₂) ∘ F ∘ (g₁ × g₂)`. -/
theorem isDetailedBalanceSolution_of_conj {F Ftilde : ℝ × ℝ → ℝ × ℝ} {μ ν μ' ν' : Measure ℝ}
    (hDB : IsDetailedBalanceSolution F μ ν μ' ν') {g₁ g₁Inv g₂ g₂Inv h₁ h₁Inv h₂ h₂Inv : ℝ → ℝ}
    (hg₁ : Measurable g₁) (hg₁Inv : Measurable g₁Inv) (hg₂ : Measurable g₂)
    (hg₂Inv : Measurable g₂Inv) (hh₁ : Measurable h₁) (hh₁Inv : Measurable h₁Inv)
    (hh₂ : Measurable h₂) (hh₂Inv : Measurable h₂Inv) (hg₁_inv : ∀ᵐ x ∂μ, g₁ (g₁Inv x) = x)
    (hg₂_inv : ∀ᵐ y ∂ν, g₂ (g₂Inv y) = y)
    (hh₁_inv : ∀ᵐ u ∂μ', h₁Inv (h₁ u) = u) (hh₂_inv : ∀ᵐ v ∂ν', h₂Inv (h₂ v) = v)
    (hconj : ∀ᵐ w ∂((μ.map g₁Inv).prod (ν.map g₂Inv)),
      Ftilde w = Prod.map h₁ h₂ (F (Prod.map g₁ g₂ w))) :
    IsDetailedBalanceSolution Ftilde (μ.map g₁Inv) (ν.map g₂Inv) (μ'.map h₁) (ν'.map h₂) := by
  rcases hDB with ⟨_, _, _, _, hμnd, hνnd, hμ'nd, hν'nd, hmap⟩
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    isNonDirac_map_of_ae_leftInv hμnd hg₁ hg₁Inv hg₁_inv,
    isNonDirac_map_of_ae_leftInv hνnd hg₂ hg₂Inv hg₂_inv,
    isNonDirac_map_of_ae_leftInv hμ'nd hh₁Inv hh₁ hh₁_inv,
    isNonDirac_map_of_ae_leftInv hν'nd hh₂Inv hh₂ hh₂_inv, ?_⟩
  have hmF := aemeasurable_of_map_prod_eq hμ'nd hmap
  have hpb : ((μ.map g₁Inv).prod (ν.map g₂Inv)).map (Prod.map g₁ g₂) = μ.prod ν := by
    rw [← Measure.map_prod_map _ _ hg₁ hg₂, map_map_eq_self hg₁ hg₁Inv hg₁_inv,
      map_map_eq_self hg₂ hg₂Inv hg₂_inv]
  rw [Measure.map_congr hconj]
  change ((μ.map g₁Inv).prod (ν.map g₂Inv)).map (Prod.map h₁ h₂ ∘ F ∘ Prod.map g₁ g₂) = _
  rw [← AEMeasurable.map_map_of_aemeasurable (hh₁.prodMap hh₂).aemeasurable
      ((hpb ▸ hmF).comp_aemeasurable (hg₁.prodMap hg₂).aemeasurable),
    ← AEMeasurable.map_map_of_aemeasurable (hpb ▸ hmF) (hg₁.prodMap hg₂).aemeasurable,
    hpb, hmap, ← Measure.map_prod_map μ' ν' hh₁ hh₂]

/-- Concrete transfer of a detailed balance solution on `ℝ × ℝ` across inversion `F⁻¹`. -/
theorem isDetailedBalanceSolution_of_symm {F Finv : ℝ × ℝ → ℝ × ℝ} {μ ν μ' ν' : Measure ℝ}
    (hDB : IsDetailedBalanceSolution F μ ν μ' ν') (hFinvm : Measurable Finv)
    (hinv : ∀ᵐ z ∂(μ.prod ν), Finv (F z) = z) : IsDetailedBalanceSolution Finv μ' ν' μ ν := by
  rcases hDB with ⟨hμp, hνp, hμ'p, hν'p, hμnd, hνnd, hμ'nd, hν'nd, hmap⟩
  refine ⟨hμ'p, hν'p, hμp, hνp, hμ'nd, hν'nd, hμnd, hνnd, ?_⟩
  rw [← hmap, AEMeasurable.map_map_of_aemeasurable hFinvm.aemeasurable
    (aemeasurable_of_map_prod_eq hμ'nd hmap)]
  exact (Measure.map_congr hinv).trans Measure.map_id

/-- Concrete transfer of a detailed balance solution on `ℝ × ℝ` across transposition `F ∘ π`. -/
theorem isDetailedBalanceSolution_of_swap {F : ℝ × ℝ → ℝ × ℝ} {μ ν μ' ν' : Measure ℝ}
    (hDB : IsDetailedBalanceSolution F μ ν μ' ν') :
    IsDetailedBalanceSolution (F ∘ swapMap) ν μ μ' ν' := by
  rcases hDB with ⟨hμp, hνp, hμ'p, hν'p, hμnd, hνnd, hμ'nd, hν'nd, hmap⟩
  refine ⟨hνp, hμp, hμ'p, hν'p, hνnd, hμnd, hμ'nd, hν'nd, ?_⟩
  have hswap : (ν.prod μ).map swapMap = μ.prod ν := by rw [swapMap_def]; exact Measure.prod_swap
  rw [← AEMeasurable.map_map_of_aemeasurable
    (hswap ▸ aemeasurable_of_map_prod_eq hμ'nd hmap) measurable_swapMap.aemeasurable, hswap, hmap]

private lemma map_extendIntervalMap_compl {I J : OpenInterval} (e : ↥I.carrier ≃ᵐ ↥J.carrier)
    {μ : Measure ℝ} (hμ : μ I.carrierᶜ = 0) : (μ.map (extendIntervalMap e)) J.carrierᶜ = 0 := by
  rw [Measure.map_apply (measurable_extendIntervalMap e) J.measurableSet.compl]
  exact ae_iff.mp ((ae_iff.mpr hμ).mono fun _ hx ↦ by simpa using extendIntervalMap_mem e hx)

/-- Transfer of an interval detailed balance solution across coordinate-wise measurable
conjugation `(h₁ × h₂) ∘ F ∘ (g₁ × g₂)`. -/
theorem detailedBalance_of_conj (F : IntervalBijection) {A₁ A₂ B₁ B₂ : OpenInterval}
    (g₁ : ↥A₁.carrier ≃ᵐ ↥F.I₁.carrier) (g₂ : ↥A₂.carrier ≃ᵐ ↥F.I₂.carrier)
    (h₁ : ↥F.J₁.carrier ≃ᵐ ↥B₁.carrier) (h₂ : ↥F.J₂.carrier ≃ᵐ ↥B₂.carrier)
    {μ ν μ' ν' : Measure ℝ} (hsol : IsDetailedBalanceIntervalSolution F μ ν μ' ν') :
    IsDetailedBalanceIntervalSolution (F.conj g₁ g₂ h₁ h₂) (μ.map (extendIntervalMap g₁.symm))
      (ν.map (extendIntervalMap g₂.symm)) (μ'.map (extendIntervalMap h₁))
      (ν'.map (extendIntervalMap h₂)) := by
  rcases hsol with ⟨hDB, hμs, hνs, hμ's, hν's⟩; have ⟨_, _, _, _, _⟩ := hDB
  have hμt := map_extendIntervalMap_compl g₁.symm hμs
  have hνt := map_extendIntervalMap_compl g₂.symm hνs
  let m {I J : OpenInterval} (e : ↥I.carrier ≃ᵐ ↥J.carrier) := measurable_extendIntervalMap e
  exact isDetailedBalanceIntervalSolution_of_domain_support _
    (isDetailedBalanceSolution_of_conj hDB (m g₁) (m g₁.symm) (m g₂) (m g₂.symm) (m h₁)
      (m h₁.symm) (m h₂) (m h₂.symm)
      ((ae_iff.mpr hμs).mono fun _ hx ↦ extendIntervalMap_apply_symm g₁ hx)
      ((ae_iff.mpr hνs).mono fun _ hy ↦ extendIntervalMap_apply_symm g₂ hy)
      ((ae_iff.mpr hμ's).mono fun _ hu ↦ extendIntervalMap_symm_apply h₁ hu)
      ((ae_iff.mpr hν's).mono fun _ hv ↦ extendIntervalMap_symm_apply h₂ hv)
      ((ae_prod_mem_prod hμt hνt).mono fun _ hw ↦ F.conj_toFun g₁ g₂ h₁ h₂ hw)) hμt hνt

/-- Transfer of an interval detailed balance solution to `F⁻¹`. -/
theorem detailedBalance_of_symm (F : IntervalBijection) {μ ν μ' ν' : Measure ℝ}
    (hsol : IsDetailedBalanceIntervalSolution F μ ν μ' ν') :
    IsDetailedBalanceIntervalSolution F.symm μ' ν' μ ν :=
  have ⟨_, _, _, _, _⟩ := hsol.1
  ⟨isDetailedBalanceSolution_of_symm hsol.1 F.symm.measurable_toFun
    ((ae_prod_mem_prod hsol.2.1 hsol.2.2.1).mono fun _ hz ↦ F.symm_toFun_toFun hz),
    hsol.2.2.2.1, hsol.2.2.2.2, hsol.2.1, hsol.2.2.1⟩

/-- Transfer of an interval detailed balance solution to `F ∘ π`. -/
theorem detailedBalance_of_swapDomain (F : IntervalBijection) {μ ν μ' ν' : Measure ℝ}
    (hsol : IsDetailedBalanceIntervalSolution F μ ν μ' ν') :
    IsDetailedBalanceIntervalSolution F.swapDomain ν μ μ' ν' := by
  rcases hsol with ⟨hDB, hμs, hνs, hμ's, hν's⟩; have ⟨hμp, hνp, hμ'p, hν'p, _⟩ := hDB
  rcases isDetailedBalanceSolution_of_swap hDB with ⟨_, _, _, _, hνnd, hμnd, hμ'nd, hν'nd, hmap⟩
  exact ⟨⟨hνp, hμp, hμ'p, hν'p, hνnd, hμnd, hμ'nd, hν'nd, (Measure.map_congr
    ((ae_prod_mem_prod hνs hμs).mono fun _ hz ↦ F.swapDomain_toFun hz)).trans hmap⟩,
    hνs, hμs, hμ's, hν's⟩

theorem hasIPProperty_of_ipRelStep {F Ftilde : IntervalBijection} (h : IPRelStep F Ftilde) :
    HasIPProperty F → HasIPProperty Ftilde := by
  rintro ⟨μ, ν, μ', ν', hsol⟩; rcases h with ⟨g₁, g₂, h₁, h₂, hF⟩ | rfl | rfl
  · rw [hF]; exact ⟨_, _, _, _, detailedBalance_of_conj F g₁ g₂ h₁ h₂ hsol⟩
  · exact ⟨_, _, _, _, detailedBalance_of_symm F hsol⟩
  · exact ⟨_, _, _, _, detailedBalance_of_swapDomain F hsol⟩

/-- IP-equivalent interval bijections have the same IP property. -/
theorem hasIPProperty_iff_of_ipEquiv {F Ftilde : IntervalBijection} (h : IPEquiv F Ftilde) :
    HasIPProperty F ↔ HasIPProperty Ftilde := by
  have hfw : ∀ {A B : IntervalBijection}, IPEquiv A B → HasIPProperty A → HasIPProperty B := by
    intro A B hab hA; rw [ipEquiv_def] at hab
    induction hab with | refl => exact hA | tail _ s ih => exact hasIPProperty_of_ipRelStep s ih
  exact ⟨hfw h, hfw (equivalence_ipEquiv.symm h)⟩

/-! ### 2D Jacobian criterion for detailed balance -/

private lemma prod_restrict_withDensity_ofReal {A B : Set ℝ} {p q : ℝ → ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hp : Measurable p) (hq : Measurable q) (hp_nn : ∀ x ∈ A, 0 ≤ p x)
    {μ ν : Measure ℝ} (hμ : μ = (volume.restrict A).withDensity fun x ↦ ENNReal.ofReal (p x))
    (hν : ν = (volume.restrict B).withDensity fun y ↦ ENNReal.ofReal (q y)) :
    μ.prod ν = ((volume : Measure (ℝ × ℝ)).restrict (A ×ˢ B)).withDensity
      fun z ↦ ENNReal.ofReal (p z.1 * q z.2) := by
  rw [hμ, hν, prod_withDensity hp.ennreal_ofReal hq.ennreal_ofReal, Measure.prod_restrict,
    ← Measure.volume_eq_prod]
  exact withDensity_congr_ae ((ae_restrict_mem (hA.prod hB)).mono
    fun z hz ↦ (ENNReal.ofReal_mul (hp_nn z.1 hz.1)).symm)

/-- Two-dimensional Jacobian criterion: if `F` maps `S₁ ×ˢ S₂` bijectively and differentiably
onto `T₁ ×ˢ T₂` with Jacobian `J` and `p_X(x) p_Y(y) = J(x,y) p_U(u(x,y)) p_V(v(x,y))` on
`S₁ ×ˢ S₂`, then `(μ × ν) ∘ F⁻¹ = μ' × ν'`. -/
theorem detailedBalance_of_jacobian {S₁ S₂ T₁ T₂ : Set ℝ} (hS₁ : MeasurableSet S₁)
    (hS₂ : MeasurableSet S₂) (hT₁ : MeasurableSet T₁) (hT₂ : MeasurableSet T₂)
    {F : ℝ × ℝ → ℝ × ℝ} {f' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ × ℝ} {J : ℝ × ℝ → ℝ}
    (hFm : Measurable F) (hJm : Measurable J) (hInj : InjOn F (S₁ ×ˢ S₂))
    (hImg : F '' (S₁ ×ˢ S₂) = T₁ ×ˢ T₂)
    (hFderiv : ∀ z ∈ S₁ ×ˢ S₂, HasFDerivWithinAt F (f' z) (S₁ ×ˢ S₂) z)
    (hJ : ∀ z ∈ S₁ ×ˢ S₂, |(f' z).det| = J z) {pX pY pU pV : ℝ → ℝ} (hpX : Measurable pX)
    (hpY : Measurable pY) (hpU : Measurable pU) (hpV : Measurable pV)
    (hpX_nn : ∀ x ∈ S₁, 0 ≤ pX x) (hpU_nn : ∀ u ∈ T₁, 0 ≤ pU u) {μ ν μ' ν' : Measure ℝ}
    (hμ : μ = (volume.restrict S₁).withDensity fun x ↦ ENNReal.ofReal (pX x))
    (hν : ν = (volume.restrict S₂).withDensity fun y ↦ ENNReal.ofReal (pY y))
    (hμ' : μ' = (volume.restrict T₁).withDensity fun u ↦ ENNReal.ofReal (pU u))
    (hν' : ν' = (volume.restrict T₂).withDensity fun v ↦ ENNReal.ofReal (pV v))
    (hEq : ∀ x ∈ S₁, ∀ y ∈ S₂, pX x * pY y = J (x, y) * (pU (F (x, y)).1 * pV (F (x, y)).2)) :
    (μ.prod ν).map F = μ'.prod ν' := by
  let μ₀ : Measure (ℝ × ℝ) := (volume : Measure (ℝ × ℝ)).restrict (S₁ ×ˢ S₂)
  have hS := ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ))) (hS₁.prod hS₂)
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hJac : (μ₀.withDensity fun z ↦ ENNReal.ofReal (J z)).map F =
      (volume : Measure (ℝ × ℝ)).restrict (T₁ ×ˢ T₂) := by
    rw [withDensity_congr_ae (hS.mono fun z hz ↦ congrArg ENNReal.ofReal (hJ z hz).symm)]
    simpa [μ₀, hImg] using MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar
      (μ := (volume : Measure (ℝ × ℝ))) (hS₁.prod hS₂).nullMeasurableSet hFderiv hInj
  rw [prod_restrict_withDensity_ofReal hS₁ hS₂ hpX hpY hpX_nn hμ hν,
    prod_restrict_withDensity_ofReal hT₁ hT₂ hpU hpV hpU_nn hμ' hν']
  exact MeasureTheory.Measure.map_withDensity_eq_withDensity hFm hJm.ennreal_ofReal
    ((hpU.comp measurable_fst).mul (hpV.comp measurable_snd)).ennreal_ofReal hJac
    (hS.mono fun z hz ↦ by
      rw [← ENNReal.ofReal_mul ((hJ z hz).symm ▸ abs_nonneg _), ← hEq z.1 hz.1 z.2 hz.2])

/-! ### Weak-limit transfer of detailed balance -/

private theorem integral_eq_one_of_eq_withDensity {m μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Integrable f m) (hf_nn : 0 ≤ᵐ[m] f)
    (hμ : μ = m.withDensity fun x ↦ ENNReal.ofReal (f x)) : ∫ x, f x ∂m = 1 := by
  simpa [smul_eq_mul, hμ, TauCeti.Probability.integral_withDensity_ofReal hf.aemeasurable hf_nn]
    using (by simp : ∫ _, (1 : ℝ) ∂μ = 1)

private theorem prod_withDensity_ofReal {m₁ m₂ : Measure ℝ} [SFinite m₂]
    {a b : ProbabilityMeasure ℝ} {p q : ℝ → ℝ} (hp : Integrable p m₁) (hq : Integrable q m₂)
    (hp_nn : 0 ≤ᵐ[m₁] p) (ha : (a : Measure ℝ) = m₁.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hb : (b : Measure ℝ) = m₂.withDensity fun y ↦ ENNReal.ofReal (q y)) :
    ((a : Measure ℝ).prod (b : Measure ℝ)) =
      (m₁.prod m₂).withDensity fun z ↦ ENNReal.ofReal (p z.1 * q z.2) := by
  rw [ha, hb, prod_withDensity₀ hp.aemeasurable.ennreal_ofReal hq.aemeasurable.ennreal_ofReal]
  exact withDensity_congr_ae ((Measure.quasiMeasurePreserving_fst.ae hp_nn).mono
    fun _ hz ↦ (ENNReal.ofReal_mul hz).symm)

private lemma ae_mul_nonneg_prod {m₁ m₂ : Measure ℝ} {p q : ℝ → ℝ}
    (hp : 0 ≤ᵐ[m₁] p) (hq : 0 ≤ᵐ[m₂] q) : 0 ≤ᵐ[m₁.prod m₂] fun z ↦ p z.1 * q z.2 :=
  ((Measure.quasiMeasurePreserving_fst.ae hp).and
    (Measure.quasiMeasurePreserving_snd.ae hq)).mono fun _ ⟨hx, hy⟩ ↦ mul_nonneg hx hy

/-- Weak-limit IP transfer relative to `m₁, m₂` on `ℝ`: `L¹` convergence of input densities, weak
convergence of output marginals, and `(μ₀ × ν₀)`-a.e. pointwise convergence `F i → F₀` preserve
the detailed balance equation in the limit. -/
theorem detailedBalance_of_tendsto_density_pointwise {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [NeBot l] {m₁ m₂ : Measure ℝ} [SFinite m₁] [SFinite m₂]
    {μs νs μ's ν's : ι → ProbabilityMeasure ℝ} {μ₀ ν₀ μ'₀ ν'₀ : ProbabilityMeasure ℝ}
    {f : ι → ℝ → ℝ} {f₀ : ℝ → ℝ} {g : ι → ℝ → ℝ} {g₀ : ℝ → ℝ}
    (hf : ∀ i, Integrable (f i) m₁) (hf₀ : Integrable f₀ m₁) (hg : ∀ i, Integrable (g i) m₂)
    (hg₀ : Integrable g₀ m₂) (hf_nn : ∀ i, 0 ≤ᵐ[m₁] f i) (hf₀_nn : 0 ≤ᵐ[m₁] f₀)
    (hg_nn : ∀ i, 0 ≤ᵐ[m₂] g i) (hg₀_nn : 0 ≤ᵐ[m₂] g₀)
    (hμs : ∀ i, (μs i : Measure ℝ) = m₁.withDensity fun x ↦ ENNReal.ofReal (f i x))
    (hμ₀ : (μ₀ : Measure ℝ) = m₁.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
    (hνs : ∀ i, (νs i : Measure ℝ) = m₂.withDensity fun y ↦ ENNReal.ofReal (g i y))
    (hν₀ : (ν₀ : Measure ℝ) = m₂.withDensity fun y ↦ ENNReal.ofReal (g₀ y))
    (hf_lim : Tendsto (fun i ↦ ∫ x, ‖f i x - f₀ x‖ ∂m₁) l (𝓝 0))
    (hg_lim : Tendsto (fun i ↦ ∫ y, ‖g i y - g₀ y‖ ∂m₂) l (𝓝 0))
    (hμ' : Tendsto μ's l (𝓝 μ'₀)) (hν' : Tendsto ν's l (𝓝 ν'₀)) {F : ι → ℝ × ℝ → ℝ × ℝ}
    {F₀ : ℝ × ℝ → ℝ × ℝ} (hFm : ∀ i, Measurable (F i)) (hF₀m : Measurable F₀)
    (hDB : ∀ i, ((μs i : Measure ℝ).prod (νs i : Measure ℝ)).map (F i) =
      (μ's i : Measure ℝ).prod (ν's i : Measure ℝ)) (hF_lim : ∀ᵐ z ∂((μ₀ : Measure ℝ).prod
      (ν₀ : Measure ℝ)), Tendsto (fun i ↦ F i z) l (𝓝 (F₀ z))) :
    ((μ₀ : Measure ℝ).prod (ν₀ : Measure ℝ)).map F₀ =
      (μ'₀ : Measure ℝ).prod (ν'₀ : Measure ℝ) := by
  have hprod_rhs : Tendsto (fun i ↦ (μ's i).prod (ν's i)) l (𝓝 (μ'₀.prod ν'₀)) :=
    (ProbabilityMeasure.continuous_prod.tendsto (μ'₀, ν'₀)).comp (hμ'.prodMk_nhds hν')
  have hprod_lhs : Tendsto (fun i ↦ ((μs i).prod (νs i)).map (F i)) l
      (𝓝 ((μ₀.prod ν₀).map F₀)) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro φ
    have hterm2 := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖φ‖)
      (Eventually.of_forall fun i ↦ (φ.continuous.measurable.comp (hFm i)).aestronglyMeasurable)
      (Eventually.of_forall fun i ↦ Eventually.of_forall fun z ↦ φ.norm_coe_le_norm (F i z))
      (integrable_const _) (hF_lim.mono fun _ hz ↦ (φ.continuous.tendsto _).comp hz)
    have hterm1 : Tendsto (fun i ↦ (∫ z, φ (F i z) ∂((μs i : Measure ℝ).prod (νs i : Measure ℝ)))
        - ∫ z, φ (F i z) ∂((μ₀ : Measure ℝ).prod (ν₀ : Measure ℝ))) l (𝓝 0) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun i ↦ ?_) (by simpa only [add_zero, mul_zero] using (hf_lim.add hg_lim).const_mul ‖φ‖))
      have hφm : AEStronglyMeasurable (fun z ↦ φ (F i z)) (m₁.prod m₂) :=
        (φ.continuous.measurable.comp (hFm i)).aestronglyMeasurable
      have hφb : ∀ᵐ z ∂(m₁.prod m₂), ‖φ (F i z)‖ ≤ ‖φ‖ :=
        Eventually.of_forall fun z ↦ φ.norm_coe_le_norm (F i z)
      rw [sub_zero, prod_withDensity_ofReal (hf i) (hg i) (hf_nn i) (hμs i) (hνs i),
        prod_withDensity_ofReal hf₀ hg₀ hf₀_nn hμ₀ hν₀,
        TauCeti.Probability.integral_withDensity_ofReal ((hf i).mul_prod (hg i)).aemeasurable
          (ae_mul_nonneg_prod (hf_nn i) (hg_nn i)),
        TauCeti.Probability.integral_withDensity_ofReal (hf₀.mul_prod hg₀).aemeasurable
          (ae_mul_nonneg_prod hf₀_nn hg₀_nn)]
      simp only [smul_eq_mul]; rw [← integral_sub (((hf i).mul_prod (hg i)).mul_bdd hφm hφb)
        ((hf₀.mul_prod hg₀).mul_bdd hφm hφb)]
      have hi1 : Integrable (fun z ↦ ‖f i z.1 - f₀ z.1‖ * g i z.2) (m₁.prod m₂) :=
        ((hf i).sub hf₀).norm.mul_prod (hg i)
      have hi2 : Integrable (fun z ↦ f₀ z.1 * ‖g i z.2 - g₀ z.2‖) (m₁.prod m₂) :=
        hf₀.mul_prod ((hg i).sub hg₀).norm
      have hi_add : Integrable (fun z ↦ ‖f i z.1 - f₀ z.1‖ * g i z.2 +
          f₀ z.1 * ‖g i z.2 - g₀ z.2‖) (m₁.prod m₂) := hi1.add hi2
      refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (hi_add.mul_const ‖φ‖) ?_).trans_eq ?_)
      · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf₀_nn,
          Measure.quasiMeasurePreserving_snd.ae (hg_nn i)] with z hf0z hgiz
        rw [← sub_mul, norm_mul, show f i z.1 * g i z.2 - f₀ z.1 * g₀ z.2 =
          (f i z.1 - f₀ z.1) * g i z.2 + f₀ z.1 * (g i z.2 - g₀ z.2) by ring]
        exact mul_le_mul ((norm_add_le _ _).trans (by rw [norm_mul, norm_mul,
          Real.norm_of_nonneg hgiz, Real.norm_of_nonneg hf0z])) (φ.norm_coe_le_norm _)
          (norm_nonneg _) (by simp only [Pi.zero_apply] at hf0z hgiz; positivity)
      · rw [integral_mul_const, integral_add hi1 hi2, integral_prod_mul (fun x ↦ ‖f i x - f₀ x‖)
          (g i), integral_prod_mul f₀ (fun y ↦ ‖g i y - g₀ y‖),
          integral_eq_one_of_eq_withDensity (hg i) (hg_nn i) (hνs i),
          integral_eq_one_of_eq_withDensity hf₀ hf₀_nn hμ₀, mul_one, one_mul, mul_comm]
    simpa only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
      integral_map hF₀m.aemeasurable φ.continuous.aestronglyMeasurable, zero_add] using
      (hterm1.add hterm2).congr' (Eventually.of_forall fun i ↦ by
        dsimp only [Function.comp_def]
        rw [integral_map (hFm i).aemeasurable φ.continuous.aestronglyMeasurable, sub_add_cancel])
  simpa [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod] using
    congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hprod_lhs (hprod_rhs.congr fun i ↦
      ProbabilityMeasure.toMeasure_injective (by simpa only [ProbabilityMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_prod] using (hDB i).symm)))

private lemma l1_and_prob_tendsto_of_ae {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {m : Measure ℝ} {μs : ι → Measure ℝ} {μ₀ : Measure ℝ} [∀ i, IsProbabilityMeasure (μs i)]
    [IsProbabilityMeasure μ₀] {f : ι → ℝ → ℝ} {f₀ : ℝ → ℝ} (hf : ∀ i, Integrable (f i) m)
    (hf₀ : Integrable f₀ m) (hf_nn : ∀ i, 0 ≤ᵐ[m] f i) (hf₀_nn : 0 ≤ᵐ[m] f₀)
    (hμs : ∀ i, μs i = m.withDensity fun x ↦ ENNReal.ofReal (f i x))
    (hμ₀ : μ₀ = m.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
    (hlim : ∀ᵐ x ∂m, Tendsto (fun i ↦ f i x) l (𝓝 (f₀ x))) :
    Tendsto (fun i ↦ ∫ x, ‖f i x - f₀ x‖ ∂m) l (𝓝 0) ∧
      Tendsto (fun i ↦ (μs i).toProbabilityMeasure) l (𝓝 μ₀.toProbabilityMeasure) :=
  have hl1 := tendsto_integral_norm_sub_of_tendsto_integral hf hf₀ hf_nn hlim
    (by simp_rw [fun i ↦ integral_eq_one_of_eq_withDensity (hf i) (hf_nn i) (hμs i),
        integral_eq_one_of_eq_withDensity hf₀ hf₀_nn hμ₀]; exact tendsto_const_nhds)
  ⟨hl1, (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds l).mpr
    (FiniteMeasure.tendsto_of_tendsto_integral_norm_sub hf hf₀ hf_nn hf₀_nn hμs hμ₀ hl1)⟩

/-- Scheffé-combined weak-limit IP transfer for `Measure ℝ` families: given almost-everywhere
converging nonnegative integrable densities for all four marginals, detailed balance along the
family, and `F i → F₀` a.e., the limit satisfies `(μ₀ × ν₀) ∘ F₀⁻¹ = μ'₀ × ν'₀`. -/
theorem detailedBalance_of_ae_tendsto_densities {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [NeBot l] {m₁ m₂ m'₁ m'₂ : Measure ℝ} [SFinite m₁] [SFinite m₂]
    {μs νs μ's ν's : ι → Measure ℝ} {μ₀ ν₀ μ'₀ ν'₀ : Measure ℝ}
    [∀ i, IsProbabilityMeasure (μs i)] [∀ i, IsProbabilityMeasure (νs i)]
    [∀ i, IsProbabilityMeasure (μ's i)] [∀ i, IsProbabilityMeasure (ν's i)]
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀] [IsProbabilityMeasure μ'₀]
    [IsProbabilityMeasure ν'₀] {f g f' g' : ι → ℝ → ℝ} {f₀ g₀ f'₀ g'₀ : ℝ → ℝ}
    (hf : ∀ i, Integrable (f i) m₁) (hf₀ : Integrable f₀ m₁) (hg : ∀ i, Integrable (g i) m₂)
    (hg₀ : Integrable g₀ m₂) (hf' : ∀ i, Integrable (f' i) m'₁) (hf'₀ : Integrable f'₀ m'₁)
    (hg' : ∀ i, Integrable (g' i) m'₂) (hg'₀ : Integrable g'₀ m'₂)
    (hf_nn : ∀ i, 0 ≤ᵐ[m₁] f i) (hf₀_nn : 0 ≤ᵐ[m₁] f₀) (hg_nn : ∀ i, 0 ≤ᵐ[m₂] g i)
    (hg₀_nn : 0 ≤ᵐ[m₂] g₀) (hf'_nn : ∀ i, 0 ≤ᵐ[m'₁] f' i) (hf'₀_nn : 0 ≤ᵐ[m'₁] f'₀)
    (hg'_nn : ∀ i, 0 ≤ᵐ[m'₂] g' i) (hg'₀_nn : 0 ≤ᵐ[m'₂] g'₀)
    (hμs : ∀ i, μs i = m₁.withDensity fun x ↦ ENNReal.ofReal (f i x))
    (hμ₀ : μ₀ = m₁.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
    (hνs : ∀ i, νs i = m₂.withDensity fun y ↦ ENNReal.ofReal (g i y))
    (hν₀ : ν₀ = m₂.withDensity fun y ↦ ENNReal.ofReal (g₀ y))
    (hμ's : ∀ i, μ's i = m'₁.withDensity fun u ↦ ENNReal.ofReal (f' i u))
    (hμ'₀ : μ'₀ = m'₁.withDensity fun u ↦ ENNReal.ofReal (f'₀ u))
    (hν's : ∀ i, ν's i = m'₂.withDensity fun v ↦ ENNReal.ofReal (g' i v))
    (hν'₀ : ν'₀ = m'₂.withDensity fun v ↦ ENNReal.ofReal (g'₀ v))
    (hf_lim : ∀ᵐ x ∂m₁, Tendsto (fun i ↦ f i x) l (𝓝 (f₀ x)))
    (hg_lim : ∀ᵐ y ∂m₂, Tendsto (fun i ↦ g i y) l (𝓝 (g₀ y)))
    (hf'_lim : ∀ᵐ u ∂m'₁, Tendsto (fun i ↦ f' i u) l (𝓝 (f'₀ u)))
    (hg'_lim : ∀ᵐ v ∂m'₂, Tendsto (fun i ↦ g' i v) l (𝓝 (g'₀ v)))
    {F : ι → ℝ × ℝ → ℝ × ℝ} {F₀ : ℝ × ℝ → ℝ × ℝ} (hFm : ∀ i, Measurable (F i))
    (hF₀m : Measurable F₀) (hDB : ∀ i, ((μs i).prod (νs i)).map (F i) = (μ's i).prod (ν's i))
    (hF_lim : ∀ᵐ z ∂(μ₀.prod ν₀), Tendsto (fun i ↦ F i z) l (𝓝 (F₀ z))) :
    (μ₀.prod ν₀).map F₀ = μ'₀.prod ν'₀ :=
  detailedBalance_of_tendsto_density_pointwise
    (μs := fun i ↦ (μs i).toProbabilityMeasure) (νs := fun i ↦ (νs i).toProbabilityMeasure)
    (μ's := fun i ↦ (μ's i).toProbabilityMeasure)
    (ν's := fun i ↦ (ν's i).toProbabilityMeasure) (μ₀ := μ₀.toProbabilityMeasure)
    (ν₀ := ν₀.toProbabilityMeasure) (μ'₀ := μ'₀.toProbabilityMeasure)
    (ν'₀ := ν'₀.toProbabilityMeasure) hf hf₀ hg hg₀ hf_nn hf₀_nn hg_nn hg₀_nn hμs hμ₀ hνs hν₀
    (l1_and_prob_tendsto_of_ae hf hf₀ hf_nn hf₀_nn hμs hμ₀ hf_lim).1
    (l1_and_prob_tendsto_of_ae hg hg₀ hg_nn hg₀_nn hνs hν₀ hg_lim).1
    (l1_and_prob_tendsto_of_ae hf' hf'₀ hf'_nn hf'₀_nn hμ's hμ'₀ hf'_lim).2
    (l1_and_prob_tendsto_of_ae hg' hg'₀ hg'_nn hg'₀_nn hν's hν'₀ hg'_lim).2
    hFm hF₀m hDB hF_lim

end
end Papers.arxiv_2212_00963
