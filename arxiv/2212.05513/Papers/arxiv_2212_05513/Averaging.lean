module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kiss, Dávid Matolcsi, Máté
   Matolcsi, Gábor Somlai, "Tiling and weak tiling in $(\mathbb{Z}_p)^d$", arXiv:2212.05513,
   https://arxiv.org/abs/2212.05513. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.WeakTiling.Elementary
public import Papers.arxiv_2212_05513.WeakTilingBasics

/-!
# Section 2: Averaging and Complementary 4-Tuples in $(\mathbb{Z}/p\mathbb{Z})^d$

Formalization of Section 2 (`\section{Averaging}`, lines 241–366) of Kiss–Matolcsi–Matolcsi–
Somlai, *Tiling and weak tiling in $(\mathbb{Z}_p)^d$* (`arXiv:2212.05513`), built on
`PaperLib.Analysis.Fourier.WeakTiling.Elementary` and
`Papers.arxiv_2212_05513.WeakTilingBasics`.
Note that the functional pd-tiling definition is already provided in
`PaperLib.Analysis.Fourier.WeakTiling.Basic` as `AddChar.IsFunctionalPdTiling`.

## Main declarations

* `Papers.arxiv_2212_05513.IsRayType`, `Papers.arxiv_2212_05513.IsRayType.even`,
  `Papers.arxiv_2212_05513.IsRayType.realDft_stdAddCharVec`,
  `Papers.arxiv_2212_05513.IsRayType.realDftRe_stdAddCharVec`: ray-type functions on
  $(\mathbb{Z}/p\mathbb{Z})^d$, closure properties, automatic evenness, and DFT ray-type
  invariance.
* `Papers.arxiv_2212_05513.aveLeft`, `Papers.arxiv_2212_05513.aveRight`: normalized averaged
  autocorrelation $f$ of dilated copies $kA$ and dilated average $h$ of a weak pd-tiling weight
  $h_1$, with `Papers.arxiv_2212_05513.aveLeft_isRayType`,
  `Papers.arxiv_2212_05513.aveRight_isRayType`,
  `Papers.arxiv_2212_05513.sub_subset_support_aveLeft`,
  `Papers.arxiv_2212_05513.sum_aveLeft_eq_card`,
  `Papers.arxiv_2212_05513.realDftRe_aveLeft_zero`,
  `Papers.arxiv_2212_05513.sum_aveRight_eq`, and
  `Papers.arxiv_2212_05513.realDftRe_aveRight_zero`.
* `Papers.arxiv_2212_05513.isWeakPdTiling_image_smul`,
  `Papers.arxiv_2212_05513.isFunctionalPdTiling_autocorr_image_smul`,
  `Papers.arxiv_2212_05513.isFunctionalPdTiling_aveLeft`,
  `Papers.arxiv_2212_05513.support_aveLeft_inter_support`: first averaging step.
* `Papers.arxiv_2212_05513.isFunctionalPdTiling_comp_smul`,
  `Papers.arxiv_2212_05513.support_inter_comp_smul`,
  `Papers.arxiv_2212_05513.isFunctionalPdTiling_aveLeft_comp_smul`,
  `Papers.arxiv_2212_05513.isFunctionalPdTiling_aveLeft_aveRight`,
  `Papers.arxiv_2212_05513.support_aveLeft_inter_support_aveRight`: second averaging step.
* `Papers.arxiv_2212_05513.IsComplementaryQuadruple`,
  `Papers.arxiv_2212_05513.isComplementaryQuadruple_of_isFunctionalPdTiling`,
  `Papers.arxiv_2212_05513.isComplementaryQuadruple_aveLeft_aveRight`,
  `Papers.arxiv_2212_05513.isComplementaryQuadruple_aveLeft_aveRight_dft_zero`,
  `Papers.arxiv_2212_05513.exists_isComplementaryQuadruple_of_isAddTiling`,
  `Papers.arxiv_2212_05513.exists_isComplementaryQuadruple_of_isAddTile`,
  `Papers.arxiv_2212_05513.exists_isComplementaryQuadruple_of_isSpectral`: complementary
  4-tuples and the averaging corollary for weak pd-tilings, tilings, and nonempty spectral sets.
* `Papers.arxiv_2212_05513.isAddTiling_zmodThreeVecLineFinset`,
  `Papers.arxiv_2212_05513.isComplementaryQuadruple_zmodThreeVecLine_witness`,
  `Papers.arxiv_2212_05513.not_isRayType_zmodThreeZeroLineSet_indicator`,
  `Papers.arxiv_2212_05513.not_exists_isComplementaryQuadruple_empty`: concrete positive and
  negative witnesses on `Fin 2 → ZMod 3`.

## Source correspondence (`main.tex`, `arXiv:2212.05513`)

Section 2 (`\section{Averaging}`, lines 241–366):

* Lines 245–246: provided by `AddChar.IsFunctionalPdTiling` in
  `PaperLib.Analysis.Fourier.WeakTiling.Basic`.
* Lines 254–255 (ray-type functions): `Papers.arxiv_2212_05513.IsRayType`,
  `Papers.arxiv_2212_05513.isRayType_iff`, `Papers.arxiv_2212_05513.isRayType_iff_nat`,
  `Papers.arxiv_2212_05513.IsRayType.even`,
  `Papers.arxiv_2212_05513.IsRayType.realDft_stdAddCharVec`,
  `Papers.arxiv_2212_05513.IsRayType.realDftRe_stdAddCharVec`.
* Lines 282–299: `Papers.arxiv_2212_05513.aveLeft`,
  `Papers.arxiv_2212_05513.isWeakPdTiling_image_smul`,
  `Papers.arxiv_2212_05513.isFunctionalPdTiling_autocorr_image_smul`,
  `Papers.arxiv_2212_05513.isFunctionalPdTiling_aveLeft`,
  `Papers.arxiv_2212_05513.support_aveLeft_inter_support`.
* Lines 305–323: `Papers.arxiv_2212_05513.aveRight`,
  `Papers.arxiv_2212_05513.isFunctionalPdTiling_comp_smul`,
  `Papers.arxiv_2212_05513.support_inter_comp_smul`,
  `Papers.arxiv_2212_05513.isFunctionalPdTiling_aveLeft_comp_smul`,
  `Papers.arxiv_2212_05513.isFunctionalPdTiling_aveLeft_aveRight`,
  `Papers.arxiv_2212_05513.support_aveLeft_inter_support_aveRight`.
* Lines 329–351: `Papers.arxiv_2212_05513.sum_aveLeft_eq_card`,
  `Papers.arxiv_2212_05513.isComplementaryQuadruple_of_isFunctionalPdTiling`,
  `Papers.arxiv_2212_05513.isComplementaryQuadruple_aveLeft_aveRight`,
  `Papers.arxiv_2212_05513.isComplementaryQuadruple_aveLeft_aveRight_dft_zero`,
  `Papers.arxiv_2212_05513.exists_isComplementaryQuadruple_of_isAddTiling`,
  `Papers.arxiv_2212_05513.exists_isComplementaryQuadruple_of_isAddTile`,
  `Papers.arxiv_2212_05513.exists_isComplementaryQuadruple_of_isSpectral`.
* Lines 357–359 (complementary 4-tuple): `Papers.arxiv_2212_05513.IsComplementaryQuadruple` and
  its accessor API.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05513

open scoped BigOperators Pointwise

/-! ### Ray-Type Functions on $(\mathbb{Z}/p\mathbb{Z})^d$ -/

section RayType

/-- A function $f \colon (\mathbb{Z}/p\mathbb{Z})^d \to \alpha$ is *ray-type* if $f(kx) = f(x)$
for all nonzero $k \in \mathbb{Z}/p\mathbb{Z}$ and all $x \in (\mathbb{Z}/p\mathbb{Z})^d$. -/
def IsRayType {α : Type*} {p d : ℕ} (f : (Fin d → ZMod p) → α) : Prop :=
  ∀ (k : ZMod p), k ≠ 0 → ∀ x : Fin d → ZMod p, f (k • x) = f x

theorem isRayType_def {α : Type*} {p d : ℕ} (f : (Fin d → ZMod p) → α) :
    IsRayType f = ∀ (k : ZMod p), k ≠ 0 → ∀ x : Fin d → ZMod p, f (k • x) = f x := by rfl

@[simp, grind =]
theorem isRayType_iff {α : Type*} {p d : ℕ} (f : (Fin d → ZMod p) → α) :
    IsRayType f ↔ ∀ (k : ZMod p), k ≠ 0 → ∀ x : Fin d → ZMod p, f (k • x) = f x := by rfl

/-- Characterization of `IsRayType` in terms of integer dilations $1 \le k < p$. -/
theorem isRayType_iff_nat {α : Type*} {p d : ℕ} [NeZero p] (f : (Fin d → ZMod p) → α) :
    IsRayType f ↔
      ∀ k : ℕ, 1 ≤ k → k < p → ∀ x : Fin d → ZMod p, f ((k : ZMod p) • x) = f x := by
  refine ⟨fun hf k hk1 hkp x ↦ hf (k : ZMod p) (fun h0 ↦ ?_) x, fun hf k hk x ↦ ?_⟩
  · have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
    exact absurd (Nat.le_of_dvd hk1 hdvd) (not_le_of_gt hkp)
  · have hval1 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hk (by
      rw [← ZMod.natCast_zmod_val k, h0, Nat.cast_zero])
    simpa [ZMod.natCast_zmod_val] using hf k.val hval1 (ZMod.val_lt k) x

/-- Every constant function on $(\mathbb{Z}/p\mathbb{Z})^d$ is ray-type. -/
theorem isRayType_const {α : Type*} {p d : ℕ} (c : α) :
    IsRayType (fun _ : Fin d → ZMod p ↦ c) := fun _ _ _ ↦ rfl

/-- When $p$ is prime, the indicator function of any $\mathbb{F}_p$-subspace
$W \le (\mathbb{Z}/p\mathbb{Z})^d$ is ray-type. -/
theorem isRayType_indicator_submodule {α : Type*} [Zero α] [One α] {p d : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin d → ZMod p)) :
    IsRayType (Set.indicator (W : Set (Fin d → ZMod p)) (1 : (Fin d → ZMod p) → α)) := by
  intro k hk x
  have hmem : k • x ∈ W ↔ x ∈ W :=
    ⟨fun hkx ↦ by simpa [smul_smul, inv_mul_cancel₀ hk] using W.smul_mem k⁻¹ hkx,
     fun hx ↦ W.smul_mem k hx⟩
  by_cases hx : x ∈ W
  · have hkx : k • x ∈ (W : Set (Fin d → ZMod p)) := hmem.mpr hx
    have hx' : x ∈ (W : Set (Fin d → ZMod p)) := hx
    rw [Set.indicator_of_mem hkx, Set.indicator_of_mem hx', Pi.one_apply, Pi.one_apply]
  · have hkx : k • x ∉ (W : Set (Fin d → ZMod p)) := mt hmem.mp hx
    have hx' : x ∉ (W : Set (Fin d → ZMod p)) := hx
    rw [Set.indicator_of_notMem hkx, Set.indicator_of_notMem hx']

/-- When $p$ is prime, $\delta_0 = \mathbf{1}_{\{0\}}$ on $(\mathbb{Z}/p\mathbb{Z})^d$ is ray-type.
-/
theorem isRayType_delta_zero {α : Type*} [Zero α] [One α] {p d : ℕ} [Fact p.Prime] :
    IsRayType (Set.indicator ({0} : Set (Fin d → ZMod p)) (1 : (Fin d → ZMod p) → α)) := by
  simpa only [Submodule.bot_coe] using
    isRayType_indicator_submodule (α := α) (⊥ : Submodule (ZMod p) (Fin d → ZMod p))

/-- Pointwise sum of two ray-type functions is ray-type. -/
theorem IsRayType.add {α : Type*} [Add α] {p d : ℕ} {f g : (Fin d → ZMod p) → α}
    (hf : IsRayType f) (hg : IsRayType g) : IsRayType (f + g) :=
  fun k hk x ↦ by simp [hf k hk x, hg k hk x]

/-- Pointwise difference of two ray-type functions is ray-type. -/
theorem IsRayType.sub {α : Type*} [Sub α] {p d : ℕ} {f g : (Fin d → ZMod p) → α}
    (hf : IsRayType f) (hg : IsRayType g) : IsRayType (f - g) :=
  fun k hk x ↦ by simp [hf k hk x, hg k hk x]

/-- Scalar multiple of a ray-type function is ray-type. -/
theorem IsRayType.smul {R α : Type*} [SMul R α] {p d : ℕ} (c : R)
    {f : (Fin d → ZMod p) → α} (hf : IsRayType f) : IsRayType (c • f) :=
  fun k hk x ↦ by simp [hf k hk x]

/-- Finite sum of ray-type functions is ray-type. -/
theorem IsRayType.sum {ι α : Type*} [AddCommMonoid α] {p d : ℕ} (s : Finset ι)
    {F : ι → (Fin d → ZMod p) → α} (hF : ∀ i ∈ s, IsRayType (F i)) :
    IsRayType (∑ i ∈ s, F i) := fun k hk x ↦ by
  simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun i hi ↦ hF i hi k hk x

/-- Every ray-type function on $(\mathbb{Z}/p\mathbb{Z})^d$ is even: $f(-x) = f(x)$. -/
theorem IsRayType.even {α : Type*} {p d : ℕ} {f : (Fin d → ZMod p) → α}
    (hf : IsRayType f) (x : Fin d → ZMod p) : f (-x) = f x := by
  by_cases hneg : (-1 : ZMod p) = 0
  · have hx0 : x = 0 := by
      have h1 : (1 : ZMod p) = 0 := by
        calc (1 : ZMod p) = -(-1 : ZMod p) := (neg_neg 1).symm
          _ = 0 := by rw [hneg, neg_zero]
      calc x = (1 : ZMod p) • x := (one_smul (ZMod p) x).symm
        _ = (0 : ZMod p) • x := by rw [h1]
        _ = 0 := zero_smul (ZMod p) x
    rw [hx0, neg_zero]
  · simpa using hf (-1) hneg x

/-- For prime $p$, `fun t ↦ AddChar.realDft f (ZMod.stdAddCharVec t)` is ray-type whenever $f$ is
ray-type. -/
theorem IsRayType.realDft_stdAddCharVec {p d : ℕ} [Fact p.Prime]
    {f : (Fin d → ZMod p) → ℝ} (hf : IsRayType f) :
    IsRayType (fun t ↦ AddChar.realDft f (ZMod.stdAddCharVec t)) := fun k hk t ↦ by
  have hkinv : k⁻¹ ≠ 0 := inv_ne_zero hk
  have hcomp : (fun x : Fin d → ZMod p ↦ f (k⁻¹ • x)) = f := funext (hf k⁻¹ hkinv)
  have hft := ZMod.realDft_comp_smul_stdAddCharVec k⁻¹ hkinv f t
  rw [hcomp, inv_inv] at hft; exact hft.symm

/-- For prime $p$, `fun t ↦ AddChar.realDftRe f (ZMod.stdAddCharVec t)` is ray-type whenever $f$ is
ray-type. -/
theorem IsRayType.realDftRe_stdAddCharVec {p d : ℕ} [Fact p.Prime]
    {f : (Fin d → ZMod p) → ℝ} (hf : IsRayType f) :
    IsRayType (fun t ↦ AddChar.realDftRe f (ZMod.stdAddCharVec t)) := fun k hk t ↦ by
  have hft : AddChar.realDft f (ZMod.stdAddCharVec (k • t)) =
      AddChar.realDft f (ZMod.stdAddCharVec t) :=
    hf.realDft_stdAddCharVec k hk t
  dsimp only
  rw [AddChar.realDftRe_apply, AddChar.realDftRe_apply, hft]

end RayType

/-! ### Averaged Operators `aveLeft` and `aveRight` -/

section AveragedOperators

private lemma smul_injective_of_ne_zero {p d : ℕ} [Fact p.Prime] {k : ZMod p} (hk : k ≠ 0) :
    Function.Injective (fun x : Fin d → ZMod p ↦ k • x) := fun _ _ hxy ↦
  funext fun i ↦ mul_left_cancel₀ hk (congrFun hxy i)

private lemma card_image_smul {p d : ℕ} [Fact p.Prime] (A : Finset (Fin d → ZMod p))
    {k : ZMod p} (hk : k ≠ 0) : (A.image (k • ·)).card = A.card :=
  Finset.card_image_of_injective A (smul_injective_of_ne_zero hk)

private lemma realConv_sum_left {G ι : Type*} [AddCommGroup G] [Fintype G]
    (s : Finset ι) (F : ι → G → ℝ) (g : G → ℝ) :
    AddChar.realConv (∑ i ∈ s, F i) g = ∑ i ∈ s, AddChar.realConv (F i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddChar.realConv_add_left, ih]

private lemma realDft_sum {G ι : Type*} [AddCommGroup G] [Fintype G]
    (s : Finset ι) (F : ι → G → ℝ) (γ : AddChar G ℂ) :
    AddChar.realDft (∑ i ∈ s, F i) γ = ∑ i ∈ s, AddChar.realDft (F i) γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddChar.realDft_add, Pi.add_apply, ih]

private lemma card_filter_ne_zero {p : ℕ} [NeZero p] :
    (Finset.univ.filter (fun k : ZMod p ↦ k ≠ 0)).card = p - 1 := by
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
    Finset.card_univ, ZMod.card p]

private lemma cast_card_filter_ne_zero {p : ℕ} [Fact p.Prime] :
    ((Finset.univ.filter (fun k : ZMod p ↦ k ≠ 0)).card : ℝ) = (p : ℝ) - 1 := by
  rw [card_filter_ne_zero, Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one]

private lemma inv_sub_one_mul_card_filter_ne_zero {p : ℕ} [Fact p.Prime] :
    ((p : ℝ) - 1)⁻¹ * ((Finset.univ.filter (fun k : ZMod p ↦ k ≠ 0)).card : ℝ) = 1 := by
  have hp : (p : ℝ) - 1 ≠ 0 := by
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    linarith
  rw [cast_card_filter_ne_zero, inv_mul_cancel₀ hp]

private lemma indicator_nonneg_real {G : Type*} (S : Set G) (x : G) :
    0 ≤ Set.indicator S (1 : G → ℝ) x := by by_cases hx : x ∈ S <;> simp [hx]

private lemma sum_indicator_eq_card {G : Type*} [Fintype G] (S : Finset G) :
    ∑ x : G, Set.indicator (S : Set G) (1 : G → ℝ) x = (S.card : ℝ) := by
  have h1 : ∀ x ∈ S, Set.indicator (S : Set G) (1 : G → ℝ) x = 1 :=
    fun x hx ↦ Set.indicator_of_mem (Finset.mem_coe.mpr hx) _
  have h2 : ∀ x ∈ Finset.univ, x ∉ S → Set.indicator (S : Set G) (1 : G → ℝ) x = 0 :=
    fun x _ hx ↦ Set.indicator_of_notMem (Finset.mem_coe.not.mpr hx) _
  rw [← Finset.sum_subset (Finset.subset_univ S) h2, Finset.sum_congr rfl h1,
    Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma autocorr_image_smul_apply {p d : ℕ} [Fact p.Prime]
    (B : Finset (Fin d → ZMod p)) {c : ZMod p} (hc : c ≠ 0) (x : Fin d → ZMod p) :
    AddChar.realConv
        (Set.indicator ((B.image (c • ·) : Finset (Fin d → ZMod p)) : Set (Fin d → ZMod p)) 1)
        (fun y ↦ Set.indicator ((B.image (c • ·) : Finset (Fin d → ZMod p)) : Set (Fin d → ZMod p))
          1 (-y)) (c • x) =
      AddChar.realConv (Set.indicator (B : Set (Fin d → ZMod p)) 1)
        (fun y ↦ Set.indicator (B : Set (Fin d → ZMod p)) 1 (-y)) x := by
  have hinj : Function.Injective (fun a : Fin d → ZMod p ↦ c • a) := smul_injective_of_ne_zero hc
  rw [AddChar.realConv_indicator_left, AddChar.realConv_indicator_left,
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hneg1 : -(c • x - c • b) = c • (b - x) := by rw [neg_sub, smul_sub]
  have hneg2 : -(x - b) = b - x := neg_sub x b
  rw [hneg1, hneg2]
  have hmem : c • (b - x) ∈ ((B.image (c • ·) : Finset (Fin d → ZMod p)) : Set (Fin d → ZMod p)) ↔
      b - x ∈ (B : Set (Fin d → ZMod p)) := by
    simp only [Finset.mem_coe, Finset.mem_image]
    exact ⟨fun ⟨a, ha, ha_eq⟩ ↦ hinj ha_eq ▸ ha, fun hb ↦ ⟨b - x, hb, rfl⟩⟩
  by_cases hbx : b - x ∈ (B : Set (Fin d → ZMod p))
  · rw [Set.indicator_of_mem (hmem.mpr hbx), Set.indicator_of_mem hbx, Pi.one_apply, Pi.one_apply]
  · rw [Set.indicator_of_notMem (mt hmem.mp hbx), Set.indicator_of_notMem hbx]

/-- Normalized averaged autocorrelation of dilated copies $kA$ over nonzero scalars
$k \in (\mathbb{Z}/p\mathbb{Z})^\times$:
$f = \frac{1}{p - 1} \sum_{k \neq 0} \frac{1}{|A|} 1_{kA} * 1_{-kA}$. -/
noncomputable def aveLeft (p : ℕ) [NeZero p] {d : ℕ} (A : Finset (Fin d → ZMod p)) :
    (Fin d → ZMod p) → ℝ :=
  ((p : ℝ) - 1)⁻¹ • ∑ k ∈ Finset.univ.filter (fun k : ZMod p ↦ k ≠ 0),
    ((A.card : ℝ)⁻¹ • AddChar.realConv
      (Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) : Set (Fin d → ZMod p)) 1)
      (fun x ↦ Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) : Set (Fin d → ZMod p))
        1 (-x)))

/-- Function-level definitional formula for `ZMod.aveLeft`. -/
theorem aveLeft_def (p : ℕ) [NeZero p] {d : ℕ} (A : Finset (Fin d → ZMod p)) :
    aveLeft p A = ((p : ℝ) - 1)⁻¹ • ∑ k ∈ Finset.univ.filter (fun k : ZMod p ↦ k ≠ 0),
      ((A.card : ℝ)⁻¹ • AddChar.realConv
        (Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) : Set (Fin d → ZMod p)) 1)
        (fun x ↦ Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) :
          Set (Fin d → ZMod p)) 1 (-x))) := by rfl

/-- Pointwise evaluation formula for `ZMod.aveLeft`. -/
@[simp, grind =]
theorem aveLeft_apply (p : ℕ) [NeZero p] {d : ℕ} (A : Finset (Fin d → ZMod p))
    (x : Fin d → ZMod p) :
    aveLeft p A x = ((p : ℝ) - 1)⁻¹ * ∑ k ∈ Finset.univ.filter (fun k : ZMod p ↦ k ≠ 0),
      ((A.card : ℝ)⁻¹ * AddChar.realConv
        (Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) : Set (Fin d → ZMod p)) 1)
        (fun y ↦ Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) :
          Set (Fin d → ZMod p)) 1 (-y)) x) := by
  simp only [aveLeft_def, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]

/-- Nonnegativity of `ZMod.aveLeft p A`. -/
theorem aveLeft_nonneg {p d : ℕ} [NeZero p] (A : Finset (Fin d → ZMod p))
    (x : Fin d → ZMod p) : 0 ≤ aveLeft p A x := by
  rw [aveLeft_apply]
  have hp1 : 0 ≤ (p : ℝ) - 1 := by
    have hp : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast NeZero.pos p
    linarith
  refine mul_nonneg (inv_nonneg.mpr hp1) (Finset.sum_nonneg fun k _ ↦ ?_)
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (AddChar.realConv_nonneg (indicator_nonneg_real _) (fun y ↦ indicator_nonneg_real _ (-y)) x)

/-- Evaluation of `ZMod.aveLeft p A` at the origin equals `1` for prime $p$ and nonempty $A$. -/
theorem aveLeft_zero {p d : ℕ} [Fact p.Prime] {A : Finset (Fin d → ZMod p)}
    (hA : A.Nonempty) : aveLeft p A 0 = 1 := by
  rw [aveLeft_apply]
  have hterm : ∀ k ∈ Finset.univ.filter (fun k : ZMod p ↦ k ≠ 0),
      (A.card : ℝ)⁻¹ * AddChar.realConv
        (Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) : Set (Fin d → ZMod p)) 1)
        (fun y ↦ Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) :
          Set (Fin d → ZMod p)) 1 (-y)) 0 = 1 := fun k hk ↦ by
    have hk0 : k ≠ 0 := (Finset.mem_filter.mp hk).2
    rw [AddChar.realConv_indicator_left]
    have hind : ∑ a ∈ A.image (k • ·),
        Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) : Set (Fin d → ZMod p))
          (1 : (Fin d → ZMod p) → ℝ) (-(0 - a)) = ∑ _a ∈ A.image (k • ·), (1 : ℝ) :=
      Finset.sum_congr rfl fun a ha ↦ by
        have ha' : a ∈ ((A.image (k • ·) : Finset (Fin d → ZMod p)) : Set (Fin d → ZMod p)) := ha
        rw [zero_sub, neg_neg, Set.indicator_of_mem ha', Pi.one_apply]
    rw [hind, Finset.sum_const, nsmul_eq_mul, mul_one, card_image_smul A hk0,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hA.card_ne_zero)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
    inv_sub_one_mul_card_filter_ne_zero]

/-- For prime $p$, `ZMod.aveLeft p A` is a ray-type function. -/
theorem aveLeft_isRayType {p d : ℕ} [Fact p.Prime] (A : Finset (Fin d → ZMod p)) :
    IsRayType (aveLeft p A) := fun c hc x ↦ by
  rw [aveLeft_apply, aveLeft_apply]; congr 1
  let s : Finset (ZMod p) := Finset.univ.filter (fun k : ZMod p ↦ k ≠ 0)
  have hsum : ∑ k ∈ s, (A.card : ℝ)⁻¹ * AddChar.realConv
      (Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) : Set (Fin d → ZMod p)) 1)
      (fun y ↦ Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) :
        Set (Fin d → ZMod p)) 1 (-y)) (c • x) =
    ∑ k ∈ s, (A.card : ℝ)⁻¹ * AddChar.realConv
      (Set.indicator ((A.image ((c * k) • ·) : Finset (Fin d → ZMod p)) : Set (Fin d → ZMod p)) 1)
      (fun y ↦ Set.indicator ((A.image ((c * k) • ·) : Finset (Fin d → ZMod p)) :
        Set (Fin d → ZMod p)) 1 (-y)) (c • x) := by
    refine (Finset.sum_nbij' (fun k ↦ c * k) (fun k' ↦ c⁻¹ * k') ?_ ?_ ?_ ?_ ?_).symm
    · intro k hk
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact mul_ne_zero hc hk
    · intro k' hk'
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
      exact mul_ne_zero (inv_ne_zero hc) hk'
    · intro k _; simp [← mul_assoc, inv_mul_cancel₀ hc]
    · intro k' _; simp [← mul_assoc, mul_inv_cancel₀ hc]
    · intro _ _; rfl
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have himg : A.image ((c * k) • ·) = (A.image (k • ·)).image (c • ·) := by
    rw [Finset.image_image]; congr 1; ext a; simp [mul_assoc]
  rw [himg, autocorr_image_smul_apply (A.image (k • ·)) hc x]

/-- For prime $p$, $A - A \subseteq \mathrm{supp}(\mathrm{aveLeft}_p(A))$. -/
theorem sub_subset_support_aveLeft {p d : ℕ} [Fact p.Prime] (A : Finset (Fin d → ZMod p)) :
    (A : Set (Fin d → ZMod p)) - (A : Set (Fin d → ZMod p)) ⊆ Function.support (aveLeft p A) := by
  intro x hx
  rcases Set.mem_sub.mp hx with ⟨a, ha, _, _, _⟩
  have hA : A.Nonempty := ⟨a, Finset.mem_coe.mp ha⟩
  have hsupp : x ∈ Function.support ((A.card : ℝ)⁻¹ • AddChar.realConv
      (Set.indicator (A : Set (Fin d → ZMod p)) 1)
      (fun y ↦ Set.indicator (A : Set (Fin d → ZMod p)) 1 (-y))) := by
    rw [support_autocorr_indicator hA]; exact hx
  rw [Function.mem_support, Pi.smul_apply, smul_eq_mul] at hsupp
  have hpos1 : 0 < (A.card : ℝ)⁻¹ * AddChar.realConv
      (Set.indicator (A : Set (Fin d → ZMod p)) 1)
      (fun y ↦ Set.indicator (A : Set (Fin d → ZMod p)) 1 (-y)) x :=
    lt_of_le_of_ne (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (AddChar.realConv_nonneg (indicator_nonneg_real _) (fun y ↦ indicator_nonneg_real _ (-y)) x))
      hsupp.symm
  have h1_mem : (1 : ZMod p) ∈ Finset.univ.filter (fun k : ZMod p ↦ k ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ 1, one_ne_zero⟩
  have h1_eq : (A.image ((1 : ZMod p) • ·) : Finset (Fin d → ZMod p)) = A := by ext y; simp
  have hsum_pos : 0 < ∑ k ∈ Finset.univ.filter (fun k : ZMod p ↦ k ≠ 0),
      ((A.card : ℝ)⁻¹ * AddChar.realConv
        (Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) : Set (Fin d → ZMod p)) 1)
        (fun y ↦ Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) :
          Set (Fin d → ZMod p)) 1 (-y)) x) :=
    Finset.sum_pos' (fun k _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (AddChar.realConv_nonneg (indicator_nonneg_real _) (fun y ↦ indicator_nonneg_real _ (-y)) x))
      ⟨1, h1_mem, by simpa [h1_eq] using hpos1⟩
  have hp1_pos : 0 < ((p : ℝ) - 1)⁻¹ := by
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    exact inv_pos.mpr (by linarith)
  rw [Function.mem_support, aveLeft_apply]; exact ne_of_gt (mul_pos hp1_pos hsum_pos)

/-- Mass identity `\eqref{cara}`: $\sum_{x \in (\mathbb{Z}/p\mathbb{Z})^d} \mathrm{aveLeft}_p(A)(x)
= |A|$ for prime $p$ and nonempty $A$. -/
theorem sum_aveLeft_eq_card {p d : ℕ} [Fact p.Prime] {A : Finset (Fin d → ZMod p)}
    (hA : A.Nonempty) : ∑ x : Fin d → ZMod p, aveLeft p A x = (A.card : ℝ) := by
  simp_rw [aveLeft_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hterm : ∀ k ∈ Finset.univ.filter (fun k : ZMod p ↦ k ≠ 0),
      ∑ x : Fin d → ZMod p, (A.card : ℝ)⁻¹ * AddChar.realConv
        (Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) : Set (Fin d → ZMod p)) 1)
        (fun y ↦ Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) :
          Set (Fin d → ZMod p)) 1 (-y)) x = (A.card : ℝ) := fun k hk ↦ by
    have hk0 : k ≠ 0 := (Finset.mem_filter.mp hk).2
    let B := A.image (k • ·)
    have hBcard : (B.card : ℝ) = (A.card : ℝ) := by exact_mod_cast card_image_smul A hk0
    have hneg : ∑ y : Fin d → ZMod p,
        Set.indicator (B : Set (Fin d → ZMod p)) (1 : (Fin d → ZMod p) → ℝ) (-y) =
          (B.card : ℝ) := by
      rw [Fintype.sum_equiv (Equiv.neg (Fin d → ZMod p)) _
        (fun y ↦ Set.indicator (B : Set (Fin d → ZMod p)) (1 : (Fin d → ZMod p) → ℝ) y)
        (fun y ↦ by simp)]
      exact sum_indicator_eq_card B
    rw [← Finset.mul_sum, AddChar.sum_realConv, sum_indicator_eq_card B, hneg, hBcard,
      ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hA.card_ne_zero), one_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_sub_one_mul_card_filter_ne_zero, one_mul]

/-- Value of the DFT of `ZMod.aveLeft p A` at `0` equals `|A|` for prime $p$ and nonempty $A$. -/
theorem realDftRe_aveLeft_zero {p d : ℕ} [Fact p.Prime] {A : Finset (Fin d → ZMod p)}
    (hA : A.Nonempty) : AddChar.realDftRe (aveLeft p A) 0 = (A.card : ℝ) :=
  (AddChar.realDftRe_apply_zero_char (aveLeft p A)).trans (sum_aveLeft_eq_card hA)

/-- Explicit formula for `AddChar.realDft (ZMod.aveLeft p A)`. -/
theorem realDft_aveLeft_apply {p d : ℕ} [NeZero p] (A : Finset (Fin d → ZMod p))
    (γ : AddChar (Fin d → ZMod p) ℂ) :
    AddChar.realDft (aveLeft p A) γ =
      ((((p : ℝ) - 1)⁻¹ * (A.card : ℝ)⁻¹ *
        ∑ k ∈ Finset.univ.filter (fun k : ZMod p ↦ k ≠ 0),
          ‖AddChar.realDft (Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) :
            Set (Fin d → ZMod p)) 1) γ‖ ^ 2 : ℝ) : ℂ) := by
  rw [aveLeft_def, AddChar.realDft_smul, Pi.smul_apply, smul_eq_mul, realDft_sum]
  have hterm : ∀ k ∈ Finset.univ.filter (fun k : ZMod p ↦ k ≠ 0),
      AddChar.realDft ((A.card : ℝ)⁻¹ • AddChar.realConv
        (Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) : Set (Fin d → ZMod p)) 1)
        (fun x ↦ Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) :
          Set (Fin d → ZMod p)) 1 (-x))) γ =
        ((A.card : ℝ)⁻¹ : ℂ) *
          ((‖AddChar.realDft (Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) :
            Set (Fin d → ZMod p)) 1) γ‖ ^ 2 : ℝ) : ℂ) := fun k _ ↦ by
    rw [AddChar.realDft_smul, Pi.smul_apply, smul_eq_mul, AddChar.realDft_realConv_reflect_apply,
      Complex.ofReal_inv]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; push_cast; ring

/-- Dilated average of a function $h_1 \colon (\mathbb{Z}/p\mathbb{Z})^d \to \mathbb{R}$ over
nonzero scalars $k \in (\mathbb{Z}/p\mathbb{Z})^\times$:
$h(x) = \frac{1}{p - 1} \sum_{k \neq 0} h_1(kx)$. -/
noncomputable def aveRight (p : ℕ) [NeZero p] {d : ℕ} (h₁ : (Fin d → ZMod p) → ℝ) :
    (Fin d → ZMod p) → ℝ :=
  ((p : ℝ) - 1)⁻¹ • ∑ k ∈ Finset.univ.filter (fun k : ZMod p ↦ k ≠ 0), fun x ↦ h₁ (k • x)

/-- Function-level definitional formula for `ZMod.aveRight`. -/
theorem aveRight_def (p : ℕ) [NeZero p] {d : ℕ} (h₁ : (Fin d → ZMod p) → ℝ) :
    aveRight p h₁ = ((p : ℝ) - 1)⁻¹ •
      ∑ k ∈ Finset.univ.filter (fun k : ZMod p ↦ k ≠ 0), fun x ↦ h₁ (k • x) := by rfl

/-- Pointwise evaluation formula for `ZMod.aveRight`. -/
@[simp, grind =]
theorem aveRight_apply (p : ℕ) [NeZero p] {d : ℕ} (h₁ : (Fin d → ZMod p) → ℝ)
    (x : Fin d → ZMod p) :
    aveRight p h₁ x =
      ((p : ℝ) - 1)⁻¹ * ∑ k ∈ Finset.univ.filter (fun k : ZMod p ↦ k ≠ 0), h₁ (k • x) := by
  rw [aveRight_def, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]

/-- Nonnegativity of `ZMod.aveRight p h₁` whenever $h_1 \ge 0$. -/
theorem aveRight_nonneg {p d : ℕ} [NeZero p] {h₁ : (Fin d → ZMod p) → ℝ}
    (hh₁ : ∀ x, 0 ≤ h₁ x) (x : Fin d → ZMod p) : 0 ≤ aveRight p h₁ x := by
  rw [aveRight_apply]
  have hp1 : 0 ≤ (p : ℝ) - 1 := by
    have hp : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast NeZero.pos p
    linarith
  exact mul_nonneg (inv_nonneg.mpr hp1) (Finset.sum_nonneg fun k _ ↦ hh₁ (k • x))

/-- Normalization at $0$: `ZMod.aveRight p h₁ 0 = 1` when $p$ is prime and $h_1(0) = 1$. -/
theorem aveRight_zero {p d : ℕ} [Fact p.Prime] {h₁ : (Fin d → ZMod p) → ℝ}
    (h0 : h₁ 0 = 1) : aveRight p h₁ 0 = 1 := by
  rw [aveRight_apply]
  have hconst : ∀ k ∈ Finset.univ.filter (fun k : ZMod p ↦ k ≠ 0),
      h₁ (k • (0 : Fin d → ZMod p)) = 1 := fun k _ ↦ by rw [smul_zero, h0]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
    inv_sub_one_mul_card_filter_ne_zero]

/-- For prime $p$, `ZMod.aveRight p h₁` is a ray-type function. -/
theorem aveRight_isRayType {p d : ℕ} [Fact p.Prime] (h₁ : (Fin d → ZMod p) → ℝ) :
    IsRayType (aveRight p h₁) := fun c hc x ↦ by
  rw [aveRight_apply, aveRight_apply]; congr 1
  refine Finset.sum_nbij' (fun k ↦ k * c) (fun k' ↦ k' * c⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact mul_ne_zero hk hc
  · intro k' hk'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
    exact mul_ne_zero hk' (inv_ne_zero hc)
  · intro k _; simp [mul_assoc, mul_inv_cancel₀ hc]
  · intro k' _; simp [mul_assoc, inv_mul_cancel₀ hc]
  · intro k _; rw [smul_smul]

/-- Total-mass preservation for `ZMod.aveRight`: $\sum_{x} \mathrm{aveRight}_p(h_1)(x) =
\sum_x h_1(x)$ for prime $p$. -/
theorem sum_aveRight_eq {p d : ℕ} [Fact p.Prime] (h₁ : (Fin d → ZMod p) → ℝ) :
    ∑ x : Fin d → ZMod p, aveRight p h₁ x = ∑ x : Fin d → ZMod p, h₁ x := by
  simp_rw [aveRight_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hterm : ∀ k ∈ Finset.univ.filter (fun k : ZMod p ↦ k ≠ 0),
      ∑ x : Fin d → ZMod p, h₁ (k • x) = ∑ x : Fin d → ZMod p, h₁ x := fun k hk ↦ by
    have hk0 : k ≠ 0 := (Finset.mem_filter.mp hk).2
    let e : (Fin d → ZMod p) ≃ (Fin d → ZMod p) :=
      { toFun := fun x ↦ k • x
        invFun := fun y ↦ k⁻¹ • y
        left_inv := fun x ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hk0, one_smul]
        right_inv := fun y ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hk0, one_smul] }
    exact Fintype.sum_equiv e (fun x ↦ h₁ (k • x)) h₁ fun _ ↦ rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_sub_one_mul_card_filter_ne_zero, one_mul]

/-- Value of the DFT of `aveRight p h₁` at `0` equals $\sum_x h_1(x)$ for prime $p$. -/
theorem realDftRe_aveRight_zero {p d : ℕ} [Fact p.Prime] (h₁ : (Fin d → ZMod p) → ℝ) :
    AddChar.realDftRe (aveRight p h₁) 0 = ∑ x : Fin d → ZMod p, h₁ x :=
  (AddChar.realDftRe_apply_zero_char (aveRight p h₁)).trans (sum_aveRight_eq h₁)

end AveragedOperators

/-! ### Averaging Lemmas for Weak and Functional Pd-Tilings -/

section AveragingLemmas

private lemma isFunctionalPdTiling_average_left {G ι : Type*} [AddCommGroup G] [Fintype G]
    {s : Finset ι} (hs : s.Nonempty) {F : ι → G → ℝ} {h : G → ℝ}
    (hF : ∀ i ∈ s, AddChar.IsFunctionalPdTiling (F i) h) :
    AddChar.IsFunctionalPdTiling ((s.card : ℝ)⁻¹ • ∑ i ∈ s, F i) h := by
  have hsc_ne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hs)
  obtain ⟨i₀, hi₀⟩ := hs
  have hF' : ∀ i ∈ s, (∀ x, 0 ≤ F i x) ∧ (∀ x, 0 ≤ h x) ∧ F i 0 = 1 ∧ h 0 = 1 ∧
      AddChar.realConv (F i) h = 1 ∧
      (∀ γ : AddChar G ℂ, (AddChar.realDft (F i) γ).im = 0 ∧
        0 ≤ (AddChar.realDft (F i) γ).re) ∧
      (∀ γ : AddChar G ℂ, (AddChar.realDft h γ).im = 0 ∧ 0 ≤ (AddChar.realDft h γ).re) :=
    fun i hi ↦ (AddChar.isFunctionalPdTiling_iff (F i) h).mp (hF i hi)
  have h0_mem := hF' i₀ hi₀
  have hsc_inv : 0 ≤ (s.card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [AddChar.isFunctionalPdTiling_iff]
  refine ⟨fun x ↦ ?_, h0_mem.2.1, ?_, h0_mem.2.2.2.1, ?_, fun γ ↦ ?_, h0_mem.2.2.2.2.2.2⟩
  · rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    exact mul_nonneg hsc_inv (Finset.sum_nonneg fun i hi ↦ (hF' i hi).1 x)
  · rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have hsum0 : ∑ i ∈ s, F i 0 = (s.card : ℝ) := by
      rw [Finset.sum_congr rfl fun i hi ↦ (hF' i hi).2.2.1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum0, inv_mul_cancel₀ hsc_ne]
  · rw [AddChar.realConv_smul_left, realConv_sum_left]
    have hsum1 : ∑ i ∈ s, AddChar.realConv (F i) h = ∑ _i ∈ s, (1 : G → ℝ) :=
      Finset.sum_congr rfl fun i hi ↦ (hF' i hi).2.2.2.2.1
    rw [hsum1]; ext x
    rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.sum_const, nsmul_eq_mul, Pi.one_apply,
      mul_one, inv_mul_cancel₀ hsc_ne]
  · rw [AddChar.realDft_smul, Pi.smul_apply, smul_eq_mul, realDft_sum]
    have him : ∑ i ∈ s, AddChar.realDft (F i) γ =
        ((∑ i ∈ s, (AddChar.realDft (F i) γ).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i hi ↦ Complex.ext rfl ?_
      rw [Complex.ofReal_im]; exact ((hF' i hi).2.2.2.2.2.1 γ).1
    rw [him, ← Complex.ofReal_mul, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, mul_nonneg hsc_inv (Finset.sum_nonneg fun i hi ↦ ((hF' i hi).2.2.2.2.2.1 γ).2)⟩

/-- First half of Lemma `ave1`: if $1_A * h_1 = 1_G$ is a weak pd-tiling of
$(\mathbb{Z}/p\mathbb{Z})^d$ ($p$ prime), then $1_{kA} * h_1 = 1_G$ is a weak pd-tiling for
every nonzero $k \in \mathbb{Z}/p\mathbb{Z}$. -/
theorem isWeakPdTiling_image_smul {p d : ℕ} [Fact p.Prime]
    {A : Finset (Fin d → ZMod p)} {h₁ : (Fin d → ZMod p) → ℝ}
    (hA : A.IsWeakPdTiling h₁) {k : ZMod p} (hk : k ≠ 0) :
    (A.image (k • ·)).IsWeakPdTiling h₁ := by
  rw [Finset.isWeakPdTiling_iff]
  refine ⟨hA.nonneg, hA.apply_zero, ?_, fun γ ↦ ⟨hA.im_realDft_eq_zero γ, hA.re_realDft_nonneg γ⟩⟩
  apply AddChar.realDft_injective; ext γ
  obtain ⟨t, rfl⟩ := (ZMod.stdAddCharVecEquiv p d).surjective γ
  rw [ZMod.stdAddCharVecEquiv_apply, AddChar.realDft_realConv_apply, AddChar.realDft_const_one]
  by_cases ht : t = 0
  · subst ht
    rw [ZMod.stdAddCharVec_zero]
    simp only [↓reduceIte]
    rw [AddChar.realDft_indicator_zero, card_image_smul A hk,
      ← AddChar.realDft_indicator_zero A]
    simpa using hA.realDft_mul_eq 0
  · have hχ : ZMod.stdAddCharVec t ≠ 0 := by
      intro h0; rw [← ZMod.stdAddCharVec_zero] at h0; exact ht (ZMod.stdAddCharVec_injective h0)
    simp only [hχ, ↓reduceIte]
    have hmul := hA.realDft_mul_eq (ZMod.stdAddCharVec t)
    simp only [hχ, ↓reduceIte] at hmul
    rcases mul_eq_zero.mp hmul with hAt | hh1t
    · rw [(ZMod.realDft_indicator_image_smul_eq_zero_iff k hk A t).mpr hAt, zero_mul]
    · rw [hh1t, mul_zero]

/-- Normalized autocorrelation of dilated sets: $f_k = \frac{1}{|A|} 1_{kA} * 1_{-kA}$ forms a
functional pd-tiling $(f_k, h_1)$ for each nonzero $k \in \mathbb{Z}/p\mathbb{Z}$. -/
theorem isFunctionalPdTiling_autocorr_image_smul {p d : ℕ} [Fact p.Prime]
    {A : Finset (Fin d → ZMod p)} {h₁ : (Fin d → ZMod p) → ℝ}
    (hA : A.IsWeakPdTiling h₁) {k : ZMod p} (hk : k ≠ 0) :
    AddChar.IsFunctionalPdTiling
      ((A.card : ℝ)⁻¹ • AddChar.realConv
        (Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) : Set (Fin d → ZMod p)) 1)
        (fun x ↦ Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) :
          Set (Fin d → ZMod p)) 1 (-x))) h₁ := by
  have hcard : (A.image (k • ·)).card = A.card := card_image_smul A hk
  simpa only [hcard] using (isWeakPdTiling_image_smul hA hk).isFunctionalPdTiling

/-- First averaging lemma (`ave1`): $(\mathrm{aveLeft}_p(A), h_1)$ is a functional pd-tiling. -/
theorem isFunctionalPdTiling_aveLeft {p d : ℕ} [Fact p.Prime]
    {A : Finset (Fin d → ZMod p)} {h₁ : (Fin d → ZMod p) → ℝ} (hA : A.IsWeakPdTiling h₁) :
    AddChar.IsFunctionalPdTiling (aveLeft p A) h₁ := by
  let s : Finset (ZMod p) := Finset.univ.filter (fun k : ZMod p ↦ k ≠ 0)
  have hs : s.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, one_ne_zero⟩⟩
  have havg := isFunctionalPdTiling_average_left hs
    (F := fun k ↦ (A.card : ℝ)⁻¹ • AddChar.realConv
      (Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) : Set (Fin d → ZMod p)) 1)
      (fun x ↦ Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) :
        Set (Fin d → ZMod p)) 1 (-x)))
    fun k hk ↦ isFunctionalPdTiling_autocorr_image_smul hA (Finset.mem_filter.mp hk).2
  rwa [cast_card_filter_ne_zero, ← aveLeft_def] at havg

/-- Support separation $\mathrm{supp}(\mathrm{aveLeft}_p(A)) \cap \mathrm{supp}(h_1) = \{0\}$. -/
theorem support_aveLeft_inter_support {p d : ℕ} [Fact p.Prime]
    {A : Finset (Fin d → ZMod p)} {h₁ : (Fin d → ZMod p) → ℝ} (hA : A.IsWeakPdTiling h₁) :
    Function.support (aveLeft p A) ∩ Function.support h₁ = {0} :=
  (isFunctionalPdTiling_aveLeft hA).support_inter

/-- Dilation invariance of functional pd-tilings when the left factor is ray-type: if $f$ is
ray-type and $(f, h_1)$ is a functional pd-tiling of $(\mathbb{Z}/p\mathbb{Z})^d$ ($p$ prime),
then $(f, x \mapsto h_1(kx))$ is also a functional pd-tiling for every nonzero
$k \in \mathbb{Z}/p\mathbb{Z}$. -/
theorem isFunctionalPdTiling_comp_smul {p d : ℕ} [Fact p.Prime]
    {f h₁ : (Fin d → ZMod p) → ℝ} (hf : IsRayType f)
    (hfh : AddChar.IsFunctionalPdTiling f h₁) {k : ZMod p} (hk : k ≠ 0) :
    AddChar.IsFunctionalPdTiling f (fun x ↦ h₁ (k • x)) := by
  rcases (AddChar.isFunctionalPdTiling_iff f h₁).mp hfh with
    ⟨hf_nn, hh_nn, hf0, hh0, hconv_eq, hdft_f, hdft_h⟩
  have hdft_spec : ∀ γ : AddChar (Fin d → ZMod p) ℂ,
      (AddChar.realDft (fun x ↦ h₁ (k • x)) γ).im = 0 ∧
        0 ≤ (AddChar.realDft (fun x ↦ h₁ (k • x)) γ).re := by
    intro γ; obtain ⟨t, rfl⟩ := (ZMod.stdAddCharVecEquiv p d).surjective γ
    rw [ZMod.stdAddCharVecEquiv_apply, ZMod.realDft_comp_smul_stdAddCharVec k hk h₁ t]
    exact hdft_h (ZMod.stdAddCharVec (k⁻¹ • t))
  rw [AddChar.isFunctionalPdTiling_iff]
  refine ⟨hf_nn, fun x ↦ hh_nn (k • x), hf0, by simp [hh0], ?_, hdft_f, hdft_spec⟩
  apply AddChar.realDft_injective; ext γ
  obtain ⟨t, rfl⟩ := (ZMod.stdAddCharVecEquiv p d).surjective γ
  rw [ZMod.stdAddCharVecEquiv_apply, AddChar.realDft_realConv_apply, AddChar.realDft_const_one,
    ZMod.realDft_comp_smul_stdAddCharVec k hk h₁ t]
  have hkinv : k⁻¹ ≠ 0 := inv_ne_zero hk
  have hft : AddChar.realDft f (ZMod.stdAddCharVec (k⁻¹ • t)) =
      AddChar.realDft f (ZMod.stdAddCharVec t) :=
    hf.realDft_stdAddCharVec k⁻¹ hkinv t
  rw [← hft]
  have hconv := congrArg (fun g ↦ AddChar.realDft g (ZMod.stdAddCharVec (k⁻¹ • t))) hconv_eq
  rw [AddChar.realDft_realConv_apply, AddChar.realDft_const_one] at hconv
  rw [hconv]
  have heq : (ZMod.stdAddCharVec (k⁻¹ • t) = 0) ↔ (ZMod.stdAddCharVec t = 0) := by
    rw [← ZMod.stdAddCharVec_zero, ZMod.stdAddCharVec_injective.eq_iff,
      ZMod.stdAddCharVec_injective.eq_iff]
    exact ⟨fun h0 ↦ by simpa [smul_smul, mul_inv_cancel₀ hk] using congrArg (k • ·) h0,
      fun h0 ↦ by simp [h0]⟩
  by_cases ht : ZMod.stdAddCharVec t = 0
  · simp [heq.mpr ht, ht]
  · simp [mt heq.mp ht, ht]

/-- Support separation $\mathrm{supp}(f) \cap \mathrm{supp}(x \mapsto h_1(kx)) = \{0\}$. -/
theorem support_inter_comp_smul {p d : ℕ} [Fact p.Prime]
    {f h₁ : (Fin d → ZMod p) → ℝ} (hf : IsRayType f)
    (hfh : AddChar.IsFunctionalPdTiling f h₁) {k : ZMod p} (hk : k ≠ 0) :
    Function.support f ∩ Function.support (fun x ↦ h₁ (k • x)) = {0} :=
  (isFunctionalPdTiling_comp_smul hf hfh hk).support_inter

/-- First part of Lemma `ave2`: for nonzero $k$, $(\mathrm{aveLeft}_p(A), x \mapsto h_1(kx))$
is a functional pd-tiling. -/
theorem isFunctionalPdTiling_aveLeft_comp_smul {p d : ℕ} [Fact p.Prime]
    {A : Finset (Fin d → ZMod p)} {h₁ : (Fin d → ZMod p) → ℝ}
    (hA : A.IsWeakPdTiling h₁) {k : ZMod p} (hk : k ≠ 0) :
    AddChar.IsFunctionalPdTiling (aveLeft p A) (fun x ↦ h₁ (k • x)) :=
  isFunctionalPdTiling_comp_smul (aveLeft_isRayType A) (isFunctionalPdTiling_aveLeft hA) hk

/-- Second averaging lemma (`ave2`): $(\mathrm{aveLeft}_p(A), \mathrm{aveRight}_p(h_1))$ is a
functional pd-tiling. -/
theorem isFunctionalPdTiling_aveLeft_aveRight {p d : ℕ} [Fact p.Prime]
    {A : Finset (Fin d → ZMod p)} {h₁ : (Fin d → ZMod p) → ℝ} (hA : A.IsWeakPdTiling h₁) :
    AddChar.IsFunctionalPdTiling (aveLeft p A) (aveRight p h₁) := by
  let s : Finset (ZMod p) := Finset.univ.filter (fun k : ZMod p ↦ k ≠ 0)
  have hs : s.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, one_ne_zero⟩⟩
  have havg := isFunctionalPdTiling_average_left hs
    (F := fun k x ↦ h₁ (k • x)) (h := aveLeft p A)
    fun k hk ↦ (AddChar.isFunctionalPdTiling_comm _ _).mp
      (isFunctionalPdTiling_aveLeft_comp_smul hA (Finset.mem_filter.mp hk).2)
  dsimp only [s] at havg
  rw [cast_card_filter_ne_zero, ← aveRight_def, AddChar.isFunctionalPdTiling_comm] at havg
  exact havg

/-- Support separation
$\mathrm{supp}(\mathrm{aveLeft}_p(A)) \cap \mathrm{supp}(\mathrm{aveRight}_p(h_1)) = \{0\}$. -/
theorem support_aveLeft_inter_support_aveRight {p d : ℕ} [Fact p.Prime]
    {A : Finset (Fin d → ZMod p)} {h₁ : (Fin d → ZMod p) → ℝ} (hA : A.IsWeakPdTiling h₁) :
    Function.support (aveLeft p A) ∩ Function.support (aveRight p h₁) = {0} :=
  (isFunctionalPdTiling_aveLeft_aveRight hA).support_inter

end AveragingLemmas

/-! ### Complementary 4-Tuples and Averaging Corollary -/

section ComplementaryQuadruple

/-- A 4-tuple $(f, h, \widehat{f}, \widehat{h})$ of real-valued functions on
$(\mathbb{Z}/p\mathbb{Z})^d$ is a *complementary 4-tuple* if $\widehat{f}, \widehat{h}$ are the
(purely real) DFTs of $f, h$ under `ZMod.stdAddCharVec`, all four functions are ray-type,
$f, h \ge 0$, $f(0) = h(0) = 1$, $f * h = 1_G$, $\mathrm{supp}(f) \cap \mathrm{supp}(h) = \{0\}$,
$\widehat{f}, \widehat{h} \ge 0$, $\widehat{f}(0) > 0$, $\widehat{f}(0)\,\widehat{h}(0) = p^d$,
$\widehat{f} * \widehat{h} = p^d 1_{\widehat{G}}$, and
$\mathrm{supp}(\widehat{f}) \cap \mathrm{supp}(\widehat{h}) = \{0\}$. -/
def IsComplementaryQuadruple {p d : ℕ} [NeZero p]
    (f h fHat hHat : (Fin d → ZMod p) → ℝ) : Prop :=
  fHat = (fun t ↦ AddChar.realDftRe f (ZMod.stdAddCharVec t)) ∧
    hHat = (fun t ↦ AddChar.realDftRe h (ZMod.stdAddCharVec t)) ∧
    (∀ t, (AddChar.realDft f (ZMod.stdAddCharVec t)).im = 0) ∧
    (∀ t, (AddChar.realDft h (ZMod.stdAddCharVec t)).im = 0) ∧
    IsRayType f ∧ IsRayType h ∧ IsRayType fHat ∧ IsRayType hHat ∧
    (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ h x) ∧ f 0 = 1 ∧ h 0 = 1 ∧
    AddChar.realConv f h = 1 ∧ Function.support f ∩ Function.support h = {0} ∧
    (∀ t, 0 ≤ fHat t) ∧ (∀ t, 0 ≤ hHat t) ∧
    0 < fHat 0 ∧ fHat 0 * hHat 0 = (p : ℝ) ^ d ∧
    AddChar.realConv fHat hHat = (fun _ ↦ (p : ℝ) ^ d) ∧
    Function.support fHat ∩ Function.support hHat = {0}

theorem isComplementaryQuadruple_def {p d : ℕ} [NeZero p] (f h fHat hHat : (Fin d → ZMod p) → ℝ) :
    IsComplementaryQuadruple f h fHat hHat =
      (fHat = (fun t ↦ AddChar.realDftRe f (ZMod.stdAddCharVec t)) ∧
        hHat = (fun t ↦ AddChar.realDftRe h (ZMod.stdAddCharVec t)) ∧
        (∀ t, (AddChar.realDft f (ZMod.stdAddCharVec t)).im = 0) ∧
        (∀ t, (AddChar.realDft h (ZMod.stdAddCharVec t)).im = 0) ∧
        IsRayType f ∧ IsRayType h ∧ IsRayType fHat ∧ IsRayType hHat ∧
        (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ h x) ∧ f 0 = 1 ∧ h 0 = 1 ∧
        AddChar.realConv f h = 1 ∧ Function.support f ∩ Function.support h = {0} ∧
        (∀ t, 0 ≤ fHat t) ∧ (∀ t, 0 ≤ hHat t) ∧
        0 < fHat 0 ∧ fHat 0 * hHat 0 = (p : ℝ) ^ d ∧
        AddChar.realConv fHat hHat = (fun _ ↦ (p : ℝ) ^ d) ∧
        Function.support fHat ∩ Function.support hHat = {0}) := by rfl

@[simp, grind =]
theorem isComplementaryQuadruple_iff {p d : ℕ} [NeZero p] (f h fHat hHat : (Fin d → ZMod p) → ℝ) :
    IsComplementaryQuadruple f h fHat hHat ↔
      fHat = (fun t ↦ AddChar.realDftRe f (ZMod.stdAddCharVec t)) ∧
        hHat = (fun t ↦ AddChar.realDftRe h (ZMod.stdAddCharVec t)) ∧
        (∀ t, (AddChar.realDft f (ZMod.stdAddCharVec t)).im = 0) ∧
        (∀ t, (AddChar.realDft h (ZMod.stdAddCharVec t)).im = 0) ∧
        IsRayType f ∧ IsRayType h ∧ IsRayType fHat ∧ IsRayType hHat ∧
        (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ h x) ∧ f 0 = 1 ∧ h 0 = 1 ∧
        AddChar.realConv f h = 1 ∧ Function.support f ∩ Function.support h = {0} ∧
        (∀ t, 0 ≤ fHat t) ∧ (∀ t, 0 ≤ hHat t) ∧
        0 < fHat 0 ∧ fHat 0 * hHat 0 = (p : ℝ) ^ d ∧
        AddChar.realConv fHat hHat = (fun _ ↦ (p : ℝ) ^ d) ∧
        Function.support fHat ∩ Function.support hHat = {0} := by rfl

section Accessors

variable {p d : ℕ} [NeZero p] {f h fHat hHat : (Fin d → ZMod p) → ℝ}

theorem IsComplementaryQuadruple.dft_left_eq (hq : IsComplementaryQuadruple f h fHat hHat) :
    fHat = fun t ↦ AddChar.realDftRe f (ZMod.stdAddCharVec t) := hq.1
theorem IsComplementaryQuadruple.dft_right_eq (hq : IsComplementaryQuadruple f h fHat hHat) :
    hHat = fun t ↦ AddChar.realDftRe h (ZMod.stdAddCharVec t) := hq.2.1
theorem IsComplementaryQuadruple.im_realDft_left_eq_zero
    (hq : IsComplementaryQuadruple f h fHat hHat) (t : Fin d → ZMod p) :
    (AddChar.realDft f (ZMod.stdAddCharVec t)).im = 0 := hq.2.2.1 t
theorem IsComplementaryQuadruple.im_realDft_right_eq_zero
    (hq : IsComplementaryQuadruple f h fHat hHat) (t : Fin d → ZMod p) :
    (AddChar.realDft h (ZMod.stdAddCharVec t)).im = 0 := hq.2.2.2.1 t
theorem IsComplementaryQuadruple.isRayType_left (hq : IsComplementaryQuadruple f h fHat hHat) :
    IsRayType f := hq.2.2.2.2.1
theorem IsComplementaryQuadruple.isRayType_right (hq : IsComplementaryQuadruple f h fHat hHat) :
    IsRayType h := hq.2.2.2.2.2.1
theorem IsComplementaryQuadruple.isRayType_dft_left
    (hq : IsComplementaryQuadruple f h fHat hHat) : IsRayType fHat := hq.2.2.2.2.2.2.1
theorem IsComplementaryQuadruple.isRayType_dft_right
    (hq : IsComplementaryQuadruple f h fHat hHat) : IsRayType hHat := hq.2.2.2.2.2.2.2.1
theorem IsComplementaryQuadruple.nonneg_left (hq : IsComplementaryQuadruple f h fHat hHat)
    (x : Fin d → ZMod p) : 0 ≤ f x := hq.2.2.2.2.2.2.2.2.1 x
theorem IsComplementaryQuadruple.nonneg_right (hq : IsComplementaryQuadruple f h fHat hHat)
    (x : Fin d → ZMod p) : 0 ≤ h x := hq.2.2.2.2.2.2.2.2.2.1 x
theorem IsComplementaryQuadruple.apply_zero_left (hq : IsComplementaryQuadruple f h fHat hHat) :
    f 0 = 1 := hq.2.2.2.2.2.2.2.2.2.2.1
theorem IsComplementaryQuadruple.apply_zero_right (hq : IsComplementaryQuadruple f h fHat hHat) :
    h 0 = 1 := hq.2.2.2.2.2.2.2.2.2.2.2.1
theorem IsComplementaryQuadruple.realConv_eq (hq : IsComplementaryQuadruple f h fHat hHat) :
    AddChar.realConv f h = 1 := hq.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem IsComplementaryQuadruple.support_inter (hq : IsComplementaryQuadruple f h fHat hHat) :
    Function.support f ∩ Function.support h = {0} := hq.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem IsComplementaryQuadruple.nonneg_dft_left (hq : IsComplementaryQuadruple f h fHat hHat)
    (t : Fin d → ZMod p) : 0 ≤ fHat t := hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t
theorem IsComplementaryQuadruple.nonneg_dft_right (hq : IsComplementaryQuadruple f h fHat hHat)
    (t : Fin d → ZMod p) : 0 ≤ hHat t := hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t
theorem IsComplementaryQuadruple.dft_zero_left_pos
    (hq : IsComplementaryQuadruple f h fHat hHat) : 0 < fHat 0 :=
  hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem IsComplementaryQuadruple.dft_zero_mul_eq (hq : IsComplementaryQuadruple f h fHat hHat) :
    fHat 0 * hHat 0 = (p : ℝ) ^ d := hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem IsComplementaryQuadruple.realConv_dft_eq (hq : IsComplementaryQuadruple f h fHat hHat) :
    AddChar.realConv fHat hHat = fun _ ↦ (p : ℝ) ^ d :=
  hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem IsComplementaryQuadruple.support_dft_inter
    (hq : IsComplementaryQuadruple f h fHat hHat) :
    Function.support fHat ∩ Function.support hHat = {0} :=
  hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem IsComplementaryQuadruple.even_left (hq : IsComplementaryQuadruple f h fHat hHat)
    (x : Fin d → ZMod p) : f (-x) = f x := hq.isRayType_left.even x
theorem IsComplementaryQuadruple.even_right (hq : IsComplementaryQuadruple f h fHat hHat)
    (x : Fin d → ZMod p) : h (-x) = h x := hq.isRayType_right.even x

/-- Total-mass identity $\sum_x f(x) = \widehat{f}(0)$. -/
theorem IsComplementaryQuadruple.sum_left_eq (hq : IsComplementaryQuadruple f h fHat hHat) :
    ∑ x : Fin d → ZMod p, f x = fHat 0 := by
  rw [hq.dft_left_eq]; dsimp only
  rw [ZMod.stdAddCharVec_zero, AddChar.realDftRe_apply_zero_char]

/-- Total-mass identity $\sum_x h(x) = \widehat{h}(0)$. -/
theorem IsComplementaryQuadruple.sum_right_eq (hq : IsComplementaryQuadruple f h fHat hHat) :
    ∑ x : Fin d → ZMod p, h x = hHat 0 := by
  rw [hq.dft_right_eq]; dsimp only
  rw [ZMod.stdAddCharVec_zero, AddChar.realDftRe_apply_zero_char]

/-- Value $\widehat{h}(0) = p^d / \widehat{f}(0)$. -/
theorem IsComplementaryQuadruple.dft_zero_right_eq
    (hq : IsComplementaryQuadruple f h fHat hHat) : hHat 0 = (p : ℝ) ^ d / fHat 0 :=
  eq_div_of_mul_eq (ne_of_gt hq.dft_zero_left_pos) (mul_comm (hHat 0) (fHat 0) ▸ hq.dft_zero_mul_eq)

/-- Every complementary 4-tuple restricts on the primal side to a functional pd-tiling $(f, h)$. -/
theorem IsComplementaryQuadruple.isFunctionalPdTiling
    (hq : IsComplementaryQuadruple f h fHat hHat) : AddChar.IsFunctionalPdTiling f h := by
  rw [AddChar.isFunctionalPdTiling_iff]
  refine ⟨hq.nonneg_left, hq.nonneg_right, hq.apply_zero_left, hq.apply_zero_right,
    hq.realConv_eq, fun γ ↦ ?_, fun γ ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := (ZMod.stdAddCharVecEquiv p d).surjective γ
    rw [ZMod.stdAddCharVecEquiv_apply]
    exact ⟨hq.im_realDft_left_eq_zero t,
      by simpa [hq.dft_left_eq, AddChar.realDftRe_apply] using hq.nonneg_dft_left t⟩
  · obtain ⟨t, rfl⟩ := (ZMod.stdAddCharVecEquiv p d).surjective γ
    rw [ZMod.stdAddCharVecEquiv_apply]
    exact ⟨hq.im_realDft_right_eq_zero t,
      by simpa [hq.dft_right_eq, AddChar.realDftRe_apply] using hq.nonneg_dft_right t⟩

/-- Symmetry between left and right pairs in `IsComplementaryQuadruple`. -/
theorem isComplementaryQuadruple_comm :
    IsComplementaryQuadruple f h fHat hHat ↔ IsComplementaryQuadruple h f hHat fHat := by
  have hsymm {a b aHat bHat : (Fin d → ZMod p) → ℝ}
      (hq : IsComplementaryQuadruple a b aHat bHat) :
      IsComplementaryQuadruple b a bHat aHat := by
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (by exact_mod_cast NeZero.pos p) d
    have hb_pos : 0 < bHat 0 := by
      rcases lt_or_eq_of_le (hq.nonneg_dft_right 0) with hpos | heq
      · exact hpos
      · have h0 := hq.dft_zero_mul_eq; rw [← heq, mul_zero] at h0
        exact absurd h0.symm (ne_of_gt hpow_pos)
    refine ⟨hq.dft_right_eq, hq.dft_left_eq, hq.im_realDft_right_eq_zero,
      hq.im_realDft_left_eq_zero, hq.isRayType_right, hq.isRayType_left,
      hq.isRayType_dft_right, hq.isRayType_dft_left, hq.nonneg_right, hq.nonneg_left,
      hq.apply_zero_right, hq.apply_zero_left, ?_, ?_, hq.nonneg_dft_right, hq.nonneg_dft_left,
      hb_pos, ?_, ?_, ?_⟩
    · rw [AddChar.realConv_comm]; exact hq.realConv_eq
    · rw [Set.inter_comm]; exact hq.support_inter
    · rw [mul_comm]; exact hq.dft_zero_mul_eq
    · rw [AddChar.realConv_comm]; exact hq.realConv_dft_eq
    · rw [Set.inter_comm]; exact hq.support_dft_inter
  exact ⟨hsymm, hsymm⟩

/-- Symmetry dot-lemma for `IsComplementaryQuadruple`. -/
theorem IsComplementaryQuadruple.symm (hq : IsComplementaryQuadruple f h fHat hHat) :
    IsComplementaryQuadruple h f hHat fHat :=
  isComplementaryQuadruple_comm.mp hq

end Accessors

/-- Any ray-type functional pd-tiling $(f, h)$ of $(\mathbb{Z}/p\mathbb{Z})^d$ ($p$ prime)
completes to a complementary 4-tuple $(f, h, \widehat{f}, \widehat{h})$. -/
theorem isComplementaryQuadruple_of_isFunctionalPdTiling {p d : ℕ} [Fact p.Prime]
    {f h : (Fin d → ZMod p) → ℝ} (hf : IsRayType f) (hh : IsRayType h)
    (hfh : AddChar.IsFunctionalPdTiling f h) :
    IsComplementaryQuadruple f h
      (fun t ↦ AddChar.realDftRe f (ZMod.stdAddCharVec t))
      (fun t ↦ AddChar.realDftRe h (ZMod.stdAddCharVec t)) := by
  rcases (AddChar.isFunctionalPdTiling_iff f h).mp hfh with
    ⟨hf_nn, hh_nn, hf0, hh0, hconv_eq, hdft_f, hdft_h⟩
  have hcard : (Fintype.card (Fin d → ZMod p) : ℝ) = (p : ℝ) ^ d := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  have hf0_pos : 0 < AddChar.realDftRe f (ZMod.stdAddCharVec 0) := by
    rw [ZMod.stdAddCharVec_zero, AddChar.realDftRe_apply_zero_char]
    have hge : f 0 ≤ ∑ x : Fin d → ZMod p, f x :=
      Finset.single_le_sum (fun x _ ↦ hf_nn x) (Finset.mem_univ 0)
    linarith [hf0]
  have hmul0 :
      AddChar.realDftRe f (ZMod.stdAddCharVec 0) * AddChar.realDftRe h (ZMod.stdAddCharVec 0) =
        (p : ℝ) ^ d := by
    rw [ZMod.stdAddCharVec_zero, AddChar.realDftRe_apply_zero_char,
      AddChar.realDftRe_apply_zero_char, ← AddChar.sum_realConv, hconv_eq]
    simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact hcard
  have hconv_dft : AddChar.realConv (fun t ↦ AddChar.realDftRe f (ZMod.stdAddCharVec t))
      (fun t ↦ AddChar.realDftRe h (ZMod.stdAddCharVec t)) = fun _ ↦ (p : ℝ) ^ d := by
    ext t; rw [AddChar.realConv_apply]
    have hdual := congrFun hfh.realConv_realDftRe_eq_const (ZMod.stdAddCharVec t)
    rw [AddChar.realConv_apply] at hdual
    have heq_sum : ∑ s : Fin d → ZMod p,
        AddChar.realDftRe f (ZMod.stdAddCharVec (t - s)) *
          AddChar.realDftRe h (ZMod.stdAddCharVec s) =
      ∑ γ : AddChar (Fin d → ZMod p) ℂ,
        AddChar.realDftRe f (ZMod.stdAddCharVec t - γ) * AddChar.realDftRe h γ := by
      refine Fintype.sum_equiv (ZMod.stdAddCharVecEquiv p d).toEquiv _ _ fun s ↦ ?_
      dsimp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
      rw [← ZMod.stdAddCharVecEquiv_apply p d t, ← map_sub (ZMod.stdAddCharVecEquiv p d)]
      simp only [ZMod.stdAddCharVecEquiv_apply]
    rw [heq_sum, hdual, hcard]
  have hsupp_dft :
      Function.support (fun t ↦ AddChar.realDftRe f (ZMod.stdAddCharVec t)) ∩
        Function.support (fun t ↦ AddChar.realDftRe h (ZMod.stdAddCharVec t)) = {0} := by
    ext t; simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_singleton_iff]
    refine ⟨fun ⟨hft, hht⟩ ↦ ?_, fun ht0 ↦ ht0 ▸ ?_⟩
    · have hmul_ne : AddChar.realDft f (ZMod.stdAddCharVec t) *
          AddChar.realDft h (ZMod.stdAddCharVec t) ≠ 0 := by
        rw [AddChar.realDft_eq_ofReal_realDftRe_of_even hfh.even_left,
          AddChar.realDft_eq_ofReal_realDftRe_of_even hfh.even_right, ← Complex.ofReal_mul]
        exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hft hht)
      have hconv := congrArg (fun g ↦ AddChar.realDft g (ZMod.stdAddCharVec t)) hconv_eq
      rw [AddChar.realDft_realConv_apply, AddChar.realDft_const_one] at hconv
      by_contra ht0
      have hχ : ZMod.stdAddCharVec t ≠ 0 := by
        intro h0; rw [← ZMod.stdAddCharVec_zero] at h0; exact ht0 (ZMod.stdAddCharVec_injective h0)
      simp only [hχ, ↓reduceIte] at hconv; exact hmul_ne hconv
    · have hpow_ne : (p : ℝ) ^ d ≠ 0 :=
        pow_ne_zero d (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      refine ⟨fun hf_z ↦ ?_, fun hh_z ↦ ?_⟩
      · rw [hf_z, zero_mul] at hmul0; exact hpow_ne hmul0.symm
      · rw [hh_z, mul_zero] at hmul0; exact hpow_ne hmul0.symm
  exact ⟨rfl, rfl,
    fun t ↦ (hdft_f (ZMod.stdAddCharVec t)).1,
    fun t ↦ (hdft_h (ZMod.stdAddCharVec t)).1,
    hf, hh, hf.realDftRe_stdAddCharVec, hh.realDftRe_stdAddCharVec, hf_nn, hh_nn, hf0, hh0,
    hconv_eq, hfh.support_inter,
    fun t ↦ by dsimp only; rw [AddChar.realDftRe_apply]; exact (hdft_f (ZMod.stdAddCharVec t)).2,
    fun t ↦ by dsimp only; rw [AddChar.realDftRe_apply]; exact (hdft_h (ZMod.stdAddCharVec t)).2,
    hf0_pos, hmul0, hconv_dft, hsupp_dft⟩

end ComplementaryQuadruple

section MagicCorollary

/-- Corollary `magic` (for weak pd-tilings): $(\mathrm{aveLeft}_p(A), \mathrm{aveRight}_p(h_1))$
together with their DFTs form a complementary 4-tuple. -/
theorem isComplementaryQuadruple_aveLeft_aveRight {p d : ℕ} [Fact p.Prime]
    {A : Finset (Fin d → ZMod p)} {h₁ : (Fin d → ZMod p) → ℝ} (hA : A.IsWeakPdTiling h₁) :
    IsComplementaryQuadruple (aveLeft p A) (aveRight p h₁)
      (fun t ↦ AddChar.realDftRe (aveLeft p A) (ZMod.stdAddCharVec t))
      (fun t ↦ AddChar.realDftRe (aveRight p h₁) (ZMod.stdAddCharVec t)) :=
  isComplementaryQuadruple_of_isFunctionalPdTiling
    (aveLeft_isRayType A) (aveRight_isRayType h₁)
    (isFunctionalPdTiling_aveLeft_aveRight hA)

/-- Corollary `magic`, part (vii): $\widehat{f}(0) = |A|$ and $\widehat{h}(0) = p^d / |A|$. -/
theorem isComplementaryQuadruple_aveLeft_aveRight_dft_zero {p d : ℕ}
    [Fact p.Prime] {A : Finset (Fin d → ZMod p)} {h₁ : (Fin d → ZMod p) → ℝ}
    (hA : A.IsWeakPdTiling h₁) :
    AddChar.realDftRe (aveLeft p A) (ZMod.stdAddCharVec 0) = (A.card : ℝ) ∧
      AddChar.realDftRe (aveRight p h₁) (ZMod.stdAddCharVec 0) =
        (p : ℝ) ^ d / (A.card : ℝ) := by
  rw [ZMod.stdAddCharVec_zero, realDftRe_aveLeft_zero hA.nonempty,
    realDftRe_aveRight_zero h₁]
  refine ⟨rfl, ?_⟩
  have hmass := hA.card_mul_sum_eq_card
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow] at hmass
  exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hA.nonempty.card_ne_zero)
    (mul_comm _ (A.card : ℝ) ▸ hmass)

/-- Corollary `magic` for translational tilings $A \oplus B = (\mathbb{Z}/p\mathbb{Z})^d$. -/
theorem exists_isComplementaryQuadruple_of_isAddTiling {p d : ℕ} [Fact p.Prime]
    {A B : Finset (Fin d → ZMod p)} (hAB : A.IsAddTiling B) :
    ∃ h fHat hHat : (Fin d → ZMod p) → ℝ,
      IsComplementaryQuadruple (aveLeft p A) h fHat hHat ∧
        fHat 0 = (A.card : ℝ) ∧ hHat 0 = (p : ℝ) ^ d / (A.card : ℝ) := by
  have hw := hAB.isWeakPdTiling
  exact ⟨aveRight p _, _, _, isComplementaryQuadruple_aveLeft_aveRight hw,
    isComplementaryQuadruple_aveLeft_aveRight_dft_zero hw⟩

/-- Corollary `magic` for additive tiles $A \subseteq (\mathbb{Z}/p\mathbb{Z})^d$. -/
theorem exists_isComplementaryQuadruple_of_isAddTile {p d : ℕ} [Fact p.Prime]
    {A : Finset (Fin d → ZMod p)} (hA : A.IsAddTile) :
    ∃ h fHat hHat : (Fin d → ZMod p) → ℝ,
      IsComplementaryQuadruple (aveLeft p A) h fHat hHat ∧
        fHat 0 = (A.card : ℝ) ∧ hHat 0 = (p : ℝ) ^ d / (A.card : ℝ) := by
  obtain ⟨B, hAB⟩ := (Finset.isAddTile_iff A).mp hA
  exact exists_isComplementaryQuadruple_of_isAddTiling hAB

/-- Corollary `magic` for nonempty spectral sets $A \subseteq (\mathbb{Z}/p\mathbb{Z})^d$. -/
theorem exists_isComplementaryQuadruple_of_isSpectral {p d : ℕ} [Fact p.Prime]
    {A : Finset (Fin d → ZMod p)} (hspec : A.IsSpectral) (hA : A.Nonempty) :
    ∃ h fHat hHat : (Fin d → ZMod p) → ℝ,
      IsComplementaryQuadruple (aveLeft p A) h fHat hHat ∧
        fHat 0 = (A.card : ℝ) ∧ hHat 0 = (p : ℝ) ^ d / (A.card : ℝ) := by
  obtain ⟨h₁, hw⟩ :=
    (Finset.isWeakPdTile_iff A).mp (isWeakPdTile_of_isSpectral_of_nonempty hspec hA)
  exact ⟨aveRight p h₁, _, _, isComplementaryQuadruple_aveLeft_aveRight hw,
    isComplementaryQuadruple_aveLeft_aveRight_dft_zero hw⟩

end MagicCorollary

/-! ### Concrete Positive and Negative Witnesses on `Fin 2 → ZMod 3` -/

section ConcreteSection2Witnesses

/-- The 1-dimensional subspace `ZMod.zmodThreeVecLine` as a `Finset (Fin 2 → ZMod 3)`. -/
def zmodThreeVecLineFinset : Finset (Fin 2 → ZMod 3) :=
  {![(0 : ZMod 3), 0], ![1, 1], ![2, 2]}

theorem zmodThreeVecLineFinset_def :
    zmodThreeVecLineFinset = ({![(0 : ZMod 3), 0], ![1, 1], ![2, 2]} : Finset (Fin 2 → ZMod 3)) :=
  by rfl

/-- The coordinate axis line $\{(0, 0), (1, 0), (2, 0)\} \subseteq (\mathbb{Z}/3\mathbb{Z})^2$
forming an additive complement to `zmodThreeVecLineFinset`. -/
def zmodThreeAxisFinset : Finset (Fin 2 → ZMod 3) :=
  {![(0 : ZMod 3), 0], ![1, 0], ![2, 0]}

theorem zmodThreeAxisFinset_def :
    zmodThreeAxisFinset = ({![(0 : ZMod 3), 0], ![1, 0], ![2, 0]} : Finset (Fin 2 → ZMod 3)) :=
  by rfl

private lemma mem_zmodThreeVecLineFinset_iff (x : Fin 2 → ZMod 3) :
    x ∈ zmodThreeVecLineFinset ↔ x 0 = x 1 := by
  rw [zmodThreeVecLineFinset_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> decide, fun heq ↦ ?_⟩
  rcases (by decide : ∀ r : ZMod 3, r = 0 ∨ r = 1 ∨ r = 2) (x 0) with h | h | h
  · left; ext i; fin_cases i <;> simp [h, ← heq]
  · right; left; ext i; fin_cases i <;> simp [h, ← heq]
  · right; right; ext i; fin_cases i <;> simp [h, ← heq]

/-- `zmodThreeVecLineFinset` has the exact same elements as `ZMod.zmodThreeVecLine`. -/
theorem mem_zmodThreeVecLineFinset_iff_mem_zmodThreeVecLine (x : Fin 2 → ZMod 3) :
    x ∈ zmodThreeVecLineFinset ↔ x ∈ ZMod.zmodThreeVecLine := by
  rw [mem_zmodThreeVecLineFinset_iff, ZMod.zmodThreeVecLine_def, Submodule.mem_span_singleton]
  refine ⟨fun h ↦ ⟨x 0, by ext i; fin_cases i <;> simp [h]⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  have h0 : (c • (![(1 : ZMod 3), 1] : Fin 2 → ZMod 3)) 0 = x 0 := congrFun hc 0
  have h1 : (c • (![(1 : ZMod 3), 1] : Fin 2 → ZMod 3)) 1 = x 1 := congrFun hc 1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one] at h0 h1
  exact h0.symm.trans h1

private lemma mem_zmodThreeAxisFinset_iff (y : Fin 2 → ZMod 3) :
    y ∈ zmodThreeAxisFinset ↔ y 1 = 0 := by
  rw [zmodThreeAxisFinset_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> decide, fun heq ↦ ?_⟩
  rcases (by decide : ∀ r : ZMod 3, r = 0 ∨ r = 1 ∨ r = 2) (y 0) with h | h | h
  · left; ext i; fin_cases i <;> simp [h, heq]
  · right; left; ext i; fin_cases i <;> simp [h, heq]
  · right; right; ext i; fin_cases i <;> simp [h, heq]

/-- Positive tiling witness on `Fin 2 → ZMod 3`: `zmodThreeVecLineFinset` tiles
$(\mathbb{Z}/3\mathbb{Z})^2$ with `zmodThreeAxisFinset`. -/
theorem isAddTiling_zmodThreeVecLineFinset :
    zmodThreeVecLineFinset.IsAddTiling zmodThreeAxisFinset := by
  rw [Finset.isAddTiling_iff]; intro g
  let a₀ : Fin 2 → ZMod 3 := ![g 1, g 1]
  let b₀ : Fin 2 → ZMod 3 := ![g 0 - g 1, 0]
  have ha₀ : a₀ ∈ zmodThreeVecLineFinset := (mem_zmodThreeVecLineFinset_iff a₀).mpr rfl
  have hb₀ : b₀ ∈ zmodThreeAxisFinset := (mem_zmodThreeAxisFinset_iff b₀).mpr rfl
  have hsum : a₀ + b₀ = g := by ext i; fin_cases i <;> simp [a₀, b₀]
  refine ⟨(⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩), hsum, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hab ↦ ?_⟩
  have ha_eq : a 0 = a 1 := (mem_zmodThreeVecLineFinset_iff a).mp ha
  have hb_eq : b 1 = 0 := (mem_zmodThreeAxisFinset_iff b).mp hb
  have ha1 : a 1 = g 1 := by simpa [hb_eq] using congrFun hab 1
  have ha_eq_a₀ : a = a₀ := by
    ext i; fin_cases i <;> [simpa [a₀, ha_eq] using ha1; simpa [a₀] using ha1]
  have hb_eq_b₀ : b = b₀ := by
    ext i; fin_cases i
    · have ha0 : a 0 = g 1 := ha_eq.trans ha1
      simpa [b₀] using eq_sub_of_add_eq' (by simpa [ha0] using congrFun hab 0)
    · simpa [b₀] using hb_eq
  exact Prod.ext (Subtype.ext ha_eq_a₀) (Subtype.ext hb_eq_b₀)

/-- Positive nontrivial `IsComplementaryQuadruple` witness on `Fin 2 → ZMod 3` built from
`zmodThreeVecLineFinset`, with non-constant and non-Dirac `f` and `h`. -/
theorem isComplementaryQuadruple_zmodThreeVecLine_witness :
    ∃ h fHat hHat : (Fin 2 → ZMod 3) → ℝ,
      IsComplementaryQuadruple (aveLeft 3 zmodThreeVecLineFinset) h fHat hHat ∧
        fHat 0 = 3 ∧ hHat 0 = 3 ∧
        aveLeft 3 zmodThreeVecLineFinset ![0, 0] = 1 ∧
        aveLeft 3 zmodThreeVecLineFinset ![1, 1] ≠ 0 ∧
        aveLeft 3 zmodThreeVecLineFinset ![1, 0] = 0 ∧
        h ![0, 0] = 1 ∧ h ![1, 1] = 0 := by
  have hw := isAddTiling_zmodThreeVecLineFinset.isWeakPdTiling
  let h := aveRight 3
    ((zmodThreeAxisFinset.card : ℝ)⁻¹ • AddChar.realConv
      (Set.indicator (zmodThreeAxisFinset : Set (Fin 2 → ZMod 3)) 1)
      (fun x ↦ Set.indicator (zmodThreeAxisFinset : Set (Fin 2 → ZMod 3)) 1 (-x)))
  have hq := isComplementaryQuadruple_aveLeft_aveRight hw
  have hdft0 := isComplementaryQuadruple_aveLeft_aveRight_dft_zero hw
  have hcard : zmodThreeVecLineFinset.card = 3 := by decide
  rw [hcard] at hdft0
  have hf_11_mem : (![(1 : ZMod 3), 1] : Fin 2 → ZMod 3) ∈
      (zmodThreeVecLineFinset : Set (Fin 2 → ZMod 3)) -
        (zmodThreeVecLineFinset : Set (Fin 2 → ZMod 3)) :=
    Set.mem_sub.mpr ⟨![1, 1], by simp [zmodThreeVecLineFinset_def], ![0, 0],
      by simp [zmodThreeVecLineFinset_def], by simp⟩
  have hf_11_supp : (![(1 : ZMod 3), 1] : Fin 2 → ZMod 3) ∈
      Function.support (aveLeft 3 zmodThreeVecLineFinset) :=
    sub_subset_support_aveLeft zmodThreeVecLineFinset hf_11_mem
  have hf_11_ne : aveLeft 3 zmodThreeVecLineFinset ![1, 1] ≠ 0 := by
    simpa [Function.mem_support] using hf_11_supp
  have hf_10_zero : aveLeft 3 zmodThreeVecLineFinset ![1, 0] = 0 := by
    rw [aveLeft_apply]
    have hterm : ∀ k ∈ Finset.univ.filter (fun k : ZMod 3 ↦ k ≠ 0),
        (zmodThreeVecLineFinset.card : ℝ)⁻¹ * AddChar.realConv
          (Set.indicator ((zmodThreeVecLineFinset.image (k • ·) :
            Finset (Fin 2 → ZMod 3)) : Set (Fin 2 → ZMod 3)) 1)
          (fun y ↦ Set.indicator ((zmodThreeVecLineFinset.image (k • ·) :
            Finset (Fin 2 → ZMod 3)) : Set (Fin 2 → ZMod 3)) 1 (-y))
          (![(1 : ZMod 3), 0] : Fin 2 → ZMod 3) = 0 := fun k hk ↦ by
      have hk0 : k ≠ 0 := (Finset.mem_filter.mp hk).2
      have himg : zmodThreeVecLineFinset.image (k • ·) = zmodThreeVecLineFinset := by
        ext x; rw [Finset.mem_image, mem_zmodThreeVecLineFinset_iff]
        refine ⟨fun ⟨a, ha, hx⟩ ↦ ?_, fun hx ↦ ⟨k⁻¹ • x, (mem_zmodThreeVecLineFinset_iff _).mpr
          (by simp [hx]), by simp [smul_smul, mul_inv_cancel₀ hk0]⟩⟩
        rw [← hx]; simp [(mem_zmodThreeVecLineFinset_iff a).mp ha]
      rw [himg, AddChar.realConv_indicator_left]
      have hzero : ∑ a ∈ zmodThreeVecLineFinset,
          Set.indicator (zmodThreeVecLineFinset : Set (Fin 2 → ZMod 3)) (1 : (Fin 2 → ZMod 3) → ℝ)
            (-(![(1 : ZMod 3), 0] - a)) = 0 := Finset.sum_eq_zero fun a ha ↦ by
        have ha' : a 0 = a 1 := (mem_zmodThreeVecLineFinset_iff a).mp ha
        have hnot : -(![(1 : ZMod 3), 0] - a) ∉
            (zmodThreeVecLineFinset : Set (Fin 2 → ZMod 3)) := by
          rw [Finset.mem_coe, mem_zmodThreeVecLineFinset_iff]
          intro heq
          rw [show (-(![(1 : ZMod 3), 0] - a)) 0 = -(1 - a 0) from rfl,
            show (-(![(1 : ZMod 3), 0] - a)) 1 = -(0 - a 1) from rfl] at heq
          rw [ha'] at heq
          have h10 : (1 : ZMod 3) = 0 := by linear_combination -heq
          exact absurd h10 (by decide)
        exact Set.indicator_of_notMem hnot _
      rw [hzero, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const_zero, mul_zero]
  have hh_11_zero : h ![1, 1] = 0 := by
    by_contra hnz
    have hmem : (![(1 : ZMod 3), 1] : Fin 2 → ZMod 3) ∈
        Function.support (aveLeft 3 zmodThreeVecLineFinset) ∩ Function.support h :=
      ⟨hf_11_supp, hnz⟩
    rw [hq.support_inter, Set.mem_singleton_iff] at hmem
    exact absurd hmem (by decide)
  have hz0 : (![(0 : ZMod 3), 0] : Fin 2 → ZMod 3) = 0 := by decide
  refine ⟨h, _, _, hq, hdft0.1, by rw [hdft0.2]; norm_num, ?_, hf_11_ne, hf_10_zero, ?_,
    hh_11_zero⟩
  · rw [hz0]; exact hq.apply_zero_left
  · rw [hz0]; exact hq.apply_zero_right

/-- Negative ray-type witness on `Fin 2 → ZMod 3`: the indicator of `ZMod.zmodThreeZeroLineSet` is
not ray-type because $(1, 0)$ lies in the set while $2 \cdot (1, 0) = (2, 0)$ does not. -/
theorem not_isRayType_zmodThreeZeroLineSet_indicator :
    ¬ IsRayType
      (Set.indicator (ZMod.zmodThreeZeroLineSet : Set (Fin 2 → ZMod 3))
        (1 : (Fin 2 → ZMod 3) → ℝ)) := by
  intro hray
  have h2 := hray (2 : ZMod 3) (by decide) ![1, 0]
  have h10 : (![(1 : ZMod 3), 0] : Fin 2 → ZMod 3) ∈
      (ZMod.zmodThreeZeroLineSet : Set (Fin 2 → ZMod 3)) := by
    rw [Finset.mem_coe, ZMod.zmodThreeZeroLineSet_def]; simp
  have h20 : (2 : ZMod 3) • (![(1 : ZMod 3), 0] : Fin 2 → ZMod 3) ∉
      (ZMod.zmodThreeZeroLineSet : Set (Fin 2 → ZMod 3)) := by
    rw [Finset.mem_coe, ZMod.zmodThreeZeroLineSet_def]; decide
  rw [Set.indicator_of_mem h10, Set.indicator_of_notMem h20, Pi.one_apply] at h2
  exact zero_ne_one h2

/-- Negative complementary-4-tuple witness on `Fin 2 → ZMod 3`: `aveLeft 3 ∅` cannot be
extended to a complementary 4-tuple (sharpness of `A.Nonempty`). -/
theorem not_exists_isComplementaryQuadruple_empty :
    ¬ ∃ h fHat hHat : (Fin 2 → ZMod 3) → ℝ,
      IsComplementaryQuadruple (aveLeft 3 (∅ : Finset (Fin 2 → ZMod 3))) h fHat hHat := by
  rintro ⟨h, fHat, hHat, hq⟩
  have h0 := hq.apply_zero_left
  simp [aveLeft_apply] at h0

end ConcreteSection2Witnesses

end Papers.arxiv_2212_05513
