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

public import PaperLib.Algebra.Order.FreeLineAction
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Topology.Order.DenselyOrdered

/-!
# Affine Line Actions, Cauchy Linearity, and Hölder Semi-Conjugacy

This module formalizes the homeomorphism-action lemmas of Section 4 of Ye and Zhao
(`arXiv:2202.04911`): the obstruction to effective actions of the affine group
$\mathbb{R}_{>0} \ltimes \mathbb{R}$ on $\mathbb{R}$ with translations, Cauchy linearity,
Hölder semi-conjugacy, and $\mathbb{R}$-linearity under continuous dilation conjugation, under
standard Lean axioms.

## Main declarations

- `homeo_add_strictMono`, `conjHomeo`, `restrictHomeo`, `restrictToReal`: shared homeomorphism
  conjugation and restriction helpers.
- `affAction`, `lemma_4_1_strong`, `lemma_4_1`, `lemma_4_1_generators`: obstruction for effective
  actions of $\mathbb{R}_{>0} \ltimes \mathbb{R}$ with $A_t$ acting as translations.
- `lemma_4_5`, `lemma_4_6`, `corollary_4_7_of_semiconj`, `corollary_4_7`: Cauchy linearity,
  Hölder semi-conjugacy, and $\mathbb{R}$-linearity of the Hölder homomorphism.

## Source correspondence

- `main.tex` (Section 4):
  - `\label{lema2}`: `lemma_4_1_strong`, `lemma_4_1`, `lemma_4_1_generators`.
  - `\label{cont}`: `lemma_4_5`.
  - `\label{holder}`: `lemma_4_6`.
  - `\label{cor}`: `corollary_4_7_of_semiconj`, `corollary_4_7`.

-/

@[expose] public section

open Filter Function Set Topology

namespace Papers.arxiv_2202_04911

/-! ### Homeomorphism, Open-Component, and Frontier Helpers -/

section Helpers

private lemma mem_of_eq {x : ℝ} {I J : Set ℝ} (h : I = J) (hx : x ∈ I) : x ∈ J := h ▸ hx

private lemma strictMono_sq (f : ℝ ≃ₜ ℝ) : StrictMono ⇑(f ^ 2) := by
  rcases f.continuous.strictMono_of_inj f.injective with h | h <;>
    exact fun a b hab ↦ by simpa [sq, Homeomorph.mul_apply] using h (h hab)

/-- A strictly monotone self-homeomorphism of `ℝ` fixes `x` iff its square fixes `x`. -/
theorem fix_sq_iff_of_strictMono {f : ℝ ≃ₜ ℝ} (hf : StrictMono f) (x : ℝ) :
    (f ^ 2) x = x ↔ f x = x := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [sq, Homeomorph.mul_apply, h]⟩
  rw [sq, Homeomorph.mul_apply] at h
  rcases lt_trichotomy (f x) x with hlt | heq | hgt
  · exfalso; linarith [hf hlt]
  · exact heq
  · exfalso; linarith [hf hgt]

/-- A homomorphism from `(ℝ, +)` into `ℝ ≃ₜ ℝ` sends `0` to `1`. -/
theorem homeo_add_zero {B : ℝ → (ℝ ≃ₜ ℝ)} (hB : ∀ s₁ s₂, B s₁ * B s₂ = B (s₁ + s₂)) :
    B 0 = 1 := mul_left_cancel (by have h := hB 0 0; rw [add_zero] at h; rw [h, mul_one])

/-- A homomorphism from `(ℝ, +)` into `ℝ ≃ₜ ℝ` sends `-s` to `(B s)⁻¹`. -/
theorem homeo_add_neg {B : ℝ → (ℝ ≃ₜ ℝ)} (hB : ∀ s₁ s₂, B s₁ * B s₂ = B (s₁ + s₂))
    (s : ℝ) : B (-s) = (B s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [hB, neg_add_cancel, homeo_add_zero hB])

/-- Every element in the image of a homomorphism from `(ℝ, +)` into `ℝ ≃ₜ ℝ` is
strictly monotone. -/
theorem homeo_add_strictMono {B : ℝ → (ℝ ≃ₜ ℝ)}
    (hB : ∀ s₁ s₂, B s₁ * B s₂ = B (s₁ + s₂)) (s : ℝ) : StrictMono (B s) := by
  rw [show B s = B (s / 2) ^ 2 by rw [sq, hB, add_halves]]; exact strictMono_sq (B (s / 2))

/-- A homomorphism from `(ℝ_{>0}, *)` into `ℝ ≃ₜ ℝ` sends `1` to `1`. -/
theorem homeo_pos_one {A : {t : ℝ // 0 < t} → (ℝ ≃ₜ ℝ)}
    (hA : ∀ t₁ t₂, A t₁ * A t₂ = A ⟨t₁.1 * t₂.1, mul_pos t₁.2 t₂.2⟩) :
    A ⟨1, zero_lt_one⟩ = 1 := by
  have h := hA ⟨1, zero_lt_one⟩ ⟨1, zero_lt_one⟩
  rw [show (⟨(1 : ℝ) * 1, mul_pos zero_lt_one zero_lt_one⟩ : {t : ℝ // 0 < t}) =
    ⟨1, zero_lt_one⟩ from Subtype.ext (mul_one 1)] at h
  exact mul_left_cancel (by rw [h, mul_one])

/-- Every element in the image of a homomorphism from `(ℝ_{>0}, *)` into `ℝ ≃ₜ ℝ` is
strictly monotone. -/
theorem homeo_pos_strictMono {A : {t : ℝ // 0 < t} → (ℝ ≃ₜ ℝ)}
    (hA : ∀ t₁ t₂, A t₁ * A t₂ = A ⟨t₁.1 * t₂.1, mul_pos t₁.2 t₂.2⟩)
    (t : {t : ℝ // 0 < t}) : StrictMono (A t) := by
  let r : {t : ℝ // 0 < t} := ⟨Real.sqrt t.1, Real.sqrt_pos.mpr t.2⟩
  rw [show A t = A r ^ 2 by
    rw [sq, hA]; congr 1; exact Subtype.ext (Real.mul_self_sqrt t.2.le).symm]
  exact strictMono_sq (A r)

/-- Conjugation `h * f * h⁻¹` in `ℝ ≃ₜ ℝ`. -/
def conjHomeo (h f : ℝ ≃ₜ ℝ) : ℝ ≃ₜ ℝ := h * f * h⁻¹

/-- Definitional unfolding of `conjHomeo`. -/
theorem conjHomeo_def (h f : ℝ ≃ₜ ℝ) : conjHomeo h f = h * f * h⁻¹ := rfl

/-- Pointwise evaluation of `conjHomeo`. -/
theorem conjHomeo_apply (h f : ℝ ≃ₜ ℝ) (x : ℝ) : conjHomeo h f x = h (f (h.symm x)) := rfl

/-- Conjugation `conjHomeo` respects multiplication. -/
theorem conjHomeo_mul (h f g : ℝ ≃ₜ ℝ) :
    conjHomeo h (f * g) = conjHomeo h f * conjHomeo h g := by dsimp only [conjHomeo]; group

/-- Restriction of a self-homeomorphism of `ℝ` to an invariant subset `I`. -/
def restrictHomeo (f : ℝ ≃ₜ ℝ) (I : Set ℝ) (himg : f '' I = I) : I ≃ₜ I where
  toFun x := ⟨f x.1, by have hx := mem_image_of_mem f x.2; rwa [himg] at hx⟩
  invFun y := ⟨f.symm y.1, by
    have hy : y.1 ∈ f '' I := by rw [himg]; exact y.2
    obtain ⟨x, hx, hxy⟩ := hy; simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.1)
  right_inv y := Subtype.ext (f.apply_symm_apply y.1)
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (f.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Pointwise evaluation of `restrictHomeo`. -/
@[simp]
theorem restrictHomeo_apply (f : ℝ ≃ₜ ℝ) (I : Set ℝ) (himg : f '' I = I) (x : I) :
    (restrictHomeo f I himg x : ℝ) = f x.1 := rfl

/-- Pullback of an invariant-subset homeomorphism to `ℝ` via `e : ℝ ≃ₜ I`. -/
def restrictToReal {I : Set ℝ} (e : ℝ ≃ₜ I) (f : ℝ ≃ₜ ℝ) (himg : f '' I = I) :
    ℝ ≃ₜ ℝ :=
  e.trans ((restrictHomeo f I himg).trans e.symm)

/-- Evaluation of `restrictToReal` conjugated by `e`. -/
theorem val_e_restrictToReal {I : Set ℝ} (e : ℝ ≃ₜ I) (f : ℝ ≃ₜ ℝ) (himg : f '' I = I)
    (y : ℝ) : (e (restrictToReal e f himg y)).1 = f (e y).1 := by
  simp [restrictToReal, restrictHomeo]

/-- Inverse evaluation of `restrictToReal` conjugated by `e`. -/
theorem val_e_restrictToReal_symm {I : Set ℝ} (e : ℝ ≃ₜ I) (f : ℝ ≃ₜ ℝ)
    (himg : f '' I = I) (y : ℝ) : (e ((restrictToReal e f himg)⁻¹ y)).1 = f⁻¹ (e y).1 := by
  change (e ((restrictToReal e f himg).symm y)).1 = f.symm (e y).1
  simp [restrictToReal, restrictHomeo]

/-- A connected component of `U` containing `x₀ ∈ U` is connected. -/
theorem isConnected_connectedComponentIn {U : Set ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ U) :
    IsConnected (connectedComponentIn U x₀) :=
  ⟨⟨x₀, mem_connectedComponentIn hx₀⟩, isPreconnected_connectedComponentIn⟩

private lemma frontier_sub_compl_of_connectedComponentIn {U : Set ℝ} (hU : IsOpen U)
    {x₀ : ℝ} (hx₀ : x₀ ∈ U) : ∀ z ∈ frontier (connectedComponentIn U x₀), z ∉ U := by
  intro z hz hzU; rw [frontier, hU.connectedComponentIn.interior_eq] at hz
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hzU
  obtain ⟨y, hy_C, hy_ball⟩ := Metric.mem_closure_iff.mp hz.1 ε hε
  have hconn : IsConnected (connectedComponentIn U x₀ ∪ Metric.ball z ε) :=
    ⟨⟨x₀, Or.inl (mem_connectedComponentIn hx₀)⟩, isPreconnected_connectedComponentIn.union'
      ⟨y, hy_C, Metric.mem_ball'.mpr hy_ball⟩ (convex_ball z ε).isPreconnected⟩
  exact hz.2 (hconn.isPreconnected.subset_connectedComponentIn
    (Or.inl (mem_connectedComponentIn hx₀)) (union_subset (connectedComponentIn_subset U x₀) hball)
    (Or.inr (Metric.mem_ball_self hε)))

/-- A connected set meeting an open set `I` without meeting `frontier I` lies in `I`. -/
theorem subset_of_frontier_disjoint {I J : Set ℝ} (hIo : IsOpen I) (hJc : IsConnected J)
    (hint : (I ∩ J).Nonempty) (hfr : frontier I ∩ J = ∅) : J ⊆ I := by
  have hsub : J ⊆ I ∪ (closure I)ᶜ := fun y hy ↦ by
    by_cases hy_cl : y ∈ closure I
    · left; by_contra hyI; exact Set.notMem_empty y (hfr ▸ ⟨⟨hy_cl, by rwa [hIo.interior_eq]⟩, hy⟩)
    · exact Or.inr hy_cl
  have huv : J ∩ (I ∩ (closure I)ᶜ) = ∅ := by
    ext y; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
    exact fun _ hyI hcl ↦ hcl (subset_closure hyI)
  rcases (isPreconnected_iff_subset_of_disjoint.mp hJc.isPreconnected)
      I (closure I)ᶜ hIo isClosed_closure.isOpen_compl hsub huv with hJI | hJc_sub
  · exact hJI
  · obtain ⟨w, hwI, hwJ⟩ := hint; exact absurd (subset_closure hwI) (hJc_sub hwJ)

/-- Distinct intersecting open connected sets in `ℝ` have one meeting the frontier of the other. -/
theorem frontier_nonempty_of_ne_of_not_disjoint {I J : Set ℝ}
    (hIo : IsOpen I) (hIc : IsConnected I) (hJo : IsOpen J) (hJc : IsConnected J)
    (hne : I ≠ J) (hint : (I ∩ J).Nonempty) :
    (frontier I ∩ J).Nonempty ∨ (frontier J ∩ I).Nonempty := by
  by_contra hnone; rw [not_or] at hnone
  exact hne (Subset.antisymm
    (subset_of_frontier_disjoint hJo hIc ⟨hint.some, hint.some_mem.2, hint.some_mem.1⟩
      (not_nonempty_iff_eq_empty.mp hnone.2))
    (subset_of_frontier_disjoint hIo hJc hint (not_nonempty_iff_eq_empty.mp hnone.1)))

/-- A strictly monotone self-homeomorphism preserving an open connected set fixes its frontier. -/
theorem strictMono_fix_frontier_of_image_eq {I : Set ℝ}
    (hIo : IsOpen I) (hIc : IsConnected I) {f : ℝ ≃ₜ ℝ} (hf : StrictMono f)
    (himg : f '' I = I) : ∀ z ∈ frontier I, f z = z := by
  have hfr : f '' frontier I = frontier I := by rw [f.image_frontier I, himg]
  rcases Real.eq_univ_or_Ioi_or_Iio_or_Ioo_of_isOpen_isConnected hIo hIc with
    rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨a, b, hab, rfl⟩
  · simp
  · rw [frontier_Ioi] at hfr ⊢; intro z hz; rw [mem_singleton_iff.mp hz]
    exact mem_singleton_iff.mp (hfr ▸ mem_image_of_mem f (mem_singleton a))
  · rw [frontier_Iio] at hfr ⊢; intro z hz; rw [mem_singleton_iff.mp hz]
    exact mem_singleton_iff.mp (hfr ▸ mem_image_of_mem f (mem_singleton b))
  · rw [frontier_Ioo hab] at hfr ⊢
    have hfa_mem : f a = a ∨ f a = b := by
      have hm := mem_image_of_mem f (mem_insert a {b}); rw [hfr] at hm; simpa using hm
    have hfb_mem : f b = a ∨ f b = b := by
      have hm := mem_image_of_mem f (mem_insert_of_mem a (mem_singleton b))
      rw [hfr] at hm; simpa using hm
    have hfab := hf hab
    have hfa := hfa_mem.resolve_right fun _ ↦ by rcases hfb_mem with _ | _ <;> linarith
    have hfb := hfb_mem.resolve_left fun _ ↦ by linarith
    intro z hz; rcases hz with rfl | rfl <;> assumption

/-- A strictly monotone homeomorphism fixing `Uᶜ` preserves every connected component of `U`. -/
theorem strictMono_image_eq_of_fix_compl {U : Set ℝ} (hU : IsOpen U) {x₀ : ℝ}
    (hx₀ : x₀ ∈ U) {f : ℝ ≃ₜ ℝ} (hf : StrictMono f) (hfix : ∀ z ∉ U, f z = z) :
    f '' connectedComponentIn U x₀ = connectedComponentIn U x₀ := by
  have hIo : IsOpen (connectedComponentIn U x₀) := hU.connectedComponentIn
  have hIc := isConnected_connectedComponentIn hx₀
  have hfr := frontier_sub_compl_of_connectedComponentIn hU hx₀
  have hmaps : ∀ {g : ℝ ≃ₜ ℝ}, StrictMono g →
      (∀ z ∈ frontier (connectedComponentIn U x₀), g z = z) →
      ∀ x ∈ connectedComponentIn U x₀, g x ∈ connectedComponentIn U x₀ := fun {g} hg hgfr ↦ by
    rcases Real.eq_univ_or_Ioi_or_Iio_or_Ioo_of_isOpen_isConnected hIo hIc with
      hI | ⟨a, hI⟩ | ⟨b, hI⟩ | ⟨a, b, hab, hI⟩
    · intro x _; rw [hI]; trivial
    · have ha := hgfr a (by rw [hI, frontier_Ioi]; rfl)
      intro x hx; rw [hI] at hx ⊢; change a < g x; rw [← ha]; exact hg hx
    · have hb := hgfr b (by rw [hI, frontier_Iio]; rfl)
      intro x hx; rw [hI] at hx ⊢; change g x < b; rw [← hb]; exact hg hx
    · have ha := hgfr a (by rw [hI, frontier_Ioo hab]; exact Or.inl rfl)
      have hb := hgfr b (by rw [hI, frontier_Ioo hab]; exact Or.inr rfl)
      intro x hx; rw [hI] at hx ⊢; exact ⟨by rw [← ha]; exact hg hx.1, by rw [← hb]; exact hg hx.2⟩
  have hfinv_strict : StrictMono f.symm := fun a b hab ↦ by
    by_contra hle; have := hf.monotone (not_lt.mp hle)
    rw [f.apply_symm_apply, f.apply_symm_apply] at this; exact hab.not_ge this
  have hfinv_map := hmaps hfinv_strict fun z hz ↦
    f.injective (by rw [f.apply_symm_apply, hfix z (hfr z hz)])
  exact Subset.antisymm
    (image_subset_iff.mpr fun x hx ↦ hmaps hf (fun z hz ↦ hfix z (hfr z hz)) x hx)
    fun y hy ↦ ⟨f.symm y, hfinv_map y hy, f.apply_symm_apply y⟩

/-- Every frontier point of an open connected set `I ⊆ ℝ` is an end limit of `f : ℝ ≃ₜ I`. -/
theorem tendsto_frontier_of_homeomorph_open_connected {I : Set ℝ}
    (hIo : IsOpen I) (hIc : IsConnected I) (f : ℝ ≃ₜ I) {z : ℝ} (hz : z ∈ frontier I) :
    Tendsto (fun t : ℝ ↦ (f t : ℝ)) atTop (𝓝 z) ∨
      Tendsto (fun t : ℝ ↦ (f t : ℝ)) atBot (𝓝 z) := by
  let g : ℝ → ℝ := fun t ↦ (f t : ℝ)
  have hmo := (continuous_subtype_val.comp f.continuous).strictMono_of_inj
    (Subtype.val_injective.comp f.injective)
  have hsurj : ∀ y ∈ I, ∃ t : ℝ, g t = y := fun y hy ↦
    ⟨f.symm ⟨y, hy⟩, congrArg Subtype.val (f.apply_symm_apply ⟨y, hy⟩)⟩
  have hinf_t : ∀ {a : ℝ}, (∀ t, a < g t) → (∀ ε > 0, ∃ t, g t < a + ε) →
      Tendsto g atTop (𝓝 a) ∨ Tendsto g atBot (𝓝 a) := fun {a} hlt hreach ↦ by
    have hbdd : BddBelow (range g) := ⟨a, by rintro _ ⟨s, rfl⟩; exact (hlt s).le⟩
    have hinf : (⨅ t : ℝ, g t) = a := le_antisymm
      (le_of_forall_pos_lt_add fun ε hε ↦ let ⟨t, ht⟩ := hreach ε hε; (ciInf_le hbdd t).trans_lt ht)
      (le_ciInf fun t ↦ (hlt t).le)
    rcases hmo with hsm | hsa
    · exact Or.inr (hinf ▸ tendsto_atBot_ciInf hsm.monotone hbdd)
    · exact Or.inl (hinf ▸ tendsto_atTop_ciInf hsa.antitone hbdd)
  have hsup_t : ∀ {b : ℝ}, (∀ t, g t < b) → (∀ ε > 0, ∃ t, b - ε < g t) →
      Tendsto g atTop (𝓝 b) ∨ Tendsto g atBot (𝓝 b) := fun {b} hlt hreach ↦ by
    have hbdd : BddAbove (range g) := ⟨b, by rintro _ ⟨s, rfl⟩; exact (hlt s).le⟩
    have hsup : (⨆ t : ℝ, g t) = b := le_antisymm (ciSup_le fun t ↦ (hlt t).le)
      (le_of_forall_pos_lt_add fun ε hε ↦ let ⟨t, ht⟩ := hreach ε hε; by linarith [le_ciSup hbdd t])
    rcases hmo with hsm | hsa
    · exact Or.inl (hsup ▸ tendsto_atTop_ciSup hsm.monotone hbdd)
    · exact Or.inr (hsup ▸ tendsto_atBot_ciSup hsa.antitone hbdd)
  rcases Real.eq_univ_or_Ioi_or_Iio_or_Ioo_of_isOpen_isConnected hIo hIc with
    hI | ⟨a, hI⟩ | ⟨b, hI⟩ | ⟨a, b, hab, hI⟩
  · simp [hI] at hz
  · rw [hI, frontier_Ioi, mem_singleton_iff] at hz; rw [hz]
    exact hinf_t (fun t ↦ mem_of_eq hI (f t).2) fun ε hε ↦
      let ⟨t, ht⟩ := hsurj (a + ε / 2) (mem_of_eq hI.symm (by change a < a + ε / 2; linarith))
      ⟨t, by linarith⟩
  · rw [hI, frontier_Iio, mem_singleton_iff] at hz; rw [hz]
    exact hsup_t (fun t ↦ mem_of_eq hI (f t).2) fun ε hε ↦
      let ⟨t, ht⟩ := hsurj (b - ε / 2) (mem_of_eq hI.symm (by change b - ε / 2 < b; linarith))
      ⟨t, by linarith⟩
  · rw [hI, frontier_Ioo hab, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with hza | hzb
    · rw [hza]; exact hinf_t (fun t ↦ (mem_of_eq hI (f t).2).1) fun ε hε ↦ by
        set δ := min (ε / 2) ((b - a) / 2)
        have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))
        obtain ⟨t, ht⟩ := hsurj (a + δ)
          (mem_of_eq hI.symm ⟨by linarith, by linarith [min_le_right (ε / 2) ((b - a) / 2)]⟩)
        exact ⟨t, by linarith [min_le_left (ε / 2) ((b - a) / 2)]⟩
    · rw [hzb]; exact hsup_t (fun t ↦ (mem_of_eq hI (f t).2).2) fun ε hε ↦ by
        set δ := min (ε / 2) ((b - a) / 2)
        have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))
        obtain ⟨t, ht⟩ := hsurj (b - δ)
          (mem_of_eq hI.symm ⟨by linarith [min_le_right (ε / 2) ((b - a) / 2)], by linarith⟩)
        exact ⟨t, by linarith [min_le_left (ε / 2) ((b - a) / 2)]⟩

end Helpers

/-! ### Affine Group Obstruction -/

section AffineGroup

/-- The dilation action `{t : ℝ // 0 < t} →* MulAut (Multiplicative ℝ)` sending `t` to
multiplication by `t.1` on `ℝ`. -/
noncomputable def affAction : {t : ℝ // 0 < t} →* MulAut (Multiplicative ℝ) where
  toFun t :=
    { toFun := fun x ↦ Multiplicative.ofAdd (t.1 * Multiplicative.toAdd x)
      invFun := fun x ↦ Multiplicative.ofAdd (t.1⁻¹ * Multiplicative.toAdd x)
      left_inv := fun x ↦ Multiplicative.toAdd.injective (by simp [inv_mul_cancel_left₀ t.2.ne'])
      right_inv := fun x ↦ Multiplicative.toAdd.injective (by simp [mul_inv_cancel_left₀ t.2.ne'])
      map_mul' := fun x y ↦ Multiplicative.toAdd.injective (by simp [mul_add]) }
  map_one' := by ext x; simp
  map_mul' t₁ t₂ := by
    ext x; change Multiplicative.ofAdd ((t₁.1 * t₂.1) * Multiplicative.toAdd x) =
      Multiplicative.ofAdd (t₁.1 * (t₂.1 * Multiplicative.toAdd x)); rw [mul_assoc]

/-- Definitional unfolding of `affAction`. -/
theorem affAction_def (t : {t : ℝ // 0 < t}) :
    affAction t =
      { toFun := fun x ↦ Multiplicative.ofAdd (t.1 * Multiplicative.toAdd x)
        invFun := fun x ↦ Multiplicative.ofAdd (t.1⁻¹ * Multiplicative.toAdd x)
        left_inv := fun x ↦ Multiplicative.toAdd.injective (by simp [inv_mul_cancel_left₀ t.2.ne'])
        right_inv := fun x ↦ Multiplicative.toAdd.injective (by simp [mul_inv_cancel_left₀ t.2.ne'])
        map_mul' := fun x y ↦ Multiplicative.toAdd.injective (by simp [mul_add]) } := rfl

/-- Pointwise evaluation of `affAction`. -/
@[simp, grind =] theorem affAction_apply (t : {t : ℝ // 0 < t}) (x : Multiplicative ℝ) :
    affAction t x = Multiplicative.ofAdd (t.1 * Multiplicative.toAdd x) := rfl

/-- Strong generator-relation form of the affine-group obstruction: if `A` and `B` satisfy the
affine group
relations on `ℝ` with each `A t` a translation and `A 2 ≠ 1`, then every `B s` is trivial. -/
theorem lemma_4_1_strong (A : {t : ℝ // 0 < t} → (ℝ ≃ₜ ℝ)) (B : ℝ → (ℝ ≃ₜ ℝ))
    (hconj : ∀ t s, A t * B s * (A t)⁻¹ = B (t.1 * s))
    (hBmul : ∀ s₁ s₂, B s₁ * B s₂ = B (s₁ + s₂))
    (hAmul : ∀ t₁ t₂, A t₁ * A t₂ = A ⟨t₁.1 * t₂.1, mul_pos t₁.2 t₂.2⟩)
    (hAtrans : ∀ t, ∃ d : ℝ, ∀ x : ℝ, A t x = x + d)
    (hA2 : A ⟨2, by norm_num⟩ ≠ 1) : ∀ s : ℝ, B s = 1 := by
  have hB0 := homeo_add_zero hBmul; have hBneg := homeo_add_neg hBmul
  have hB_strict := homeo_add_strictMono hBmul; have hA1 := homeo_pos_one hAmul
  let d : {t : ℝ // 0 < t} → ℝ := fun t ↦ A t 0
  have hd_eq : ∀ (t : {t : ℝ // 0 < t}) (x : ℝ), A t x = x + d t := fun t x ↦ by
    obtain ⟨c, hc⟩ := hAtrans t; have hc0 : d t = c := by change A t 0 = c; rw [hc 0, zero_add]
    rw [hc0, hc x]
  have hd_mul : ∀ t₁ t₂ : {t : ℝ // 0 < t},
      d ⟨t₁.1 * t₂.1, mul_pos t₁.2 t₂.2⟩ = d t₁ + d t₂ := fun t₁ t₂ ↦ by
    change A ⟨t₁.1 * t₂.1, mul_pos t₁.2 t₂.2⟩ 0 = A t₁ 0 + A t₂ 0
    rw [← hAmul t₁ t₂, Homeomorph.mul_apply, hd_eq t₁, add_comm]
  have hd_one : d ⟨1, zero_lt_one⟩ = 0 := by change A ⟨1, zero_lt_one⟩ 0 = 0; rw [hA1]; rfl
  have hd_inv : ∀ t : {t : ℝ // 0 < t}, d ⟨t.1⁻¹, inv_pos.mpr t.2⟩ = -d t := fun t ↦ by
    have h := hd_mul t ⟨t.1⁻¹, inv_pos.mpr t.2⟩
    rw [show (⟨t.1 * t.1⁻¹, mul_pos t.2 (inv_pos.mpr t.2)⟩ : {t : ℝ // 0 < t}) =
      ⟨1, zero_lt_one⟩ from Subtype.ext (mul_inv_cancel₀ t.2.ne'), hd_one] at h; linarith
  have hd_rpow_nat : ∀ (t : {t : ℝ // 0 < t}) (n : ℕ),
      d ⟨t.1 ^ (n : ℝ), Real.rpow_pos_of_pos t.2 _⟩ = (n : ℝ) * d t := fun t n ↦ by
    induction n with
    | zero =>
      rw [show (⟨t.1 ^ ((0 : ℕ) : ℝ), Real.rpow_pos_of_pos t.2 _⟩ : {t : ℝ // 0 < t}) =
        ⟨1, zero_lt_one⟩ from Subtype.ext (by simp), hd_one]; simp
    | succ k ih =>
      have hk_pos := Real.rpow_pos_of_pos t.2 (k : ℝ)
      have hp : t.1 ^ (((k + 1 : ℕ) : ℝ)) = t.1 ^ (k : ℝ) * t.1 := by
        rw [Nat.cast_succ, Real.rpow_add t.2, Real.rpow_one]
      rw [show (⟨t.1 ^ (((k + 1 : ℕ) : ℝ)), Real.rpow_pos_of_pos t.2 _⟩ : {t : ℝ // 0 < t}) =
        ⟨t.1 ^ (k : ℝ) * t.1, mul_pos hk_pos t.2⟩ from Subtype.ext hp,
        hd_mul ⟨t.1 ^ (k : ℝ), hk_pos⟩ t, ih]; push_cast; ring
  have hd_root : ∀ (t : {t : ℝ // 0 < t}) (n : ℕ), 0 < n →
      d ⟨t.1 ^ (1 / (n : ℝ)), Real.rpow_pos_of_pos t.2 _⟩ = d t / (n : ℝ) := fun t n hn ↦ by
    let r : {t : ℝ // 0 < t} := ⟨t.1 ^ (1 / (n : ℝ)), Real.rpow_pos_of_pos t.2 _⟩
    have hrn : (⟨r.1 ^ (n : ℝ), Real.rpow_pos_of_pos r.2 _⟩ : {t : ℝ // 0 < t}) = t :=
      Subtype.ext (by dsimp only [r]; rw [← Real.rpow_mul t.2.le,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one])
    have hmul := hd_rpow_nat r n; rw [hrn] at hmul
    exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hn.ne') (by linarith)
  have ha_ne : d ⟨2, by norm_num⟩ ≠ 0 := fun h0 ↦ hA2 <| by ext x; rw [hd_eq, h0, add_zero]; rfl
  have hB1 : B 1 = 1 := by
    by_contra hB1_ne
    by_cases hfp : ∃ x : ℝ, B 1 x = x
    · let U : Set ℝ := {x : ℝ | B 1 x ≠ x}
      have hU_open : IsOpen U := (isClosed_eq (B 1).continuous continuous_id).isOpen_compl
      obtain ⟨x₀, hx₀⟩ := show U.Nonempty by
        by_contra hE; exact hB1_ne (by ext x; by_contra hx; exact hE ⟨x, hx⟩)
      set I := connectedComponentIn U x₀
      have hI_open : IsOpen I := hU_open.connectedComponentIn
      have hI_conn := isConnected_connectedComponentIn hx₀
      have hB1_x₀ : B 1 x₀ ∈ I := by
        rw [show I = (B 1) '' I from (strictMono_image_eq_of_fix_compl hU_open hx₀ (hB_strict 1)
          fun _ hz ↦ by_contra hz).symm]
        exact mem_image_of_mem (B 1) (mem_connectedComponentIn hx₀)
      have hside : ∃ (y σ : ℝ), (σ = 1 ∨ σ = -1) ∧
          y ∈ frontier I ∧ ∃ δ > 0, ∀ ε ∈ Ioo (0 : ℝ) δ, y - σ * ε ∈ I := by
        rcases Real.eq_univ_or_Ioi_or_Iio_or_Ioo_of_isOpen_isConnected hI_open hI_conn with
          hUeq | ⟨a, hUeq⟩ | ⟨b, hUeq⟩ | ⟨a, b, hab, hUeq⟩
        · obtain ⟨xf, hxf⟩ := hfp
          exact absurd hxf (connectedComponentIn_subset U x₀ (show xf ∈ I by rw [hUeq]; trivial))
        · exact ⟨a, -1, Or.inr rfl, by rw [hUeq, frontier_Ioi]; rfl, 1, zero_lt_one,
            fun ε hε ↦ by rw [hUeq]; change a < a - (-1) * ε; linarith [hε.1]⟩
        · exact ⟨b, 1, Or.inl rfl, by rw [hUeq, frontier_Iio]; rfl, 1, zero_lt_one,
            fun ε hε ↦ by rw [hUeq]; change b - 1 * ε < b; linarith [hε.1]⟩
        · exact ⟨b, 1, Or.inl rfl, by rw [hUeq, frontier_Ioo hab]; exact Or.inr rfl, b - a,
            sub_pos.mpr hab, fun ε hε ↦ by
              rw [hUeq]; exact ⟨by linarith [hε.2], by linarith [hε.1]⟩⟩
      obtain ⟨y, σ, hσ, hy_fr, δ, hδ, hmem_side⟩ := hside
      let a₂ : ℝ := d ⟨2, by norm_num⟩; have ha₂_pos : 0 < |a₂| := abs_pos.mpr ha_ne
      let r₂ : {t : ℝ // 0 < t} :=
        if 0 < σ * a₂ then ⟨2, by norm_num⟩ else ⟨2⁻¹, inv_pos.mpr (by norm_num)⟩
      have hdr₂ : d r₂ = σ * |a₂| := by
        dsimp only [r₂]; split_ifs with hs
        · rcases hσ with rfl | rfl
          · rw [one_mul] at hs ⊢; exact (abs_of_pos hs).symm
          · rw [abs_of_neg (show a₂ < 0 by linarith)]; ring
        · have hs' : σ * a₂ < 0 := lt_of_le_of_ne (not_lt.mp hs) fun _ ↦ by
            rcases hσ with rfl | rfl <;> exact ha_ne (by linarith)
          rw [hd_inv ⟨2, by norm_num⟩]; rcases hσ with rfl | rfl
          · rw [one_mul] at hs' ⊢; exact (abs_of_neg hs').symm
          · rw [abs_of_pos (show 0 < a₂ by linarith)]; ring
      let t_of : ℕ → {t : ℝ // 0 < t} := fun n ↦
        ⟨r₂.1 ^ (1 / ((n + 1 : ℕ) : ℝ)), Real.rpow_pos_of_pos r₂.2 _⟩
      have hc_eq : ∀ n : ℕ, d (t_of n) = σ * |a₂| / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
        rw [hd_root r₂ (n + 1) (Nat.succ_pos n), hdr₂]
      have hc_tend : Tendsto (fun n : ℕ ↦ d (t_of n)) atTop (𝓝 0) :=
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr fun n ↦ (hc_eq n).symm
      have hFn_apply : ∀ (n : ℕ) (x : ℝ),
          (A (t_of n) * B 1 * (A (t_of n))⁻¹) x = B 1 (x - d (t_of n)) + d (t_of n) := fun n x ↦ by
        have hAinv_eq : (A (t_of n))⁻¹ x = x - d (t_of n) := (A (t_of n)).injective (by
          change A (t_of n) ((A (t_of n)).symm x) = A (t_of n) (x - d (t_of n))
          rw [(A (t_of n)).apply_symm_apply, hd_eq]; ring)
        rw [Homeomorph.mul_apply, Homeomorph.mul_apply, hAinv_eq, hd_eq]
      have hFn_tend : Tendsto (fun n : ℕ ↦ (A (t_of n) * B 1 * (A (t_of n))⁻¹) x₀)
          atTop (𝓝 (B 1 x₀)) := by
        have hB1c := (((B 1).continuous.tendsto x₀).comp
          (by simpa using tendsto_const_nhds.sub hc_tend)).add hc_tend
        rw [add_zero] at hB1c; exact hB1c.congr fun n ↦ (hFn_apply n x₀).symm
      have hev2 : ∀ᶠ n : ℕ in atTop, |a₂| / ((n + 1 : ℕ) : ℝ) ∈ Ioo (0 : ℝ) δ :=
        ((tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).eventually
          (Iio_mem_nhds hδ)).mono fun n hn ↦ ⟨by positivity, hn⟩
      obtain ⟨n, hn1, hn2⟩ := ((hFn_tend.eventually (hI_open.mem_nhds hB1_x₀)).and hev2).exists
      let Fn : ℝ ≃ₜ ℝ := A (t_of n) * B 1 * (A (t_of n))⁻¹
      have hFn_eq : Fn = B (t_of n).1 := by dsimp only [Fn]; rw [hconj (t_of n) 1, mul_one]
      have hFn_img_U : Fn '' U = U := by
        have hcomm : B 1 * Fn = Fn * B 1 := by rw [hFn_eq, hBmul, hBmul, add_comm]
        have hpres : ∀ z : ℝ, z ∈ U ↔ Fn z ∈ U := fun z ↦ by
          have hcom : B 1 (Fn z) = Fn (B 1 z) := by
            simpa [Homeomorph.mul_apply] using DFunLike.congr_fun hcomm z
          exact ⟨fun hz hfix ↦ hz (Fn.injective (hcom ▸ hfix)),
            fun hfz hfix ↦ hfz (by rw [hcom, hfix])⟩
        ext z; exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ (hpres w).mp hw,
          fun hz ↦ ⟨Fn.symm z, (hpres (Fn.symm z)).mpr (by simpa using hz), Fn.apply_symm_apply z⟩⟩
      have hFn_img_I : Fn '' I = I := by
        rw [Fn.image_connectedComponentIn hx₀, hFn_img_U]; exact (connectedComponentIn_eq hn1).symm
      have hFn_y := strictMono_fix_frontier_of_image_eq hI_open hI_conn
        (hFn_eq ▸ hB_strict (t_of n).1) hFn_img_I y hy_fr
      have hy_in_I : y - d (t_of n) ∈ I := by
        rw [show y - d (t_of n) = y - σ * (|a₂| / ((n + 1 : ℕ) : ℝ)) by rw [hc_eq n]; ring]
        exact hmem_side _ hn2
      have hval := hFn_apply n y; change Fn y = B 1 (y - d (t_of n)) + d (t_of n) at hval
      exact connectedComponentIn_subset U x₀ hy_in_I (by linarith)
    · push Not at hfp
      obtain ⟨h, hh⟩ := (B 1).exists_conj_addRight_one_of_forall_ne hfp
      let T := conjHomeo h (B 1); let A2 := A ⟨2, by norm_num⟩; let g := (conjHomeo h A2)⁻¹
      have hA2_conj : A2 * B 1 * A2⁻¹ = B 1 * B 1 := by
        have h1 := hconj ⟨2, by norm_num⟩ 1; change A2 * B 1 * A2⁻¹ = B (2 * 1) at h1
        rw [mul_one, show (2 : ℝ) = 1 + 1 by norm_num, ← hBmul 1 1] at h1; exact h1
      have hg_eq : T * g = g * (T * T) := by
        have h1 : conjHomeo h A2 * T * (conjHomeo h A2)⁻¹ = T * T := by
          dsimp only [T]
          rw [show conjHomeo h A2 * conjHomeo h (B 1) * (conjHomeo h A2)⁻¹ =
            conjHomeo h (A2 * B 1 * A2⁻¹) by dsimp only [conjHomeo]; group, hA2_conj, conjHomeo_mul]
        calc T * g = g * (conjHomeo h A2 * T * (conjHomeo h A2)⁻¹) := by dsimp only [g]; group
          _ = g * (T * T) := by rw [h1]
      have hg_step : ∀ x : ℝ, g (x + 2) = g x + 1 := fun x ↦ by
        have h1 := DFunLike.congr_fun hg_eq x
        rw [Homeomorph.mul_apply, Homeomorph.mul_apply, Homeomorph.mul_apply] at h1
        change T (g x) = g (T (T x)) at h1; simp only [T, conjHomeo_apply, hh] at h1
        rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] at h1; linarith
      have hg_pos : ∀ n : ℕ, g (2 * (n : ℝ)) = g 0 + (n : ℝ) := fun n ↦ by
        induction n with | zero => simp | succ k ih =>
          rw [Nat.cast_succ, show 2 * ((k : ℝ) + 1) = 2 * (k : ℝ) + 2 by ring, hg_step, ih]; ring
      have hg_neg : ∀ n : ℕ, g (-(2 * (n : ℝ))) = g 0 - (n : ℝ) := fun n ↦ by
        induction n with | zero => simp | succ k ih =>
          have hsub := hg_step (-(2 * ((k : ℝ) + 1)))
          rw [show -(2 * ((k : ℝ) + 1)) + 2 = -(2 * (k : ℝ)) by ring, ih] at hsub
          rw [Nat.cast_succ]; linarith
      let N : ℕ := ⌈|g 0|⌉₊ + 1
      have hN_gt : |g 0| < (N : ℝ) :=
        (Nat.le_ceil |g 0|).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
      obtain ⟨y, _, hy⟩ := intermediate_value_Icc'
        (by linarith [(show (0 : ℝ) ≤ N by positivity)])
        (g.continuous.sub continuous_id).continuousOn
        ⟨show g (2 * (N : ℝ)) - 2 * (N : ℝ) ≤ 0 by rw [hg_pos N]; linarith [(abs_lt.mp hN_gt).2],
          show 0 ≤ g (-(2 * (N : ℝ))) - -(2 * (N : ℝ)) by
            rw [hg_neg N]; linarith [(abs_lt.mp hN_gt).1]⟩
      have hA2_fix : A2 (h.symm y) = h.symm y := by
        have hginv : g⁻¹ y = y := g.injective (by
          change g (g.symm y) = g y; rw [g.apply_symm_apply, sub_eq_zero.mp hy]; rfl)
        dsimp only [g] at hginv; rw [inv_inv] at hginv
        exact h.injective (by simpa [conjHomeo_apply] using hginv)
      rw [hd_eq ⟨2, by norm_num⟩ (h.symm y), add_eq_left] at hA2_fix; exact ha_ne hA2_fix
  intro s
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [show s = -(-s) by ring, hBneg (-s)]
    have h1 := hconj ⟨-s, neg_pos.mpr hs⟩ 1; rw [mul_one, hB1, mul_one, mul_inv_cancel] at h1
    rw [← h1, inv_one]
  · exact hB0
  · have h1 := hconj ⟨s, hs⟩ 1; rw [mul_one, hB1, mul_one, mul_inv_cancel] at h1; exact h1.symm

/-- The affine group `(Multiplicative ℝ) ⋊[affAction] {t : ℝ // 0 < t}`
cannot act effectively on `ℝ` by homeomorphisms when every dilation element acts as a
translation. -/
theorem lemma_4_1
    (φ : (Multiplicative ℝ) ⋊[affAction] {t : ℝ // 0 < t} →* (ℝ ≃ₜ ℝ))
    (hAtrans : ∀ t : {t : ℝ // 0 < t},
      ∃ d : ℝ, ∀ x : ℝ, φ (SemidirectProduct.inr t) x = x + d) : ¬ Function.Injective φ := by
  intro hinj
  let A : {t : ℝ // 0 < t} → (ℝ ≃ₜ ℝ) := fun t ↦ φ (SemidirectProduct.inr t)
  let B : ℝ → (ℝ ≃ₜ ℝ) := fun s ↦ φ (SemidirectProduct.inl (Multiplicative.ofAdd s))
  have hB1 : B 1 = 1 := lemma_4_1_strong A B
    (fun t s ↦ by dsimp only [A, B]; rw [← map_inv, ← map_mul, ← map_mul,
      ← map_inv SemidirectProduct.inr t, ← SemidirectProduct.inl_aut, affAction_apply, toAdd_ofAdd])
    (fun s₁ s₂ ↦ by dsimp only [B]; rw [← map_mul, ← map_mul, ← ofAdd_add])
    (fun t₁ t₂ ↦ by
      dsimp only [A]; rw [← map_mul, ← map_mul]
      exact congr_arg (fun g ↦ φ (SemidirectProduct.inr g)) (Subtype.ext rfl))
    hAtrans (fun h ↦ by
      have h21 : (2 : ℝ) = 1 := congr_arg (fun g ↦ g.right.1) (hinj (h.trans (map_one φ).symm))
      norm_num at h21) 1
  have h10 : (1 : ℝ) = 0 :=
    congr_arg (fun g ↦ Multiplicative.toAdd g.left) (hinj (hB1.trans (map_one φ).symm))
  norm_num at h10

/-- Generator-relation formulation of the affine-group obstruction on `ℝ`. -/
theorem lemma_4_1_generators (A : {t : ℝ // 0 < t} → (ℝ ≃ₜ ℝ)) (B : ℝ → (ℝ ≃ₜ ℝ))
    (hconj : ∀ t s, A t * B s * (A t)⁻¹ = B (t.1 * s))
    (hBmul : ∀ s₁ s₂, B s₁ * B s₂ = B (s₁ + s₂))
    (hAmul : ∀ t₁ t₂, A t₁ * A t₂ = A ⟨t₁.1 * t₂.1, mul_pos t₁.2 t₂.2⟩)
    (hAtrans : ∀ t, ∃ d : ℝ, ∀ x : ℝ, A t x = x + d)
    (hB1 : B 1 ≠ 1) (hA2 : A ⟨2, by norm_num⟩ ≠ 1) : False :=
  hB1 (lemma_4_1_strong A B hconj hBmul hAmul hAtrans hA2 1)

end AffineGroup

/-! ### Cauchy Linearity and Hölder Semi-Conjugacy -/

section CauchyAndHolder

/-- An additive homomorphism `φ : ℝ →+ ℝ` continuous at a
nonzero point is `ℝ`-linear. -/
theorem lemma_4_5 (φ : ℝ →+ ℝ) (hcont : ∃ x₀ : ℝ, x₀ ≠ 0 ∧ ContinuousAt φ x₀) :
    (∀ c x : ℝ, φ (c * x) = c * φ x) ∧ ∃ a : ℝ, ∀ x : ℝ, φ x = a * x := by
  obtain ⟨x₀, _, hx₀⟩ := hcont
  exact ⟨φ.map_real_smul_of_continuousAt hx₀, φ.exists_mul_of_continuousAt hx₀⟩

/-- Any free action `ρ : Γ →* (ℝ ≃ₜ ℝ)` admits an injective
additive homomorphism `φ : Γ → ℝ` and a continuous, monotone, surjective map `ψ : ℝ → ℝ`
semi-conjugating `ρ` to translations. -/
theorem lemma_4_6 {Γ : Type*} [Group Γ] (ρ : Γ →* (ℝ ≃ₜ ℝ))
    (hfree : Homeomorph.IsFreeAction ρ) :
    ∃ (φ : Γ → ℝ) (ψ : ℝ → ℝ),
      (∀ g₁ g₂ : Γ, φ (g₁ * g₂) = φ g₁ + φ g₂) ∧
      Function.Injective φ ∧ Continuous ψ ∧ Monotone ψ ∧ Function.Surjective ψ ∧
      ∀ (g : Γ) (x : ℝ), ψ (ρ g x) = ψ x + φ g :=
  Homeomorph.exists_addHom_semiconj_of_isFreeAction hfree

/-- For any continuous semi-conjugacy
`(φ, ψ)` of the normal subgroup `b` in an affine action where `a` is pointwise continuous in `t`,
the additive map `φ` is `ℝ`-linear. -/
theorem corollary_4_7_of_semiconj
    (a : {t : ℝ // 0 < t} → (ℝ ≃ₜ ℝ)) (b : ℝ → (ℝ ≃ₜ ℝ))
    (hAmul : ∀ t₁ t₂, a t₁ * a t₂ = a ⟨t₁.1 * t₂.1, mul_pos t₁.2 t₂.2⟩)
    (hconj : ∀ t s, a t * b s * (a t)⁻¹ = b (t.1 * s))
    (hAcont : ∀ x : ℝ, Continuous (fun t : {t : ℝ // 0 < t} ↦ a t x))
    (φ : ℝ → ℝ) (ψ : ℝ → ℝ)
    (hφ : ∀ s₁ s₂ : ℝ, φ (s₁ + s₂) = φ s₁ + φ s₂)
    (hψ_cont : Continuous ψ)
    (hsemi : ∀ s x : ℝ, ψ (b s x) = ψ x + φ s) :
    ∀ c s : ℝ, φ (c * s) = c * φ s := by
  have ha1 := homeo_pos_one hAmul; have ha_strict := homeo_pos_strictMono hAmul
  have hainv : ∀ t : {t : ℝ // 0 < t}, (a t)⁻¹ = a ⟨t.1⁻¹, inv_pos.mpr t.2⟩ := fun t ↦
    inv_eq_of_mul_eq_one_right (by
      rw [hAmul, show (⟨t.1 * t.1⁻¹, mul_pos t.2 (inv_pos.mpr t.2)⟩ : {t : ℝ // 0 < t}) =
        ⟨1, zero_lt_one⟩ from Subtype.ext (mul_inv_cancel₀ t.2.ne'), ha1])
  have hbtend : Tendsto (fun t : {t : ℝ // 0 < t} ↦ b t.1 0) (𝓝 ⟨1, zero_lt_one⟩) (𝓝 (b 1 0)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hcont_lo : Tendsto (fun t : {t : ℝ // 0 < t} ↦ a t (b 1 0 - ε / 2))
        (𝓝 ⟨1, zero_lt_one⟩) (𝓝 (b 1 0 - ε / 2)) := by
      have h := (hAcont (b 1 0 - ε / 2)).tendsto ⟨1, zero_lt_one⟩
      rwa [ha1, Homeomorph.one_apply] at h
    have hcont_hi : Tendsto (fun t : {t : ℝ // 0 < t} ↦ a t (b 1 0 + ε / 2))
        (𝓝 ⟨1, zero_lt_one⟩) (𝓝 (b 1 0 + ε / 2)) := by
      have h := (hAcont (b 1 0 + ε / 2)).tendsto ⟨1, zero_lt_one⟩
      rwa [ha1, Homeomorph.one_apply] at h
    have hcont_inv : Tendsto (fun t : {t : ℝ // 0 < t} ↦ (a t)⁻¹ 0) (𝓝 ⟨1, zero_lt_one⟩) (𝓝 0) := by
      have hinv_r : Continuous (fun t : {t : ℝ // 0 < t} ↦ t.1⁻¹) :=
        continuous_subtype_val.inv₀ fun t ↦ t.2.ne'
      have hti := (hinv_r.subtype_mk fun t ↦ inv_pos.mpr t.2).tendsto ⟨1, zero_lt_one⟩
      rw [show (⟨(1 : ℝ)⁻¹, inv_pos.mpr zero_lt_one⟩ : {t : ℝ // 0 < t}) = ⟨1, zero_lt_one⟩ from
        Subtype.ext inv_one] at hti
      have hcomp := ((hAcont 0).tendsto ⟨1, zero_lt_one⟩).comp hti
      rw [ha1, Homeomorph.one_apply] at hcomp
      exact hcomp.congr fun t ↦ (congr_arg (fun f : ℝ ≃ₜ ℝ ↦ f 0) (hainv t)).symm
    have hcont_mid : Tendsto (fun t : {t : ℝ // 0 < t} ↦ b 1 ((a t)⁻¹ 0))
        (𝓝 ⟨1, zero_lt_one⟩) (𝓝 (b 1 0)) := ((b 1).continuous.tendsto 0).comp hcont_inv
    filter_upwards [hcont_mid.eventually (Ioo_mem_nhds (show b 1 0 - ε / 2 < b 1 0 by linarith)
        (show b 1 0 < b 1 0 + ε / 2 by linarith)),
      hcont_lo.eventually (Ioi_mem_nhds (show b 1 0 - ε < b 1 0 - ε / 2 by linarith)),
      hcont_hi.eventually (Iio_mem_nhds (show b 1 0 + ε / 2 < b 1 0 + ε by linarith))]
      with t ht1 ht2 ht3
    have hconj1 : b t.1 0 = a t (b 1 ((a t)⁻¹ 0)) := by
      have h := DFunLike.congr_fun (hconj t 1).symm 0; rw [mul_one] at h; exact h
    rw [hconj1, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [ha_strict t ht1.1], by linarith [ha_strict t ht1.2]⟩
  have hψ_tend : Tendsto (fun t : {t : ℝ // 0 < t} ↦ ψ 0 + φ t.1)
      (𝓝 ⟨1, zero_lt_one⟩) (𝓝 (ψ 0 + φ 1)) := by
    have ht := (hψ_cont.tendsto (b 1 0)).comp hbtend
    rw [hsemi 1 0] at ht; exact ht.congr fun t ↦ hsemi t.1 0
  have hφ_tend : Tendsto (fun t : {t : ℝ // 0 < t} ↦ φ t.1) (𝓝 ⟨1, zero_lt_one⟩) (𝓝 (φ 1)) := by
    simpa only [add_sub_cancel_left] using hψ_tend.sub (tendsto_const_nhds (x := ψ 0))
  have hφ_cont_1 : ContinuousAt φ 1 := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp hφ_tend ε hε
    filter_upwards [Ioi_mem_nhds zero_lt_one, Metric.ball_mem_nhds (1 : ℝ) hδ]
      with r hr_pos hr_dist
    exact hball (show dist (⟨r, hr_pos⟩ : {t : ℝ // 0 < t}) ⟨1, zero_lt_one⟩ < δ from hr_dist)
  let φ_hom : ℝ →+ ℝ :=
    { toFun := φ, map_zero' := by have h := hφ 0 0; rw [add_zero] at h; linarith, map_add' := hφ }
  exact (lemma_4_5 φ_hom ⟨1, one_ne_zero, hφ_cont_1⟩).1

/-- If `a, b` satisfy the affine group relations on `ℝ`, `b` acts
freely, and `t ↦ a t x` is continuous for every `x`, then Hölder's semi-conjugacy produces an
`ℝ`-linear additive homomorphism `φ : ℝ → ℝ`. -/
theorem corollary_4_7
    (a : {t : ℝ // 0 < t} → (ℝ ≃ₜ ℝ)) (b : ℝ → (ℝ ≃ₜ ℝ))
    (hAmul : ∀ t₁ t₂, a t₁ * a t₂ = a ⟨t₁.1 * t₂.1, mul_pos t₁.2 t₂.2⟩)
    (hBmul : ∀ s₁ s₂, b s₁ * b s₂ = b (s₁ + s₂))
    (hconj : ∀ t s, a t * b s * (a t)⁻¹ = b (t.1 * s))
    (hfree : ∀ s : ℝ, s ≠ 0 → ∀ x : ℝ, b s x ≠ x)
    (hAcont : ∀ x : ℝ, Continuous (fun t : {t : ℝ // 0 < t} ↦ a t x)) :
    ∃ (φ : ℝ → ℝ) (ψ : ℝ → ℝ),
      (∀ s₁ s₂ : ℝ, φ (s₁ + s₂) = φ s₁ + φ s₂) ∧ (∀ c s : ℝ, φ (c * s) = c * φ s) ∧
      Function.Injective φ ∧ Continuous ψ ∧ Monotone ψ ∧ Function.Surjective ψ ∧
      ∀ (s x : ℝ), ψ (b s x) = ψ x + φ s := by
  let ρ_b : Multiplicative ℝ →* (ℝ ≃ₜ ℝ) :=
    { toFun := fun s ↦ b (Multiplicative.toAdd s)
      map_one' := homeo_add_zero hBmul
      map_mul' := fun s₁ s₂ ↦ (hBmul _ _).symm }
  obtain ⟨φ₀, ψ, hφ₀_add, hφ₀_inj, hψ_cont, hψ_mono, hψ_surj, hsemi⟩ := lemma_4_6 ρ_b
    (fun s hs x ↦
      hfree (Multiplicative.toAdd s) (fun h0 ↦ hs (Multiplicative.toAdd.injective h0)) x)
  let φ : ℝ → ℝ := fun s ↦ φ₀ (Multiplicative.ofAdd s)
  have hφ_add : ∀ s₁ s₂ : ℝ, φ (s₁ + s₂) = φ s₁ + φ s₂ := fun s₁ s₂ ↦ by
    dsimp only [φ]; rw [ofAdd_add, hφ₀_add]
  have hsemi' : ∀ s x : ℝ, ψ (b s x) = ψ x + φ s := fun s x ↦ hsemi (Multiplicative.ofAdd s) x
  exact ⟨φ, ψ, hφ_add, corollary_4_7_of_semiconj a b hAmul hconj hAcont φ ψ hφ_add hψ_cont hsemi',
    hφ₀_inj.comp Multiplicative.ofAdd.injective, hψ_cont, hψ_mono, hψ_surj, hsemi'⟩

end CauchyAndHolder

end Papers.arxiv_2202_04911

end
