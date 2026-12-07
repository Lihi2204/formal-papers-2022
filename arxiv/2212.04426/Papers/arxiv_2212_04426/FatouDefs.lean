module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramanpreet Kaur, "Baker Domain for a
   transcendental skew-product", arXiv:2212.04426, https://arxiv.org/abs/2212.04426. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.CasoratiWeierstrass
public import Papers.arxiv_2212_04426.ProjectiveCP2

/-!
# Transcendental Skew-Products, Normality in $\mathbb{C}\mathbb{P}^2$, and Fatou--Julia Sets

This module develops the core definitions of transcendental entire functions of two variables,
transcendental skew-products, normality of $\mathbb{C}\mathbb{P}^2$-valued families, and the Fatou
and Julia sets from Section 1 of Ramanpreet Kaur, *Baker domain for a transcendental skew-product*
(`arXiv:2212.04426v2`, lines 42--45), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_04426.IsTranscendentalEntire2`,
  `Papers.arxiv_2212_04426.IsTranscendentalSkewProduct`: transcendental entire functions of two
  complex variables and transcendental skew-products on $\mathbb{C}^2$.
* `Papers.arxiv_2212_04426.IsNormalFamilyCP2On`, `Papers.arxiv_2212_04426.IsNormalAtCP2`,
  `Papers.arxiv_2212_04426.fatouSet`, `Papers.arxiv_2212_04426.juliaSet`: normality in
  $\mathbb{C}\mathbb{P}^2$, Fatou and Julia sets, Cantor diagonalization
  `isNormalFamilyCP2On_fatouSet`, and maximality `subset_fatouSet_of_isNormalFamilyCP2On`,
  `isNormalFamilyCP2On_iff_subset_fatouSet`.

## Source correspondence

* `main.tex`, Section 1 (lines 42--45).
-/

public section
noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace Papers.arxiv_2212_04426

/-- A function $f : \mathbb{C}^2 \to \mathbb{C}$ is *transcendental entire* if it is complex
differentiable on $\mathbb{C}^2$ and not equal to the evaluation of any polynomial in two complex
variables. -/
def IsTranscendentalEntire2 (f : ℂ × ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ P : MvPolynomial (Fin 2) ℂ, f ≠ fun p ↦ MvPolynomial.eval ![p.1, p.2] P

/-- Definitional formula for `IsTranscendentalEntire2`. -/
theorem isTranscendentalEntire2_def (f : ℂ × ℂ → ℂ) :
    IsTranscendentalEntire2 f ↔
      Differentiable ℂ f ∧
        ∀ P : MvPolynomial (Fin 2) ℂ, f ≠ fun p ↦ MvPolynomial.eval ![p.1, p.2] P := by
  rfl

/-- Simp characterization of `IsTranscendentalEntire2`. -/
@[simp, grind =]
theorem isTranscendentalEntire2_iff {f : ℂ × ℂ → ℂ} :
    IsTranscendentalEntire2 f ↔
      Differentiable ℂ f ∧
        ∀ P : MvPolynomial (Fin 2) ℂ, f ≠ fun p ↦ MvPolynomial.eval ![p.1, p.2] P := by
  rfl

/-- A transcendental entire function on $\mathbb{C}^2$ is complex differentiable. -/
theorem IsTranscendentalEntire2.differentiable {f : ℂ × ℂ → ℂ} (hf : IsTranscendentalEntire2 f) :
    Differentiable ℂ f :=
  hf.1

/-- A mapping $F : \mathbb{C}^2 \to \mathbb{C}^2$ is a *transcendental skew-product* if
$F(z, w) = (f(z, w), g(w))$ for some transcendental entire $f : \mathbb{C}^2 \to \mathbb{C}$ and
transcendental entire $g : \mathbb{C} \to \mathbb{C}$. -/
def IsTranscendentalSkewProduct (F : ℂ × ℂ → ℂ × ℂ) : Prop :=
  ∃ (f : ℂ × ℂ → ℂ) (g : ℂ → ℂ),
    IsTranscendentalEntire2 f ∧ Complex.IsTranscendentalEntire g ∧
      ∀ z w : ℂ, F (z, w) = (f (z, w), g w)

/-- Definitional formula for `IsTranscendentalSkewProduct`. -/
theorem isTranscendentalSkewProduct_def (F : ℂ × ℂ → ℂ × ℂ) :
    IsTranscendentalSkewProduct F ↔
      ∃ (f : ℂ × ℂ → ℂ) (g : ℂ → ℂ),
        IsTranscendentalEntire2 f ∧ Complex.IsTranscendentalEntire g ∧
          ∀ z w : ℂ, F (z, w) = (f (z, w), g w) := by
  rfl

/-- Simp characterization of `IsTranscendentalSkewProduct`. -/
@[simp, grind =]
theorem isTranscendentalSkewProduct_iff {F : ℂ × ℂ → ℂ × ℂ} :
    IsTranscendentalSkewProduct F ↔
      ∃ (f : ℂ × ℂ → ℂ) (g : ℂ → ℂ),
        IsTranscendentalEntire2 f ∧ Complex.IsTranscendentalEntire g ∧
          ∀ z w : ℂ, F (z, w) = (f (z, w), g w) := by
  rfl

/-- Every transcendental skew-product is complex differentiable on $\mathbb{C}^2$. -/
theorem IsTranscendentalSkewProduct.differentiable {F : ℂ × ℂ → ℂ × ℂ}
    (hF : IsTranscendentalSkewProduct F) : Differentiable ℂ F := by
  obtain ⟨f, g, hf, hg, hEq⟩ := hF
  have hfun : F = fun p : ℂ × ℂ ↦ (f p, g p.2) := funext fun ⟨z, w⟩ ↦ hEq z w
  rw [hfun]
  exact hf.differentiable.prodMk (hg.differentiable.comp differentiable_snd)

/-- A family $\mathcal{F}$ of maps $\mathbb{C}^2 \to \mathbb{C}\mathbb{P}^2$ is *normal on $U$* if
every sequence in $\mathcal{F}$ admits a subsequence converging locally uniformly on $U$ to a
holomorphic (`ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞`) limit map $U \to \mathbb{C}\mathbb{P}^2$.
-/
def IsNormalFamilyCP2On (ℱ : Set ((ℂ × ℂ) → ℙ ℂ (Fin 3 → ℂ))) (U : Set (ℂ × ℂ)) : Prop :=
  ∀ g : ℕ → (ℂ × ℂ) → ℙ ℂ (Fin 3 → ℂ), (∀ n, g n ∈ ℱ) →
    ∃ (φ : ℕ → ℕ) (h : (ℂ × ℂ) → ℙ ℂ (Fin 3 → ℂ)),
      StrictMono φ ∧
      ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞ h U ∧
      TendstoLocallyUniformlyOn (fun k ↦ g (φ k)) h atTop U

/-- Definitional formula for `IsNormalFamilyCP2On`. -/
theorem isNormalFamilyCP2On_def (ℱ : Set ((ℂ × ℂ) → ℙ ℂ (Fin 3 → ℂ))) (U : Set (ℂ × ℂ)) :
    IsNormalFamilyCP2On ℱ U ↔
      ∀ g : ℕ → (ℂ × ℂ) → ℙ ℂ (Fin 3 → ℂ), (∀ n, g n ∈ ℱ) →
        ∃ (φ : ℕ → ℕ) (h : (ℂ × ℂ) → ℙ ℂ (Fin 3 → ℂ)),
          StrictMono φ ∧
          ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞ h U ∧
          TendstoLocallyUniformlyOn (fun k ↦ g (φ k)) h atTop U := by
  rfl

/-- Simp characterization of `IsNormalFamilyCP2On`. -/
@[simp, grind =]
theorem isNormalFamilyCP2On_iff {ℱ : Set ((ℂ × ℂ) → ℙ ℂ (Fin 3 → ℂ))} {U : Set (ℂ × ℂ)} :
    IsNormalFamilyCP2On ℱ U ↔
      ∀ g : ℕ → (ℂ × ℂ) → ℙ ℂ (Fin 3 → ℂ), (∀ n, g n ∈ ℱ) →
        ∃ (φ : ℕ → ℕ) (h : (ℂ × ℂ) → ℙ ℂ (Fin 3 → ℂ)),
          StrictMono φ ∧
          ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞ h U ∧
          TendstoLocallyUniformlyOn (fun k ↦ g (φ k)) h atTop U := by
  rfl

/-- `IsNormalFamilyCP2On` is monotone under shrinking the domain. -/
theorem IsNormalFamilyCP2On.mono {ℱ : Set ((ℂ × ℂ) → ℙ ℂ (Fin 3 → ℂ))} {U V : Set (ℂ × ℂ)}
    (h : IsNormalFamilyCP2On ℱ U) (hVU : V ⊆ U) : IsNormalFamilyCP2On ℱ V := by
  intro g hg
  obtain ⟨φ, lim, hφ, hsm, hconv⟩ := h g hg
  exact ⟨φ, lim, hφ, hsm.mono hVU, hconv.mono hVU⟩

/-- `IsNormalFamilyCP2On` is monotone under shrinking the family of maps. -/
theorem IsNormalFamilyCP2On.mono_family {ℱ 𝒢 : Set ((ℂ × ℂ) → ℙ ℂ (Fin 3 → ℂ))}
    {U : Set (ℂ × ℂ)} (h : IsNormalFamilyCP2On 𝒢 U) (hℱ𝒢 : ℱ ⊆ 𝒢) :
    IsNormalFamilyCP2On ℱ U :=
  fun g hg ↦ h g fun n ↦ hℱ𝒢 (hg n)

/-- A family $\mathcal{F}$ of maps $\mathbb{C}^2 \to \mathbb{C}\mathbb{P}^2$ is *normal at $p_0$*
if it is normal on some open neighborhood of $p_0$. -/
def IsNormalAtCP2 (ℱ : Set ((ℂ × ℂ) → ℙ ℂ (Fin 3 → ℂ))) (p₀ : ℂ × ℂ) : Prop :=
  ∃ V : Set (ℂ × ℂ), IsOpen V ∧ p₀ ∈ V ∧ IsNormalFamilyCP2On ℱ V

/-- Definitional formula for `IsNormalAtCP2`. -/
theorem isNormalAtCP2_def (ℱ : Set ((ℂ × ℂ) → ℙ ℂ (Fin 3 → ℂ))) (p₀ : ℂ × ℂ) :
    IsNormalAtCP2 ℱ p₀ ↔ ∃ V : Set (ℂ × ℂ), IsOpen V ∧ p₀ ∈ V ∧ IsNormalFamilyCP2On ℱ V := by
  rfl

/-- Simp characterization of `IsNormalAtCP2`. -/
@[simp, grind =]
theorem isNormalAtCP2_iff {ℱ : Set ((ℂ × ℂ) → ℙ ℂ (Fin 3 → ℂ))} {p₀ : ℂ × ℂ} :
    IsNormalAtCP2 ℱ p₀ ↔ ∃ V : Set (ℂ × ℂ), IsOpen V ∧ p₀ ∈ V ∧ IsNormalFamilyCP2On ℱ V := by
  rfl

/-- The *Fatou set* $\mathscr{F}(F) \subseteq \mathbb{C}^2$ of $F : \mathbb{C}^2 \to \mathbb{C}^2$,
consisting of points near which the iterates $\{\mathrm{embedCP2} \circ F^n\}_{n \in \mathbb{N}}$
form a normal family. -/
def fatouSet (F : ℂ × ℂ → ℂ × ℂ) : Set (ℂ × ℂ) :=
  {p₀ | IsNormalAtCP2 (Set.range fun n : ℕ ↦ embedCP2 ∘ F^[n]) p₀}

/-- Definitional formula for `fatouSet`. -/
theorem fatouSet_def (F : ℂ × ℂ → ℂ × ℂ) :
    fatouSet F = {p₀ | IsNormalAtCP2 (Set.range fun n : ℕ ↦ embedCP2 ∘ F^[n]) p₀} := by
  rfl

/-- Simp characterization of membership in `fatouSet`. -/
@[simp, grind =]
theorem mem_fatouSet_iff {F : ℂ × ℂ → ℂ × ℂ} {p₀ : ℂ × ℂ} :
    p₀ ∈ fatouSet F ↔ IsNormalAtCP2 (Set.range fun n : ℕ ↦ embedCP2 ∘ F^[n]) p₀ := by
  rfl

/-- The *Julia set* $\mathbb{C}^2 \setminus \mathscr{F}(F)$ of
$F : \mathbb{C}^2 \to \mathbb{C}^2$. -/
def juliaSet (F : ℂ × ℂ → ℂ × ℂ) : Set (ℂ × ℂ) :=
  (fatouSet F)ᶜ

/-- Definitional formula for `juliaSet`. -/
theorem juliaSet_def (F : ℂ × ℂ → ℂ × ℂ) : juliaSet F = (fatouSet F)ᶜ := by
  rfl

/-- Simp characterization of membership in `juliaSet`. -/
@[simp, grind =]
theorem mem_juliaSet_iff {F : ℂ × ℂ → ℂ × ℂ} {p₀ : ℂ × ℂ} :
    p₀ ∈ juliaSet F ↔ p₀ ∉ fatouSet F := by
  rfl

/-- The complement of `fatouSet F` is `juliaSet F`. -/
@[simp]
theorem compl_fatouSet (F : ℂ × ℂ → ℂ × ℂ) : (fatouSet F)ᶜ = juliaSet F := by
  rfl

/-- The complement of `juliaSet F` is `fatouSet F`. -/
@[simp]
theorem compl_juliaSet (F : ℂ × ℂ → ℂ × ℂ) : (juliaSet F)ᶜ = fatouSet F :=
  compl_compl (fatouSet F)

/-- The Fatou set `fatouSet F` is open in `ℂ × ℂ`. -/
theorem isOpen_fatouSet (F : ℂ × ℂ → ℂ × ℂ) : IsOpen (fatouSet F) :=
  isOpen_iff_forall_mem_open.mpr fun _ ⟨V, hVo, hpV, hVnorm⟩ ↦
    ⟨V, fun _ hqV ↦ ⟨V, hVo, hqV, hVnorm⟩, hVo, hpV⟩

/-- The Julia set `juliaSet F` is closed in `ℂ × ℂ`. -/
theorem isClosed_juliaSet (F : ℂ × ℂ → ℂ × ℂ) : IsClosed (juliaSet F) :=
  (isOpen_fatouSet F).isClosed_compl

/-- Local-to-global normality on open subsets of $\mathbb{C}^2$: if a family $\mathcal{F}$ of maps
$\mathbb{C}^2 \to \mathbb{C}\mathbb{P}^2$ is normal at every point of an open set $U$, then
$\mathcal{F}$ is normal on $U$. -/
theorem isNormalFamilyCP2On_of_forall_isNormalAtCP2
    {ℱ : Set ((ℂ × ℂ) → ℙ ℂ (Fin 3 → ℂ))} {U : Set (ℂ × ℂ)}
    (hU : IsOpen U) (hpt : ∀ x ∈ U, IsNormalAtCP2 ℱ x) :
    IsNormalFamilyCP2On ℱ U := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · intro g _
    exact ⟨id, g 0, strictMono_id, contMDiffOn_empty, by simp [TendstoLocallyUniformlyOn]⟩
  · let ℬ : Set (Set (ℂ × ℂ)) := TopologicalSpace.countableBasis (ℂ × ℂ)
    have hℬ_cnt : ℬ.Countable := TopologicalSpace.countable_countableBasis (ℂ × ℂ)
    have hℬ_bas : TopologicalSpace.IsTopologicalBasis ℬ :=
      TopologicalSpace.isBasis_countableBasis (ℂ × ℂ)
    let 𝒞 : Set (Set (ℂ × ℂ)) := {B ∈ ℬ | B ⊆ U ∧ IsNormalFamilyCP2On ℱ B}
    have h𝒞_open : ∀ B ∈ 𝒞, IsOpen B := fun B hB ↦ hℬ_bas.isOpen hB.1
    have h𝒞_cov : ∀ x ∈ U, ∃ B ∈ 𝒞, x ∈ B := fun x hx ↦ by
      obtain ⟨V, hVo, hxV, hVn⟩ := hpt x hx
      obtain ⟨B, hBℬ, hxB, hBV⟩ :=
        hℬ_bas.mem_nhds_iff.mp ((hVo.inter hU).mem_nhds ⟨hxV, hx⟩)
      exact ⟨B, ⟨hBℬ, hBV.trans inter_subset_right, hVn.mono (hBV.trans inter_subset_left)⟩, hxB⟩
    obtain ⟨B₀, hB₀, -⟩ := h𝒞_cov x₀ hx₀
    have : Nonempty 𝒞 := ⟨⟨B₀, hB₀⟩⟩
    have : Countable 𝒞 := (hℬ_cnt.mono fun _ hB ↦ (mem_sep_iff.mp hB).1).to_subtype
    obtain ⟨B_seq, hsurj⟩ := exists_surjective_nat 𝒞
    intro g hg
    let P (m : ℕ) (s : ℕ → ℕ) (hm : (ℂ × ℂ) → ℙ ℂ (Fin 3 → ℂ)) : Prop :=
      ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞ hm (B_seq m).1 ∧
        TendstoLocallyUniformlyOn (fun k ↦ g (s k)) hm atTop (B_seq m).1
    have hstep : ∀ m : ℕ, ∀ σ : ℕ → ℕ, StrictMono σ →
        ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ hm, P m (σ ∘ τ) hm := fun m σ _ ↦ by
      obtain ⟨τ, hm, hτ, hsm, hconv⟩ := (B_seq m).2.2.2 (fun k ↦ g (σ k)) fun k ↦ hg (σ k)
      exact ⟨τ, hτ, hm, hsm, hconv⟩
    let stepTau (m : ℕ) (σ : ℕ → ℕ) (hσ : StrictMono σ) : ℕ → ℕ := (hstep m σ hσ).choose
    let stepMono (m : ℕ) (σ : ℕ → ℕ) (hσ : StrictMono σ) : StrictMono (stepTau m σ hσ) :=
      (hstep m σ hσ).choose_spec.1
    let stepLim (m : ℕ) (σ : ℕ → ℕ) (hσ : StrictMono σ) : (ℂ × ℂ) → ℙ ℂ (Fin 3 → ℂ) :=
      (hstep m σ hσ).choose_spec.2.choose
    let stepSpec (m : ℕ) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
        P m (σ ∘ stepTau m σ hσ) (stepLim m σ hσ) :=
      (hstep m σ hσ).choose_spec.2.choose_spec
    let S : ℕ → {s : ℕ → ℕ // StrictMono s} :=
      Nat.rec ⟨id, strictMono_id⟩ fun m cur ↦
        ⟨cur.1 ∘ stepTau m cur.1 cur.2, cur.2.comp (stepMono m cur.1 cur.2)⟩
    let h_fn (m : ℕ) : (ℂ × ℂ) → ℙ ℂ (Fin 3 → ℂ) := stepLim m (S m).1 (S m).2
    have hS_sub : ∀ d m : ℕ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (S (m + 1 + d)).1 = (S (m + 1)).1 ∘ ψ := by
      intro d m
      induction d with
      | zero => exact ⟨id, strictMono_id, rfl⟩
      | succ d ih =>
        obtain ⟨ψ, hψ, heq⟩ := ih
        exact ⟨ψ ∘ stepTau (m + 1 + d) (S (m + 1 + d)).1 (S (m + 1 + d)).2,
          hψ.comp (stepMono (m + 1 + d) (S (m + 1 + d)).1 (S (m + 1 + d)).2),
          congrArg (· ∘ stepTau (m + 1 + d) (S (m + 1 + d)).1 (S (m + 1 + d)).2) heq⟩
    let φ : ℕ → ℕ := fun k ↦ (S (k + 1)).1 k
    have hφ : StrictMono φ := by
      refine strictMono_nat_of_lt_succ fun k ↦ ?_
      have hle : k + 1 ≤ stepTau (k + 1) (S (k + 1)).1 (S (k + 1)).2 (k + 1) :=
        (stepMono (k + 1) (S (k + 1)).1 (S (k + 1)).2).id_le (k + 1)
      exact (S (k + 1)).2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hle)
    have hdiag_mem : ∀ m k : ℕ, m ≤ k → ∃ p : ℕ, k ≤ p ∧ φ k = (S (m + 1)).1 p := by
      intro m k hmk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
      obtain ⟨ψ, hψ, heq⟩ := hS_sub d m
      have heq' : (S (m + d + 1)).1 = (S (m + 1)).1 ∘ ψ := by
        simpa [Nat.add_assoc, Nat.add_comm 1 d] using heq
      exact ⟨ψ (m + d), hψ.id_le _, congrFun heq' (m + d)⟩
    have hconv_m : ∀ m : ℕ,
        TendstoLocallyUniformlyOn (fun k ↦ g (φ k)) (h_fn m) atTop (B_seq m).1 := fun m ↦ by
      have hBm_open : IsOpen (B_seq m).1 := h𝒞_open (B_seq m).1 (B_seq m).2
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hBm_open]
      intro K hKB hK
      have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hBm_open).mp
        (stepSpec m (S m).1 (S m).2).2 K hKB hK
      rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif ε hε)
      refine eventually_atTop.mpr ⟨max m N, fun k hk x hx ↦ ?_⟩
      obtain ⟨p, hpk, hp⟩ := hdiag_mem m k ((le_max_left m N).trans hk)
      rw [hp]
      exact hN p (((le_max_right m N).trans hk).trans hpk) x hx
    let idx (x : ℂ × ℂ) : ℕ := if hx : ∃ m, x ∈ (B_seq m).1 then Nat.find hx else 0
    let h (x : ℂ × ℂ) : ℙ ℂ (Fin 3 → ℂ) := h_fn (idx x) x
    have h_agree : ∀ m : ℕ, ∀ x ∈ (B_seq m).1, h x = h_fn m x := fun m x hx ↦ by
      have hex : ∃ n, x ∈ (B_seq n).1 := ⟨m, hx⟩
      have hidx_eq : idx x = Nat.find hex := by dsimp only [idx]; split_ifs; rfl
      have hx_idx : x ∈ (B_seq (idx x)).1 := hidx_eq ▸ Nat.find_spec hex
      exact tendsto_nhds_unique ((hconv_m (idx x)).tendsto_at hx_idx) ((hconv_m m).tendsto_at hx)
    have hh_smooth : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞ h U := fun x hx ↦ by
      obtain ⟨B, hB𝒞, hxB⟩ := h𝒞_cov x hx
      obtain ⟨m, hm⟩ := hsurj ⟨B, hB𝒞⟩
      have hxm : x ∈ (B_seq m).1 := by simpa [hm] using hxB
      have hBm_open : IsOpen (B_seq m).1 := h𝒞_open (B_seq m).1 (B_seq m).2
      exact (((stepSpec m (S m).1 (S m).2).1.congr fun y hy ↦ h_agree m y hy).contMDiffAt
        (hBm_open.mem_nhds hxm)).contMDiffWithinAt
    have hh_conv : TendstoLocallyUniformlyOn (fun k ↦ g (φ k)) h atTop U := by
      rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
      intro x hx
      obtain ⟨B, hB𝒞, hxB⟩ := h𝒞_cov x hx
      obtain ⟨m, hm⟩ := hsurj ⟨B, hB𝒞⟩
      have hxm : x ∈ (B_seq m).1 := by simpa [hm] using hxB
      have hBm_open : IsOpen (B_seq m).1 := h𝒞_open (B_seq m).1 (B_seq m).2
      have hloc := (tendstoLocallyUniformlyOn_iff_forall_tendsto.mp (hconv_m m)) x hxm
      rw [nhdsWithin_eq_nhds.mpr (hBm_open.mem_nhds hxm)] at hloc
      rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx)]
      refine hloc.congr' ?_
      filter_upwards [Filter.prod_mem_prod Filter.univ_mem (hBm_open.mem_nhds hxm)] with q hq
      simp [h_agree m q.2 hq.2]
    exact ⟨φ, h, hφ, hh_smooth, hh_conv⟩

/-- The family of iterates `embedCP2 ∘ F^[n]` is normal on `fatouSet F`. -/
theorem isNormalFamilyCP2On_fatouSet (F : ℂ × ℂ → ℂ × ℂ) :
    IsNormalFamilyCP2On (Set.range fun n : ℕ ↦ embedCP2 ∘ F^[n]) (fatouSet F) :=
  isNormalFamilyCP2On_of_forall_isNormalAtCP2 (isOpen_fatouSet F) fun _ hx ↦ hx

/-- Every open set `U` on which the iterates `embedCP2 ∘ F^[n]` form a normal family is contained
in `fatouSet F`; thus `fatouSet F` is the largest open set of normality. -/
theorem subset_fatouSet_of_isNormalFamilyCP2On {F : ℂ × ℂ → ℂ × ℂ} {U : Set (ℂ × ℂ)}
    (hU : IsOpen U) (hnorm : IsNormalFamilyCP2On (Set.range fun n : ℕ ↦ embedCP2 ∘ F^[n]) U) :
    U ⊆ fatouSet F :=
  fun _ hx ↦ ⟨U, hU, hx, hnorm⟩

/-- On an open set `U`, normality of the iterates `embedCP2 ∘ F^[n]` is equivalent to
`U ⊆ fatouSet F`. -/
theorem isNormalFamilyCP2On_iff_subset_fatouSet {F : ℂ × ℂ → ℂ × ℂ} {U : Set (ℂ × ℂ)}
    (hU : IsOpen U) :
    IsNormalFamilyCP2On (Set.range fun n : ℕ ↦ embedCP2 ∘ F^[n]) U ↔ U ⊆ fatouSet F :=
  ⟨subset_fatouSet_of_isNormalFamilyCP2On hU,
    fun hsub ↦ (isNormalFamilyCP2On_fatouSet F).mono hsub⟩

end Papers.arxiv_2212_04426
