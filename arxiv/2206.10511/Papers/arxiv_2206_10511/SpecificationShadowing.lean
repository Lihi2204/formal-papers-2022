module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawoud Ahmadi Dastjerdi, Mahdi Aghaee,
   "Shift limits of a non-autonomous system", arXiv:2206.10511,
   https://arxiv.org/abs/2206.10511. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.CantorMetric
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Papers.arxiv_2206_10511.Defs

/-!
# Specification, Mixing, Transfer, and Shadowing Along Shift Limits

Formalization of the general theorems and Remark 3.5 of Section 3 (`\label{Sp and shadowing}`) of
Dawoud Ahmadi Dastjerdi and Mahdi Aghaee, *Shift limits of a non-autonomous system*
(`arXiv:2206.10511`; Examples 3.10 and 3.14 and Proposition 3.13 are formalized in
`Papers.arxiv_2206_10511.BaireAndExamples`):

1. **Specification implies mixing (Proposition 3.4 & Remark 3.5)**:
   `GeneralizedIFS.IsSurjective.isMixingAlong_of_hasSpecificationAlong` and
   `GeneralizedIFS.IsSurjective.isMixingAlong_of_hasSpecification`, with counterexamples
   `constFalseIFS` (non-surjective), `not_hasSpecificationAlong_of_isometry` /
   `not_hasSpecificationAlong_addCircle_id`, and the mixing non-specification subshift
   `runSpacingSubshift` (`isMixingAlong_runSpacingSubshift`,
   `not_hasSpecificationAlong_runSpacingSubshift`).
2. **Shift-limit invariance of specification and Devaney chaos (Proposition 3.6 & Corollary 3.7)**:
   `GeneralizedIFS.IsSurjective.hasSpecificationAlong_of_mem_omegaLimit`,
   `GeneralizedIFS.IsSurjective.hasSpecification_of_hasSpecificationAlong_transitive`,
   `HasSpecificationAlong.hasStrongSpecificationAlong_of_dense_periodicPts`,
   `GeneralizedIFS.IsSurjective.hasStrongSpecification_of_hasStrongSpecificationAlong_transitive`,
   and `GeneralizedIFS.IsSurjective.hasDevaneyChaosAlong_of_hasStrongSpecificationAlong`.
3. **LWS–shadowing equivalence and shift-limit transfer (Proposition 3.9 & Corollaries 3.11–3.12)**:
   `HasShadowingAlong.hasLWSAlong`, `HasLWSAlong.hasShadowingAlong`,
   `hasLWSAlong_iff_hasShadowingAlong`,
   `GeneralizedIFS.IsSurjective.hasShadowingAlong_of_mem_omegaLimit`,
   `GeneralizedIFS.IsSurjective.hasShadowing_of_hasShadowingAlong_transitive`,
   `GeneralizedIFS.IsSurjective.hasLWSAlong_of_mem_omegaLimit`,
   `GeneralizedIFS.IsSurjective.hasLWS_of_hasLWSAlong_transitive`,
   `GeneralizedIFS.IsSurjective.hasIFSPropertyAlong_of_mem_omegaLimit`, and
   `GeneralizedIFS.IsSurjective.hasIFSPropertyAlong_of_mem_omegaLimit_of_dense_periodicPts`.

## Source correspondence & notes

* `main.tex` (`arXiv:2206.10511`, Section 3):
  `\label{prop spec mix}`, `\label{Ex mix not spec}`, `\label{prop tranSP}`, Corollary 3.7,
  `\label{prop shadowing}`, and Corollaries 3.11–3.12.
* Definition 3.2(3) (`\label{defn local Spi}`): `HasLWSAlong` uses the repaired time-shifted
  block compositions of Vasisht and Das (`\cite[Definition 3.2]{vasisht2021specification}`).
* Corollary 3.12 (`hasLWSAlong_of_mem_omegaLimit`, `hasIFSPropertyAlong_of_mem_omegaLimit`):
  over possibly infinite discrete alphabets, LWS transfer passes through Vasisht–Das Theorem 4.1
  and assumes `Equicontinuous I.maps` (guarded by
  `γ = .localWeakSpecification → Equicontinuous I.maps` in the combined wrappers, while SP and
  shadowing transfer unconditionally).
-/

@[expose] public section

noncomputable section

open Filter Function Set SymbolicDynamics.FullShift Topology
open scoped Topology

namespace Papers.arxiv_2206_10511

/-! ### 1. Block-agreement and $\omega$-limit symbolic helpers -/

section SymbolicHelpers

private lemma ndsBlock_congr {X A : Type*} (f : A → X → X) {σ₁ σ₂ : ℕ → A} {n : ℕ}
    (h : ∀ r < n, σ₁ r = σ₂ r) : ndsBlock f σ₁ n = ndsBlock f σ₂ n := by
  induction n with | zero => rfl | succ n ih =>
    rw [ndsBlock_succ, ndsBlock_succ, ih fun r hr ↦ h r (Nat.lt_succ_of_lt hr),
      h n (Nat.lt_succ_self n)]

private lemma mem_omegaLimit_of_isTransitivePt {A : Type*} [TopologicalSpace A]
    {S : Subshift A ℕ} {t σ : ℕ → A}
    (ht : IsTransitivePt S t) (hσ : σ ∈ S) :
    MapClusterPt σ atTop (fun i : ℕ ↦ shift i t) := by
  simp only [mapClusterPt_iff_frequently, frequently_atTop]
  intro U hU M
  obtain ⟨V, hVU, hVopen, hσV⟩ := mem_nhds_iff.mp hU
  obtain ⟨I, u_set, hu_open, hsub⟩ := isOpen_pi_iff.mp hVopen σ hσV
  let N : ℕ := I.sup id + 1
  obtain ⟨k, hkM, hk⟩ := ht.2 (prefixWord σ N) ⟨σ, hσ, by simp⟩ M
  refine ⟨k, hkM, hVU (hsub fun i hi ↦ ?_)⟩
  have hget := (prefixWord_eq_iff.mp hk).2 i
    (by simpa [N] using Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  rw [show shift k t i = σ i by simpa using hget]
  exact (hu_open i hi).2

private lemma exists_shift_match_of_mem_omegaLimit {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] {t σ : ℕ → A}
    (hω : MapClusterPt σ atTop (fun i : ℕ ↦ shift i t)) (M K : ℕ) :
    ∃ ℓ ≥ M, ∀ r ≤ K, t (ℓ + r) = σ r := by
  simp only [mapClusterPt_iff_frequently, frequently_atTop] at hω
  have hU_open : IsOpen {τ : ℕ → A | ∀ r ≤ K, τ r = σ r} := by
    rw [show {τ : ℕ → A | ∀ r ≤ K, τ r = σ r} =
      ⋂ r ∈ Finset.range (K + 1), (fun τ : ℕ → A ↦ τ r) ⁻¹' {σ r} by ext τ; simp]
    exact isOpen_biInter_finset fun r _ ↦ (isOpen_discrete {σ r}).preimage (continuous_apply r)
  exact hω _ (hU_open.mem_nhds fun _ _ ↦ rfl) M

end SymbolicHelpers

/-! ### 2. Specification implies mixing (Proposition 3.4 & Remark 3.5) -/

section SpecificationMixing

/-- **Proposition 3.4 (`\label{prop spec mix}`)**: if `I` is a surjective generalized IFS and has
the specification property along `σ`, then `I.maps` is mixing along `σ`. -/
theorem GeneralizedIFS.IsSurjective.isMixingAlong_of_hasSpecificationAlong
    {X A : Type*} [PseudoMetricSpace X] [TopologicalSpace A]
    {I : GeneralizedIFS X A} (hsurj : I.IsSurjective) {σ : ℕ → A}
    (hsp : HasSpecificationAlong I.maps σ) : IsMixingAlong I.maps σ := by
  intro U V hU hUne hV hVne
  obtain ⟨u₀, hu₀⟩ := hUne
  obtain ⟨v₀, hv₀⟩ := hVne
  obtain ⟨ε₁, hε₁, hballU⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  obtain ⟨ε₂, hε₂, hballV⟩ := Metric.isOpen_iff.mp hV v₀ hv₀
  obtain ⟨N, hN⟩ := hsp (min ε₁ ε₂) (lt_min hε₁ hε₂)
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  obtain ⟨y₀, hy₀⟩ := surjective_ndsBlock hsurj σ n v₀
  let x_seq : Fin 2 → X := ![u₀, y₀]
  let j : Fin 2 → ℕ := ![0, n]
  let k : Fin 2 → ℕ := ![0, n]
  obtain ⟨x, hx0, hxi⟩ := hN 2 le_rfl x_seq j k rfl
    (fun m ↦ by fin_cases m <;> simp [j, k])
    (fun m hm ↦ by
      have hm0 : m = 0 := by omega
      subst hm0; simp [j, k]; omega)
  have hxU : x ∈ U := hballU (lt_of_lt_of_le hx0 (min_le_left _ _))
  have hxn : dist (ndsBlock I.maps σ n x) v₀ < min ε₁ ε₂ := by
    have h1 := hxi ⟨1, by omega⟩ n (by simp [j]) (by simp [k])
    simpa [x_seq, hy₀] using h1
  exact ⟨ndsBlock I.maps σ n x, mem_image_of_mem _ hxU,
    hballV (lt_of_lt_of_le hxn (min_le_right _ _))⟩

/-- **Proposition 3.4 (`\label{prop spec mix}`)**: a surjective generalized IFS with the global
specification property is mixing along every orbit `σ ∈ I.subshift`. -/
theorem GeneralizedIFS.IsSurjective.isMixingAlong_of_hasSpecification
    {X A : Type*} [PseudoMetricSpace X] [TopologicalSpace A]
    {I : GeneralizedIFS X A} (hsurj : I.IsSurjective) (hsp : I.HasSpecification) :
    ∀ σ ∈ I.subshift, IsMixingAlong I.maps σ :=
  fun σ hσ ↦ hsurj.isMixingAlong_of_hasSpecificationAlong (hsp σ hσ)

/-- Discrete `{0, 1}` metric on `Bool` inducing the discrete topology. -/
local instance instMetricSpaceBool : MetricSpace Bool :=
  have hemb : Topology.IsEmbedding (fun b : Bool ↦ if b then (1 : ℝ) else 0) :=
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      continuous_of_discreteTopology
      (by intro a b h; cases a <;> cases b <;> simp at h ⊢)
      fun s _ ↦ (s.toFinite.image _).isClosed).isEmbedding
  (MetricSpace.induced _ hemb.injective inferInstance).replaceTopology hemb.eq_induced

/-- **Remark 3.5(2) (`\label{Ex mix not spec}`)**: the constant-`false` generalized IFS on `Bool`
with full subshift `⊤`. -/
def constFalseIFS : GeneralizedIFS Bool Bool where
  maps := fun _ _ ↦ false
  continuous_maps := fun _ ↦ continuous_const
  subshift := ⊤

/-- **Remark 3.5(2)**: `constFalseIFS` has the specification property along every sequence, even
though its generating maps are not surjective. -/
theorem hasSpecification_constFalseIFS : constFalseIFS.HasSpecification := by
  intro σ _ ε hε
  refine ⟨1, fun s hs x_seq j k hj0 hjk hgap ↦ ?_⟩
  refine ⟨x_seq ⟨0, by omega⟩, by simpa using hε, fun m i hji hki ↦ ?_⟩
  have hm0 : ∀ (r : ℕ) (hr : r < s), 0 < r → 0 < j ⟨r, hr⟩ := by
    intro r
    induction r with
    | zero => intro _ h0; omega
    | succ r ih =>
      intro hr _
      rcases eq_or_ne r 0 with rfl | hr0
      · exact lt_of_le_of_lt (hj0.symm.le.trans (hjk ⟨0, by omega⟩)) (hgap 0 hr).1
      · exact lt_trans (ih (by omega) (Nat.pos_of_ne_zero hr0))
          (lt_of_le_of_lt (hjk ⟨r, by omega⟩) (hgap r hr).1)
  cases i with
  | zero =>
    have hm : m.1 = 0 := by
      by_contra hne
      have hpos := hm0 m.1 m.2 (Nat.pos_of_ne_zero hne)
      have hm_eq : (⟨m.1, m.2⟩ : Fin s) = m := rfl
      rw [hm_eq] at hpos
      exact Nat.not_lt_of_ge hji hpos
    have hm_eq : m = ⟨0, by omega⟩ := Fin.ext hm
    rw [hm_eq]
    simpa using hε
  | succ i =>
    have h1 : ndsBlock constFalseIFS.maps σ (i + 1) (x_seq ⟨0, by omega⟩) = false := rfl
    have h2 : ndsBlock constFalseIFS.maps σ (i + 1) (x_seq m) = false := rfl
    rw [h1, h2, dist_self]; exact hε

/-- **Remark 3.5(2)**: `constFalseIFS` is not mixing along `fun _ ↦ false`, demonstrating that
surjectivity cannot be omitted from Proposition 3.4. -/
theorem not_isMixingAlong_constFalseIFS :
    ¬ IsMixingAlong constFalseIFS.maps (fun _ ↦ false) := by
  intro hmix
  obtain ⟨N, hN⟩ := hmix univ {true} isOpen_univ univ_nonempty (isOpen_discrete _)
    (singleton_nonempty true)
  obtain ⟨y, ⟨x, _, hxy⟩, hy_true⟩ := hN (N + 1) (Nat.le_succ N)
  have hy_false : y = false := by rw [← hxy]; rfl
  rw [mem_singleton_iff, hy_false] at hy_true
  exact Bool.noConfusion hy_true

private lemma isometry_ndsBlock {X A : Type*} [PseudoMetricSpace X] {f : A → X → X}
    (hf : ∀ a, Isometry (f a)) (σ : ℕ → A) (n : ℕ) : Isometry (ndsBlock f σ n) := by
  induction n with
  | zero => exact isometry_id
  | succ n ih => exact (hf (σ n)).comp ih

/-- **Remark 3.5(1)**: any family of isometries on a metric space with at least two distinct
points fails `HasSpecificationAlong` along every sequence `σ`. -/
theorem not_hasSpecificationAlong_of_isometry {X A : Type*} [MetricSpace X]
    (hne : ∃ a b : X, a ≠ b) {f : A → X → X} (hf : ∀ a, Isometry (f a)) (σ : ℕ → A) :
    ¬ HasSpecificationAlong f σ := by
  intro hsp
  obtain ⟨a, b, hab⟩ := hne
  have hdist : 0 < dist a b := dist_pos.mpr hab
  obtain ⟨N, hN⟩ := hsp (dist a b / 2) (half_pos hdist)
  let x_seq : Fin 2 → X := ![a, b]
  let j : Fin 2 → ℕ := ![0, N + 1]
  let k : Fin 2 → ℕ := ![0, N + 1]
  obtain ⟨x, hx0, hxi⟩ := hN 2 le_rfl x_seq j k rfl
    (fun m ↦ by fin_cases m <;> simp [j, k])
    (fun m hm ↦ by
      have hm0 : m = 0 := by omega
      subst hm0; simp [j, k])
  have hxa : dist x a < dist a b / 2 := by simpa [x_seq] using hx0
  have hxb : dist x b < dist a b / 2 := by
    have h1 := hxi ⟨1, by omega⟩ (N + 1) (by simp [j]) (by simp [k])
    rw [(isometry_ndsBlock hf σ (N + 1)).dist_eq] at h1
    simpa [x_seq] using h1
  have htri : dist a b ≤ dist a x + dist x b := dist_triangle a x b
  rw [dist_comm a x] at htri
  linarith

/-- **Remark 3.5(1)**: the identity system on the compact metric space `AddCircle (1 : ℝ)` has no
specification property along any sequence. -/
theorem not_hasSpecificationAlong_addCircle_id {A : Type*} (σ : ℕ → A) :
    ¬ HasSpecificationAlong (fun (_ : A) (x : AddCircle (1 : ℝ)) ↦ x) σ := by
  refine not_hasSpecificationAlong_of_isometry ?_ (fun _ ↦ isometry_id) σ
  refine ⟨0, (↑(1 / 2 : ℝ) : AddCircle (1 : ℝ)), fun h ↦ ?_⟩
  have hnorm : ‖(↑(1 / 2 : ℝ) : AddCircle (1 : ℝ))‖ = 1 / 2 := by
    simpa using AddCircle.norm_half_period_eq (p := (1 : ℝ))
  rw [← h, norm_zero] at hnorm
  norm_num at hnorm

/-- Canonical Cantor metric on `ℕ → Bool` induced by `Exhaustion.natStandard`, whose topology
equals `Pi.topologicalSpace` definitionally. -/
local instance instMetricSpaceNatBool : MetricSpace (ℕ → Bool) :=
  Exhaustion.natStandard.cantorMetricSpace Bool

/-- **Remark 3.5(1) (`\label{Ex mix not spec}`)**: the run-spacing subshift on `Bool`, consisting
of all sequences `x : ℕ → Bool` in which every finite run of `a ≥ 1` consecutive `true`s
followed by `b ≥ 1` consecutive `false`s and then `true` satisfies `b ≥ a`. -/
def runSpacingSubshift : Subshift Bool ℕ where
  carrier := {x : ℕ → Bool |
    ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → b < a → ∀ k : ℕ,
      ¬ ((∀ r < a, x (k + r) = true) ∧ (∀ s < b, x (k + a + s) = false) ∧
        x (k + a + b) = true)}
  isClosed := by
    have heq : {x : ℕ → Bool |
        ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → b < a → ∀ k : ℕ,
          ¬ ((∀ r < a, x (k + r) = true) ∧ (∀ s < b, x (k + a + s) = false) ∧
            x (k + a + b) = true)} =
        ⋂ (a : ℕ) (b : ℕ) (_ : 1 ≤ a) (_ : 1 ≤ b) (_ : b < a) (k : ℕ),
          ((⋂ r ∈ Finset.range a, {x : ℕ → Bool | x (k + r) = true}) ∩
           ((⋂ s ∈ Finset.range b, {x : ℕ → Bool | x (k + a + s) = false}) ∩
            {x : ℕ → Bool | x (k + a + b) = true}))ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_inter_iff, Finset.mem_range]
    rw [heq]
    refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun k ↦ ?_
    refine IsOpen.isClosed_compl ((isOpen_biInter_finset fun r _ ↦ ?_).inter
      ((isOpen_biInter_finset fun s _ ↦ ?_).inter ?_))
    · exact (isOpen_discrete ({true} : Set Bool)).preimage
        (continuous_apply (k + r) : Continuous fun x : ℕ → Bool ↦ x (k + r))
    · exact (isOpen_discrete ({false} : Set Bool)).preimage
        (continuous_apply (k + a + s) : Continuous fun x : ℕ → Bool ↦ x (k + a + s))
    · exact (isOpen_discrete ({true} : Set Bool)).preimage
        (continuous_apply (k + a + b) : Continuous fun x : ℕ → Bool ↦ x (k + a + b))
  mapsTo g x hx a b ha hb hba k h :=
    hx a b ha hb hba (g + k)
      ⟨fun r hr ↦ by simpa [shift_apply, Nat.add_assoc] using h.1 r hr,
       fun s hs ↦ by simpa [shift_apply, Nat.add_assoc] using h.2.1 s hs,
       by simpa [shift_apply, Nat.add_assoc] using h.2.2⟩

/-- Definitional expansion of `runSpacingSubshift`. -/
theorem runSpacingSubshift_def :
    (runSpacingSubshift : Set (ℕ → Bool)) =
      {x : ℕ → Bool |
        ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → b < a → ∀ k : ℕ,
          ¬ ((∀ r < a, x (k + r) = true) ∧ (∀ s < b, x (k + a + s) = false) ∧
            x (k + a + b) = true)} := rfl

/-- Membership characterization for `runSpacingSubshift`. -/
@[simp, grind =]
theorem mem_runSpacingSubshift_iff {x : ℕ → Bool} :
    x ∈ runSpacingSubshift ↔
      ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → b < a → ∀ k : ℕ,
        ¬ ((∀ r < a, x (k + r) = true) ∧ (∀ s < b, x (k + a + s) = false) ∧
          x (k + a + b) = true) := Iff.rfl

private lemma prependWord_prefix_zeros_mem_runSpacingSubshift
    {x y : ℕ → Bool} (hx : x ∈ runSpacingSubshift) (hy : y ∈ runSpacingSubshift)
    {L n : ℕ} (hLn : 2 * L ≤ n) :
    PiNat.prependWord (prefixWord x L ++ List.replicate (n - L) false) y ∈
      runSpacingSubshift := by
  let w : List Bool := prefixWord x L ++ List.replicate (n - L) false
  have hw_len : w.length = n := by simp [w]; omega
  let z : ℕ → Bool := PiNat.prependWord w y
  have hz_lt_L : ∀ i < L, z i = x i := fun i hi ↦ by
    change PiNat.prependWord w y i = x i
    rw [PiNat.prependWord_apply_of_lt (by omega), List.getElem_append_left (by simp; omega)]
    simp
  have hz_mid : ∀ i, L ≤ i → i < n → z i = false := fun i hLi hin ↦ by
    change PiNat.prependWord w y i = false
    rw [PiNat.prependWord_apply_of_lt (by omega), List.getElem_append_right (by simp; omega)]
    simp
  have hz_ge_n : ∀ m : ℕ, z (n + m) = y m := fun m ↦ by
    change PiNat.prependWord w y (n + m) = y m
    rw [show n + m = w.length + m by omega, PiNat.prependWord_apply_length_add]
  have hnot_mid : ∀ i, z i = true → ¬ (L ≤ i ∧ i < n) := fun i hzi ⟨hLi, hin⟩ ↦ by
    rw [hz_mid i hLi hin] at hzi
    exact Bool.noConfusion hzi
  intro a b ha hb hba k ⟨h1, h0, h2⟩
  by_cases hkab : k + a + b < L
  · exact hx a b ha hb hba k
      ⟨fun r hr ↦ by rw [← hz_lt_L (k + r) (by omega)]; exact h1 r hr,
       fun s hs ↦ by rw [← hz_lt_L (k + a + s) (by omega)]; exact h0 s hs,
       by rw [← hz_lt_L (k + a + b) (by omega)]; exact h2⟩
  · have hkab_ge : n ≤ k + a + b := by
      by_contra hlt
      exact hnot_mid (k + a + b) h2 ⟨by omega, by omega⟩
    by_cases hkn : n ≤ k
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hkn
      exact hy a b ha hb hba k'
        ⟨fun r hr ↦ by
          rw [← hz_ge_n (k' + r), show n + (k' + r) = n + k' + r by omega]; exact h1 r hr,
         fun s hs ↦ by
          rw [← hz_ge_n (k' + a + s), show n + (k' + a + s) =
            n + k' + a + s by omega]; exact h0 s hs,
         by rw [← hz_ge_n (k' + a + b), show n + (k' + a + b) = n + k' + a + b by omega]; exact h2⟩
    · have hk_lt_L : k < L := by
        by_contra hge
        have hk0 : z k = true := by
          have h := h1 0 ha
          rwa [Nat.add_zero] at h
        exact hnot_mid k hk0 ⟨by omega, by omega⟩
      have hka_le_L : k + a ≤ L := by
        by_contra hgt
        have hL_true : z L = true := by
          have hr := h1 (L - k) (by omega)
          rwa [show k + (L - k) = L by omega] at hr
        exact hnot_mid L hL_true ⟨le_rfl, by omega⟩
      omega

/-- **Remark 3.5(1) (`\label{Ex mix not spec}`)**: the shift map on the compact metric subshift
`runSpacingSubshift` is topologically mixing along `fun _ ↦ ()`. -/
theorem isMixingAlong_runSpacingSubshift :
    IsMixingAlong
      (fun (_ : Unit) (z : runSpacingSubshift) ↦ ⟨shift 1 z.1, runSpacingSubshift.mapsTo 1 z.2⟩)
      (fun _ ↦ ()) := by
  let T : runSpacingSubshift → runSpacingSubshift :=
    fun u ↦ ⟨shift 1 u.1, runSpacingSubshift.mapsTo 1 u.2⟩
  change IsMixingAlong (fun _ : Unit ↦ T) (fun _ ↦ ())
  intro U V hU hUne hV hVne
  obtain ⟨z₁, hz₁U⟩ := hUne
  obtain ⟨z₂, hz₂V⟩ := hVne
  obtain ⟨U₀, hU₀open, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨V₀, hV₀open, rfl⟩ := isOpen_induced_iff.mp hV
  obtain ⟨I₁, u₁, hu₁, hsub₁⟩ := isOpen_pi_iff.mp hU₀open z₁.1 hz₁U
  obtain ⟨I₂, u₂, hu₂, hsub₂⟩ := isOpen_pi_iff.mp hV₀open z₂.1 hz₂V
  let L : ℕ := max (I₁.sup id + 1) (I₂.sup id + 1)
  refine ⟨2 * L, fun n hn ↦ ?_⟩
  let w : List Bool := prefixWord z₁.1 L ++ List.replicate (n - L) false
  have hw_len : w.length = n := by simp [w]; omega
  let z_seq : ℕ → Bool := PiNat.prependWord w z₂.1
  have hz_mem : z_seq ∈ runSpacingSubshift :=
    prependWord_prefix_zeros_mem_runSpacingSubshift z₁.2 z₂.2 hn
  let z : runSpacingSubshift := ⟨z_seq, hz_mem⟩
  have hzU : z ∈ Subtype.val ⁻¹' U₀ := by
    apply hsub₁
    intro i hi
    have hiL : i < L :=
      lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) (le_max_left _ _)
    have hget : z_seq i = z₁.1 i := by
      change PiNat.prependWord w z₂.1 i = z₁.1 i
      rw [PiNat.prependWord_apply_of_lt (by omega), List.getElem_append_left (by simp; omega)]
      simp
    change z_seq i ∈ u₁ i
    rw [hget]
    exact (hu₁ i hi).2
  have hshift_eq : shift n z_seq = z₂.1 := by
    ext m
    simp only [shift_apply, z_seq]
    rw [← hw_len, PiNat.prependWord_apply_length_add]
  have hblock_val : ∀ k : ℕ, (ndsBlock (fun _ : Unit ↦ T) (fun _ ↦ ()) k z).1 = shift k z.1 := by
    intro k
    induction k with
    | zero => ext r; simp
    | succ k ih =>
      rw [ndsBlock_succ, comp_apply]
      change shift 1 (ndsBlock (fun _ : Unit ↦ T) (fun _ ↦ ()) k z).1 = shift (k + 1) z.1
      rw [ih]
      ext r
      simp only [shift_apply]
      rw [show k + (1 + r) = k + 1 + r by omega]
  have hznV : ndsBlock (fun _ : Unit ↦ T) (fun _ ↦ ()) n z ∈ Subtype.val ⁻¹' V₀ := by
    apply hsub₂
    intro i hi
    change (ndsBlock (fun _ : Unit ↦ T) (fun _ ↦ ()) n z).1 i ∈ u₂ i
    rw [hblock_val n]
    change shift n z_seq i ∈ u₂ i
    rw [hshift_eq]
    exact (hu₂ i hi).2
  exact ⟨_, mem_image_of_mem _ hzU, hznV⟩

/-- **Remark 3.5(1) (`\label{Ex mix not spec}`)**: the shift map on `runSpacingSubshift` does not
have the specification property along `fun _ ↦ ()`, giving a conventional compact metric mixing
system without specification. -/
theorem not_hasSpecificationAlong_runSpacingSubshift :
    ¬ HasSpecificationAlong
      (fun (_ : Unit) (z : runSpacingSubshift) ↦ ⟨shift 1 z.1, runSpacingSubshift.mapsTo 1 z.2⟩)
      (fun _ ↦ ()) := by
  let T : runSpacingSubshift → runSpacingSubshift :=
    fun u ↦ ⟨shift 1 u.1, runSpacingSubshift.mapsTo 1 u.2⟩
  change ¬ HasSpecificationAlong (fun _ : Unit ↦ T) (fun _ ↦ ())
  intro hsp
  obtain ⟨N₀, hN₀⟩ := hsp (1 / 2) (by norm_num)
  let N : ℕ := N₀ + 1
  let a : ℕ := N + 1
  let x₁_seq : ℕ → Bool := PiNat.prependWord (List.replicate a true) (fun _ ↦ false)
  have hx₁_true : ∀ r < a, x₁_seq r = true := fun r hr ↦ by
    dsimp only [x₁_seq]
    rw [PiNat.prependWord_apply_of_lt (by simpa using hr)]
    simp
  have hx₁_false : ∀ r, a ≤ r → x₁_seq r = false := fun r hr ↦ by
    dsimp only [x₁_seq]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
    have hlen : a + d = (List.replicate a true).length + d := by simp
    rw [hlen]
    exact PiNat.prependWord_apply_length_add (List.replicate a true) (fun _ ↦ false) d
  have hx₁_mem : x₁_seq ∈ runSpacingSubshift := by
    intro a' b' ha' hb' hba' k ⟨h1, h0, h2⟩
    have hk_lt : k + a' + b' < a := by
      by_contra hge
      have hfalse := hx₁_false (k + a' + b') (by omega)
      rw [h2] at hfalse
      exact Bool.noConfusion hfalse
    have htrue := hx₁_true (k + a') (by omega)
    have hfalse := h0 0 hb'
    rw [Nat.add_zero, htrue] at hfalse
    exact Bool.noConfusion hfalse
  let x₂_seq : ℕ → Bool :=
    PiNat.prependWord (List.replicate (2 * N + 1) false ++ [true]) (fun _ ↦ false)
  have hx₂_at : x₂_seq (2 * N + 1) = true := by
    dsimp only [x₂_seq]
    rw [PiNat.prependWord_apply_of_lt (by simp), List.getElem_append_right (by simp)]
    simp
  have hx₂_eq_true : ∀ r : ℕ, x₂_seq r = true → r = 2 * N + 1 := by
    intro r hr
    by_cases hlt : r < (List.replicate (2 * N + 1) false ++ [true]).length
    · dsimp only [x₂_seq] at hr
      rw [PiNat.prependWord_apply_of_lt hlt] at hr
      simp only [List.length_append, List.length_replicate, List.length_singleton] at hlt
      by_cases hr_lt : r < 2 * N + 1
      · rw [List.getElem_append_left (by simpa using hr_lt), List.getElem_replicate] at hr
        exact Bool.noConfusion hr
      · omega
    · dsimp only [x₂_seq] at hr
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hlt)
      rw [PiNat.prependWord_apply_length_add] at hr
      exact Bool.noConfusion hr
  have hx₂_mem : x₂_seq ∈ runSpacingSubshift := by
    intro a' b' ha' hb' hba' k ⟨h1, _, h2⟩
    have hk1 := hx₂_eq_true (k + 0) (h1 0 ha')
    have hk2 := hx₂_eq_true (k + a' + b') h2
    omega
  let x₁ : runSpacingSubshift := ⟨x₁_seq, hx₁_mem⟩
  let x₂ : runSpacingSubshift := ⟨x₂_seq, hx₂_mem⟩
  let x_seq : Fin 2 → runSpacingSubshift := ![x₁, x₂]
  let j : Fin 2 → ℕ := ![0, 2 * N + 1]
  let k : Fin 2 → ℕ := ![N + 1, 2 * N + 1]
  obtain ⟨z, _, hzi⟩ := hN₀ 2 le_rfl x_seq j k rfl
    (fun m ↦ by fin_cases m <;> simp [j, k])
    (fun m hm ↦ by
      have hm0 : m = 0 := by omega
      subst hm0; simp [j, k, N]; omega)
  have hblock_val : ∀ (i : ℕ) (w : runSpacingSubshift),
      (ndsBlock (fun _ : Unit ↦ T) (fun _ ↦ ()) i w).1 = shift i w.1 := by
    intro i w
    induction i with
    | zero => ext r; simp
    | succ i ih =>
      rw [ndsBlock_succ, comp_apply]
      change shift 1 (ndsBlock (fun _ : Unit ↦ T) (fun _ ↦ ()) i w).1 = shift (i + 1) w.1
      rw [ih]
      ext r
      simp only [shift_apply]
      rw [show i + (1 + r) = i + 1 + r by omega]
  have hdist0 : ∀ (y w : runSpacingSubshift), dist y w < 1 / 2 → y.1 0 = w.1 0 := by
    intro y w hdw
    have hlt1 : Exhaustion.natStandard.cantorDist y.1 w.1 < (2 : ℝ) ^ (-(0 : ℤ)) := by
      have h1 : (2 : ℝ) ^ (-(0 : ℤ)) = 1 := by norm_num
      rw [h1]
      exact lt_trans hdw (by norm_num)
    exact (Exhaustion.natStandard.cantorDist_lt_pow_iff y.1 w.1 0).mp hlt1 0
      ((Exhaustion.mem_natStandard_iff 1 0).mpr Nat.zero_lt_one)
  have hz_eq_x₁ : ∀ i ≤ N + 1, z.1 i = x₁_seq i := by
    intro i hi
    have h1 := hzi ⟨0, by omega⟩ i (by simp [j]) (by simp [k]; omega)
    have h0 := hdist0 _ _ h1
    rw [hblock_val i z, hblock_val i (x_seq ⟨0, by omega⟩)] at h0
    simpa [x_seq, x₁] using h0
  have hz_at_end : z.1 (2 * N + 1) = true := by
    have h1 := hzi ⟨1, by omega⟩ (2 * N + 1) (by simp [j]) (by simp [k])
    have h0 := hdist0 _ _ h1
    rw [hblock_val (2 * N + 1) z, hblock_val (2 * N + 1) (x_seq ⟨1, by omega⟩)] at h0
    simpa [x_seq, x₂, hx₂_at] using h0
  let S : Finset ℕ := (Finset.range (N + 1)).filter (fun t ↦ z.1 ((N + 1) + t) = true)
  have hNS : N ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_succ_self N, ?_⟩
    rw [show (N + 1) + N = 2 * N + 1 by omega]
    exact hz_at_end
  let b : ℕ := S.min' ⟨N, hNS⟩
  have hb_mem : b ∈ S := Finset.min'_mem S ⟨N, hNS⟩
  simp only [S, Finset.mem_filter, Finset.mem_range] at hb_mem
  have hb_ne0 : b ≠ 0 := by
    intro hb0
    have hfalse := hz_eq_x₁ (N + 1) le_rfl
    rw [hb0, Nat.add_zero] at hb_mem
    rw [hb_mem.2, hx₁_false (N + 1) (by omega)] at hfalse
    exact Bool.noConfusion hfalse
  refine z.2 a b (by omega) (by omega) (by omega) 0 ⟨?_, ?_, ?_⟩
  · intro r hr
    rw [Nat.zero_add, hz_eq_x₁ r (by omega)]
    exact hx₁_true r hr
  · intro s hs
    have hs_not : s ∉ S := fun hsS ↦ Nat.not_lt_of_ge (Finset.min'_le S s hsS) hs
    simp only [S, Finset.mem_filter, Finset.mem_range] at hs_not
    have hs_lt : s < N + 1 := by omega
    have hne_true : ¬ z.1 ((N + 1) + s) = true := fun ht ↦ hs_not ⟨hs_lt, ht⟩
    rw [Nat.zero_add]
    exact Bool.eq_false_iff.mpr hne_true
  · rw [Nat.zero_add]
    exact hb_mem.2

end SpecificationMixing

/-! ### 3. Shift-limit invariance of specification and Devaney chaos
(Proposition 3.6 & Corollary 3.7) -/

section SpecificationTransfer

private lemma exists_spec_lift_of_mem_omegaLimit
    {X A : Type*} [PseudoMetricSpace X] [TopologicalSpace A] [DiscreteTopology A]
    {I : GeneralizedIFS X A} (hsurj : I.IsSurjective) {t σ : ℕ → A}
    (hω : MapClusterPt σ atTop (fun i : ℕ ↦ shift i t))
    {N s : ℕ} (hs : 2 ≤ s) (x_seq : Fin s → X) (j k : Fin s → ℕ)
    (hj0 : j ⟨0, by omega⟩ = 0) (hjk : ∀ m : Fin s, j m ≤ k m)
    (hgap : ∀ (m : ℕ) (hm : m + 1 < s),
      k ⟨m, by omega⟩ < j ⟨m + 1, hm⟩ ∧ N ≤ j ⟨m + 1, hm⟩ - k ⟨m, by omega⟩)
    {ε : ℝ} :
    ∃ (ℓ K : ℕ) (y_seq : Fin (s + 1) → X) (j' k' : Fin (s + 1) → ℕ),
      (∀ r ≤ K, t (ℓ + r) = σ r) ∧
      j' ⟨0, by omega⟩ = 0 ∧
      (∀ m' : Fin (s + 1), j' m' ≤ k' m') ∧
      (∀ (m' : ℕ) (hm' : m' + 1 < s + 1),
        k' ⟨m', by omega⟩ < j' ⟨m' + 1, hm'⟩ ∧ N ≤ j' ⟨m' + 1, hm'⟩ - k' ⟨m', by omega⟩) ∧
      ∀ x' : X,
        (∀ (m' : Fin (s + 1)) (i' : ℕ), j' m' ≤ i' → i' ≤ k' m' →
          dist (ndsBlock I.maps t i' x') (ndsBlock I.maps t i' (y_seq m')) < ε) →
        dist (ndsBlock I.maps t ℓ x') (x_seq ⟨0, by omega⟩) < ε ∧
          ∀ (m : Fin s) (i : ℕ), j m ≤ i → i ≤ k m →
            dist (ndsBlock I.maps σ i (ndsBlock I.maps t ℓ x'))
              (ndsBlock I.maps σ i (x_seq m)) < ε := by
  have hmono_k : Monotone k := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    have hstep : ∀ k_idx : ℕ, (hk_lt : a.1 + k_idx < s) → k a ≤ k ⟨a.1 + k_idx, hk_lt⟩ := by
      intro k_idx
      induction k_idx with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        exact (ih (by omega)).trans
          (le_of_lt (lt_of_lt_of_le (hgap (a.1 + d) hd).1 (hjk ⟨a.1 + d + 1, hd⟩)))
    have hb_eq : b = ⟨a.1 + d, by omega⟩ := Fin.ext hd
    rw [hb_eq]
    exact hstep d (by omega)
  let K : ℕ := k ⟨s - 1, by omega⟩
  obtain ⟨ℓ, hℓN, hmatch⟩ := exists_shift_match_of_mem_omegaLimit hω (N + 1) K
  choose y hy using fun m : Fin s ↦ surjective_ndsBlock hsurj t ℓ (x_seq m)
  let y_seq : Fin (s + 1) → X :=
    fun m' ↦ if h : m'.1 = 0 then y ⟨0, by omega⟩ else y ⟨m'.1 - 1, by omega⟩
  let j' : Fin (s + 1) → ℕ :=
    fun m' ↦ if h : m'.1 = 0 then 0 else j ⟨m'.1 - 1, by omega⟩ + ℓ
  let k' : Fin (s + 1) → ℕ :=
    fun m' ↦ if h : m'.1 = 0 then 0 else k ⟨m'.1 - 1, by omega⟩ + ℓ
  refine ⟨ℓ, K, y_seq, j', k', hmatch, ?_, ?_, ?_, ?_⟩
  · simp [j']
  · intro m'
    by_cases hm0 : m'.1 = 0
    · simp only [j', k', hm0, ↓reduceDIte, le_rfl]
    · simp only [j', k', hm0, ↓reduceDIte]
      exact Nat.add_le_add_right (hjk _) ℓ
  · intro m' hm'
    cases m' with
    | zero =>
      have h1 : (1 : ℕ) ≠ 0 := Nat.one_ne_zero
      simp only [j', k', h1, ↓reduceDIte, hj0, zero_add]
      omega
    | succ m =>
      have h1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
      have h2 : m + 1 + 1 ≠ 0 := Nat.succ_ne_zero (m + 1)
      obtain ⟨hg1, hg2⟩ := hgap m (by omega)
      simp only [j', k', h1, h2, ↓reduceDIte, Nat.add_sub_cancel]
      exact ⟨Nat.add_lt_add_right hg1 ℓ, by omega⟩
  · intro x' hxi'
    have hblock_eq : ∀ (m : Fin s) (i : ℕ), i ≤ k m →
        ndsBlock I.maps (shift ℓ t) i = ndsBlock I.maps σ i := by
      intro m i hik
      have hiK : i ≤ K := hik.trans (hmono_k (Nat.le_sub_one_of_lt m.2))
      exact ndsBlock_congr I.maps fun r hr ↦ hmatch r (le_of_lt (lt_of_lt_of_le hr hiK))
    have hshadow : ∀ (m : Fin s) (i : ℕ), j m ≤ i → i ≤ k m →
        dist (ndsBlock I.maps σ i (ndsBlock I.maps t ℓ x'))
          (ndsBlock I.maps σ i (x_seq m)) < ε := by
      intro m i hji hik
      have hsucc : (m.1 + 1) ≠ 0 := Nat.succ_ne_zero m.1
      have hfin : (⟨m.1 + 1 - 1, by omega⟩ : Fin s) = m := Fin.ext (Nat.add_sub_cancel m.1 1)
      have h1 := hxi' ⟨m.1 + 1, by omega⟩ (ℓ + i)
        (by simp only [j', hsucc, ↓reduceDIte, hfin]; omega)
        (by simp only [k', hsucc, ↓reduceDIte, hfin]; omega)
      simp only [y_seq, hsucc, ↓reduceDIte, hfin] at h1
      rw [ndsBlock_add, hblock_eq m i hik] at h1
      rw [ndsBlock_add, hblock_eq m i hik, hy m] at h1
      exact h1
    have hj0_le : j ⟨0, by omega⟩ ≤ 0 := le_of_eq hj0
    have hk0_ge : 0 ≤ k ⟨0, by omega⟩ := by
      have h := hjk ⟨0, by omega⟩
      rw [hj0] at h
      exact h
    have h0 := hshadow ⟨0, by omega⟩ 0 hj0_le hk0_ge
    exact ⟨by simpa using h0, hshadow⟩

/-- **Proposition 3.6 / Corollary 3.12 (`\label{prop tranSP}`)**: for a surjective generalized
IFS `I` over a discrete alphabet `A` (possibly infinite), if `I.maps` has the specification
property along `t` and `σ` lies in the $\omega$-limit set of `t`, then `I.maps` has the
specification property along `σ`. -/
theorem GeneralizedIFS.IsSurjective.hasSpecificationAlong_of_mem_omegaLimit
    {X A : Type*} [PseudoMetricSpace X] [TopologicalSpace A] [DiscreteTopology A]
    {I : GeneralizedIFS X A} (hsurj : I.IsSurjective) {t σ : ℕ → A}
    (ht : HasSpecificationAlong I.maps t)
    (hω : MapClusterPt σ atTop (fun i : ℕ ↦ shift i t)) :
    HasSpecificationAlong I.maps σ := fun ε hε ↦
  let ⟨N, hN⟩ := ht ε hε
  ⟨N, fun s hs x_seq j k hj0 hjk hgap ↦
    let ⟨ℓ, _, y_seq, j', k', _, hj'0, hj'k', hgap', hpost⟩ :=
      exists_spec_lift_of_mem_omegaLimit hsurj hω hs x_seq j k hj0 hjk hgap (ε := ε)
    let ⟨x', _, hxi'⟩ := hN (s + 1) (by omega) y_seq j' k' hj'0 hj'k' hgap'
    ⟨ndsBlock I.maps t ℓ x', hpost x' hxi'⟩⟩

/-- **Proposition 3.6 (`\label{prop tranSP}`)**: if `I` is a surjective generalized IFS over a
discrete alphabet `A` and has the specification property along a transitive point `t ∈ I.subshift`,
then `I` has the specification property along every `σ ∈ I.subshift`. -/
theorem GeneralizedIFS.IsSurjective.hasSpecification_of_hasSpecificationAlong_transitive
    {X A : Type*} [PseudoMetricSpace X] [TopologicalSpace A] [DiscreteTopology A]
    {I : GeneralizedIFS X A} (hsurj : I.IsSurjective) {t : ℕ → A}
    (ht_trans : IsTransitivePt I.subshift t) (ht_sp : HasSpecificationAlong I.maps t) :
    I.HasSpecification :=
  fun _ hσ ↦ hsurj.hasSpecificationAlong_of_mem_omegaLimit ht_sp
    (mem_omegaLimit_of_isTransitivePt ht_trans hσ)

/-- Specification along `σ` together with dense periodic points along `σ` yields strong
specification along `σ`. -/
theorem HasSpecificationAlong.hasStrongSpecificationAlong_of_dense_periodicPts
    {X A : Type*} [PseudoMetricSpace X] {f : A → X → X}
    (hf : ∀ a, Continuous (f a)) {σ : ℕ → A}
    (hsp : HasSpecificationAlong f σ)
    (hdense : Dense {x : X | ∃ p : ℕ, IsPeriodicAlong f σ p x}) :
    HasStrongSpecificationAlong f σ := by
  intro ε hε
  obtain ⟨N, hN⟩ := hsp (ε / 2) (half_pos hε)
  refine ⟨N, fun s hs x_seq j k hj0 hjk hgap ↦ ?_⟩
  obtain ⟨x₀, hx₀0, hx₀i⟩ := hN s hs x_seq j k hj0 hjk hgap
  let K : ℕ := k ⟨s - 1, by omega⟩
  have hcont : ∀ i ∈ Finset.range (K + 1), ContinuousAt (ndsBlock f σ i) x₀ :=
    fun i _ ↦ (continuous_ndsBlock hf σ i).continuousAt
  have hnbhd : ∀ᶠ x in 𝓝 x₀, ∀ i ∈ Finset.range (K + 1),
      dist (ndsBlock f σ i x) (ndsBlock f σ i x₀) < ε / 2 := by
    rw [eventually_all_finset]
    exact fun i hi ↦ (Metric.tendsto_nhds.mp (hcont i hi)) (ε / 2) (half_pos hε)
  obtain ⟨η, hη, hη_ball⟩ := Metric.eventually_nhds_iff.mp hnbhd
  obtain ⟨x, hx_ball, hper⟩ := Metric.dense_iff.mp hdense x₀ η hη
  refine ⟨x, hper, ?_, fun m i hjm hikm ↦ ?_⟩
  · have h0 := hη_ball hx_ball 0 (Finset.mem_range.mpr (Nat.succ_pos K))
    rw [ndsBlock_zero, id_eq, id_eq] at h0
    exact (dist_triangle x x₀ (x_seq ⟨0, by omega⟩)).trans_lt (by linarith)
  · have hkk : ∀ r (hr : r < s), k ⟨r, hr⟩ ≤ K := by
      suffices ∀ d r (hr : r < s), s - 1 - r = d → k ⟨r, hr⟩ ≤ K
        from fun r hr ↦ this _ r hr rfl
      intro d; induction d with
      | zero =>
        intro r hr hd
        have : r = s - 1 := by omega
        subst this; exact le_rfl
      | succ d ih =>
        intro r hr hd
        exact ((hgap r (by omega)).1.le.trans (hjk ⟨r + 1, by omega⟩)).trans
          (ih (r + 1) (by omega) (by omega))
    have hi_ball := hη_ball hx_ball i
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hikm.trans (hkk m.1 m.2))))
    exact (dist_triangle _ _ _).trans_lt (by linarith [hx₀i m i hjm hikm])

/-- **Proposition 3.6 (SSP)**: strong specification along a transitive point `t ∈ I.subshift`
implies global strong specification `I.HasStrongSpecification` whenever periodic points are dense
along each `σ ∈ I.subshift`. -/
theorem GeneralizedIFS.IsSurjective.hasStrongSpecification_of_hasStrongSpecificationAlong_transitive
    {X A : Type*} [PseudoMetricSpace X] [TopologicalSpace A] [DiscreteTopology A]
    {I : GeneralizedIFS X A} (hsurj : I.IsSurjective) {t : ℕ → A}
    (ht_trans : IsTransitivePt I.subshift t) (ht_ssp : HasStrongSpecificationAlong I.maps t)
    (hdense : ∀ σ ∈ I.subshift, Dense {x : X | ∃ p : ℕ, IsPeriodicAlong I.maps σ p x}) :
    I.HasStrongSpecification := by
  have ht_sp : HasSpecificationAlong I.maps t := fun ε hε ↦
    let ⟨N, hN⟩ := ht_ssp ε hε
    ⟨N, fun s hs x_seq j k hj0 hjk hgap ↦
      let ⟨x, _, hx0, hxi⟩ := hN s hs x_seq j k hj0 hjk hgap
      ⟨x, hx0, hxi⟩⟩
  exact fun σ hσ ↦ (hsurj.hasSpecification_of_hasSpecificationAlong_transitive ht_trans ht_sp σ hσ)
    |>.hasStrongSpecificationAlong_of_dense_periodicPts I.continuous_maps (hdense σ hσ)

/-- **Corollary 3.7**: if `I` is a surjective generalized IFS and has the strong specification
property along `σ`, then `I.maps` has Devaney chaos along `σ` (dense periodic points along `σ`
and topological transitivity along `σ`). -/
theorem GeneralizedIFS.IsSurjective.hasDevaneyChaosAlong_of_hasStrongSpecificationAlong
    {X A : Type*} [PseudoMetricSpace X] [TopologicalSpace A]
    {I : GeneralizedIFS X A} (hsurj : I.IsSurjective) {σ : ℕ → A}
    (hssp : HasStrongSpecificationAlong I.maps σ) : HasDevaneyChaosAlong I.maps σ := by
  have hsp : HasSpecificationAlong I.maps σ := fun ε hε ↦
    let ⟨N, hN⟩ := hssp ε hε
    ⟨N, fun s hs x_seq j k hj0 hjk hgap ↦
      let ⟨x, _, hx0, hxi⟩ := hN s hs x_seq j k hj0 hjk hgap
      ⟨x, hx0, hxi⟩⟩
  refine ⟨Metric.dense_iff.mpr fun x₀ ε hε ↦ ?_, ?_⟩
  · obtain ⟨N, hN⟩ := hssp ε hε
    let x_seq : Fin 2 → X := ![x₀, x₀]
    let j : Fin 2 → ℕ := ![0, N + 1]
    let k : Fin 2 → ℕ := ![0, N + 1]
    obtain ⟨x, hper, hx0, _⟩ := hN 2 le_rfl x_seq j k rfl
      (fun m ↦ by fin_cases m <;> simp [j, k])
      (fun m hm ↦ by
        have hm0 : m = 0 := by omega
        subst hm0; simp [j, k])
    exact ⟨x, by simpa [x_seq] using hx0, hper⟩
  · intro U V hU hUne hV hVne
    obtain ⟨N, hN⟩ := hsurj.isMixingAlong_of_hasSpecificationAlong hsp U V hU hUne hV hVne
    exact ⟨N + 1, Nat.succ_pos N, hN (N + 1) (Nat.le_succ N)⟩

end SpecificationTransfer

/-! ### 4. Equivalence of LWS and shadowing, and shift-limit transfer
(Proposition 3.9 & Corollaries 3.11–3.12) -/

section ShadowingAndLWS

/-- **Vasisht–Das Theorem 4.1 (Shadowing implies LWS)**: shadowing along `σ` implies repaired
local weak specification (`HasLWSAlong`) along `σ`. -/
theorem HasShadowingAlong.hasLWSAlong {X A : Type*} [PseudoMetricSpace X]
    {f : A → X → X} {σ : ℕ → A} (hshad : HasShadowingAlong f σ) :
    HasLWSAlong f σ := by
  intro ε hε
  obtain ⟨δ, hδ, htrace⟩ := hshad ε hε
  refine ⟨1, Nat.one_pos, δ, hδ, fun s hs x_seq n hn hjump ↦ ?_⟩
  let z : ℕ → X := fun j ↦
    let k := min (j / n) (s - 1)
    ndsBlock f (shift (k * n) σ) (j - k * n) (x_seq ⟨k, by omega⟩)
  have hz_pseudo : IsPseudoOrbitAlong f σ δ z := by
    intro j
    set k₁ := min (j / n) (s - 1)
    set k₂ := min ((j + 1) / n) (s - 1)
    rcases eq_or_ne k₁ k₂ with hEq | hNe
    · have hk₁_le : k₁ * n ≤ j :=
        Nat.le_trans (Nat.mul_le_mul_right n (min_le_left _ _)) (Nat.div_mul_le_self j n)
      have hstep : (j + 1) - k₁ * n = (j - k₁ * n) + 1 := by omega
      have hshift : shift (k₁ * n) σ (j - k₁ * n) = σ j := by
        simp only [shift_apply]; congr 1; omega
      have hk_eq : k₂ = k₁ := hEq.symm
      have hz1 : z (j + 1) = f (σ j) (z j) := by
        change ndsBlock f (shift (k₂ * n) σ) ((j + 1) - k₂ * n) (x_seq ⟨k₂, _⟩) =
          f (σ j) (ndsBlock f (shift (k₁ * n) σ) (j - k₁ * n) (x_seq ⟨k₁, _⟩))
        simp only [hk_eq, hstep, ndsBlock_succ, comp_apply, hshift]
      rw [hz1, dist_self]
      exact hδ
    · have hlt_mul : j < (j / n + 1) * n := by
        rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ j hn
      have hdiv_le : (j + 1) / n ≤ j / n + 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred hn]
        nlinarith [Nat.sub_add_cancel hn]
      have hdiv_ge : j / n ≤ (j + 1) / n := Nat.div_le_div_right (Nat.le_succ j)
      have hk₁_lt : k₁ < s - 1 := by omega
      have hk₁_eq : k₁ = j / n := by omega
      have hk₂_eq : k₂ = k₁ + 1 := by omega
      have hj_succ : j + 1 = (k₁ + 1) * n := by
        have h1 : (j + 1) / n = k₁ + 1 := by omega
        have h2 : (k₁ + 1) * n ≤ j + 1 := h1 ▸ Nat.div_mul_le_self (j + 1) n
        have h3 : j < (k₁ + 1) * n := hk₁_eq ▸ hlt_mul
        omega
      have hsub₁ : j - k₁ * n = n - 1 := by
        rw [Nat.add_mul, one_mul] at hj_succ; omega
      have hshift₁ : shift (k₁ * n) σ (n - 1) = σ j := by
        simp only [shift_apply]; congr 1
        rw [Nat.add_mul, one_mul] at hj_succ; omega
      have hblock_succ :
          ndsBlock f (shift (k₁ * n) σ) ((n - 1) + 1) (x_seq ⟨k₁, by omega⟩) =
            ndsBlock f (shift (k₁ * n) σ) n (x_seq ⟨k₁, by omega⟩) := by
        rw [Nat.sub_add_cancel hn]
      have hfz : f (σ j) (z j) =
          ndsBlock f (shift (k₁ * n) σ) n (x_seq ⟨k₁, by omega⟩) := by
        change f (σ j) (ndsBlock f (shift (k₁ * n) σ) (j - k₁ * n) (x_seq ⟨k₁, _⟩)) = _
        rw [hsub₁, ← hshift₁, ← hblock_succ, ndsBlock_succ, comp_apply]
      have hz1 : z (j + 1) = x_seq ⟨k₁ + 1, by omega⟩ := by
        change ndsBlock f (shift (k₂ * n) σ) ((j + 1) - k₂ * n) (x_seq ⟨k₂, _⟩) = _
        have hsub₂ : (j + 1) - k₂ * n = 0 := by rw [hk₂_eq, hj_succ, Nat.sub_self]
        simp only [hsub₂, ndsBlock_zero, id_eq]
        congr 1; exact Fin.ext hk₂_eq
      rw [hfz, hz1]
      exact hjump k₁ (by omega)
  obtain ⟨x, hx⟩ := htrace z hz_pseudo
  refine ⟨x, ?_, fun k hk j hkj1 hkj2 ↦ ?_⟩
  · have h0 := hx 0
    have hz0 : z 0 = x_seq ⟨0, by omega⟩ := by simp [z]
    simpa [hz0] using h0
  · have hdiv : j / n = k := by
      apply Nat.le_antisymm
      · rw [Nat.div_le_iff_le_mul_add_pred hn]
        nlinarith [show (k + 1) * n = k * n + n by ring, Nat.sub_add_cancel hn]
      · exact (Nat.le_div_iff_mul_le hn).mpr hkj1
    have hmin : min (j / n) (s - 1) = k := by
      rw [hdiv]; exact min_eq_left (Nat.le_sub_one_of_lt hk)
    have hzj : z j = ndsBlock f (shift (k * n) σ) (j - k * n) (x_seq ⟨k, hk⟩) := by
      dsimp only [z]; simp [hmin]
    simpa [hzj] using hx j

/-- Any family of continuous self-maps on a pseudometric space indexed by a finite alphabet is
equicontinuous. -/
theorem equicontinuous_of_finite {X A : Type*} [PseudoMetricSpace X] [Finite A]
    {f : A → X → X} (hf : ∀ a, Continuous (f a)) : Equicontinuous f := by
  have _ : Fintype A := Fintype.ofFinite A
  intro x₀ U hU
  obtain ⟨ε, hε, hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hU
  rcases isEmpty_or_nonempty A with hA | hA
  · exact Filter.Eventually.of_forall fun _ a ↦ isEmptyElim a
  · choose δ hδpos hδ using fun a : A ↦ Metric.continuous_iff.mp (hf a) x₀ ε hε
    let S : Finset A := Finset.univ
    have hSne : S.Nonempty := Finset.univ_nonempty
    refine Metric.nhds_basis_ball.mem_iff.mpr
      ⟨S.inf' hSne δ, (Finset.lt_inf'_iff hSne).mpr fun a _ ↦ hδpos a, fun x hx a ↦ ?_⟩
    rw [Metric.mem_ball] at hx
    refine hsub ?_
    change dist (f a x₀) (f a x) < ε
    rw [dist_comm]
    exact hδ a x (lt_of_lt_of_le hx (Finset.inf'_le δ (Finset.mem_univ a)))

private lemma uniformEquicontinuous_of_compact {X A : Type*} [MetricSpace X] [CompactSpace X]
    {f : A → X → X} (hequi : Equicontinuous f) :
    ∀ η > 0, ∃ δ > 0, ∀ (a : A) (u v : X), dist u v < δ → dist (f a u) (f a v) < η := by
  intro η hη
  have hpt : ∀ x₀ : X, ∃ δ > 0,
      ∀ u : X, dist u x₀ < δ → ∀ a : A, dist (f a u) (f a x₀) < η / 2 := by
    intro x₀
    obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (hequi x₀ {p | dist p.1 p.2 < η / 2} (Metric.uniformity_basis_dist.mem_of_mem (half_pos hη)))
    exact ⟨δ, hδ, fun u hu a ↦ by
      rw [dist_comm]; exact hsub (Metric.mem_ball.mpr hu) a⟩
  choose δ₀ hδ₀_pos hδ₀ using hpt
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ Metric.ball x (δ₀ x / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos (hδ₀_pos x))⟩)
  rcases t.eq_empty_or_nonempty with rfl | htne
  · refine ⟨1, zero_lt_one, fun _ u _ ↦ ?_⟩
    have hu := ht (mem_univ u)
    simp at hu
  · refine ⟨t.inf' htne (fun x ↦ δ₀ x / 2),
      (Finset.lt_inf'_iff htne).mpr fun x _ ↦ half_pos (hδ₀_pos x), fun a u v huv ↦ ?_⟩
    obtain ⟨c, hct, huc⟩ := mem_iUnion₂.mp (ht (mem_univ u))
    rw [Metric.mem_ball] at huc
    have huc' : dist u c < δ₀ c := lt_of_lt_of_le huc (half_le_self (hδ₀_pos c).le)
    have hvc' : dist v c < δ₀ c := by
      calc dist v c ≤ dist v u + dist u c := dist_triangle v u c
        _ = dist u v + dist u c := by rw [dist_comm]
        _ < t.inf' htne (fun x ↦ δ₀ x / 2) + δ₀ c / 2 := add_lt_add huv huc
        _ ≤ δ₀ c / 2 + δ₀ c / 2 := add_le_add_left (Finset.inf'_le _ hct) _
        _ = δ₀ c := add_halves _
    calc dist (f a u) (f a v) ≤ dist (f a u) (f a c) + dist (f a c) (f a v) :=
          dist_triangle _ _ _
      _ = dist (f a u) (f a c) + dist (f a v) (f a c) := by rw [dist_comm (f a c)]
      _ < η / 2 + η / 2 := add_lt_add (hδ₀ c u huc' a) (hδ₀ c v hvc' a)
      _ = η := add_halves η

private lemma exists_delta_pseudoOrbit_block {X A : Type*} [MetricSpace X] [CompactSpace X]
    {f : A → X → X} (hequi : Equicontinuous f) (σ : ℕ → A) (N : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (m : ℕ) (x : ℕ → X), IsPseudoOrbitAlong f σ δ x →
      ∀ r ≤ N, dist (ndsBlock f (shift m σ) r (x m)) (x (m + r)) < η := by
  induction N generalizing η with
  | zero =>
    refine ⟨1, zero_lt_one, fun m x _ r hr ↦ ?_⟩
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0; simpa using hη
  | succ N ih =>
    obtain ⟨δ₁, hδ₁, hunif⟩ := uniformEquicontinuous_of_compact hequi (η / 2) (half_pos hη)
    obtain ⟨δ₂, hδ₂, hih⟩ := ih (lt_min hδ₁ (half_pos hη))
    refine ⟨min δ₂ (η / 2), lt_min hδ₂ (half_pos hη), fun m x hx r hr ↦ ?_⟩
    have hx₂ : IsPseudoOrbitAlong f σ δ₂ x :=
      fun i ↦ lt_of_lt_of_le (hx i) (min_le_left _ _)
    rcases Nat.of_le_succ hr with hrN | rfl
    · exact lt_of_lt_of_le (hih m x hx₂ r hrN) ((min_le_right _ _).trans (half_le_self hη.le))
    · have hprev : dist (ndsBlock f (shift m σ) N (x m)) (x (m + N)) < δ₁ :=
        lt_of_lt_of_le (hih m x hx₂ N le_rfl) (min_le_left _ _)
      have hstep : dist (f (σ (m + N)) (x (m + N))) (x (m + N + 1)) < η / 2 :=
        lt_of_lt_of_le (hx (m + N)) (min_le_right _ _)
      rw [ndsBlock_succ, comp_apply, shift_apply, Nat.add_succ]
      calc dist (f (σ (m + N)) (ndsBlock f (shift m σ) N (x m))) (x (m + N + 1))
          ≤ dist (f (σ (m + N)) (ndsBlock f (shift m σ) N (x m))) (f (σ (m + N)) (x (m + N))) +
              dist (f (σ (m + N)) (x (m + N))) (x (m + N + 1)) := dist_triangle _ _ _
        _ < η / 2 + η / 2 := add_lt_add (hunif _ _ _ hprev) hstep
        _ = η := add_halves η

/-- **Vasisht–Das Theorem 4.1 (LWS implies shadowing)**: on a compact metric space `X`, repaired
local weak specification (`HasLWSAlong`) along `σ` implies shadowing (`HasShadowingAlong`) along
`σ` whenever `f` is equicontinuous. -/
theorem HasLWSAlong.hasShadowingAlong {X A : Type*} [MetricSpace X] [CompactSpace X]
    {f : A → X → X} (hequi : Equicontinuous f) {σ : ℕ → A} (hlws : HasLWSAlong f σ) :
    HasShadowingAlong f σ := by
  have hf_cont : ∀ a, Continuous (f a) := fun a ↦ hequi.continuous a
  intro ε hε
  obtain ⟨N, hN, δ₀, hδ₀, htrace⟩ := hlws (ε / 4) (by positivity)
  obtain ⟨δ, hδ, hblock⟩ := exists_delta_pseudoOrbit_block hequi σ N
    (lt_min hδ₀ (div_pos hε four_pos))
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have happrox : ∀ S : ℕ, ∃ y : X, ∀ j < (S + 1) * N, dist (ndsBlock f σ j y) (x j) < ε / 2 := by
    intro S
    let x_seq : Fin (S + 1) → X := fun k ↦ x (k.1 * N)
    obtain ⟨y, _, hyj⟩ := htrace (S + 1) (Nat.succ_pos S) x_seq N le_rfl fun k _ ↦ by
      have hb := hblock (k * N) x hx N le_rfl
      have hmul : k * N + N = (k + 1) * N := by ring
      rw [hmul] at hb
      exact lt_of_lt_of_le hb (min_le_left _ _)
    refine ⟨y, fun j hj ↦ ?_⟩
    set k := j / N
    have hk : k < S + 1 := (Nat.div_lt_iff_lt_mul hN).mpr hj
    have hkj1 : k * N ≤ j := Nat.div_mul_le_self j N
    have hkj2 : j < (k + 1) * N := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ j hN
    have h1 := hyj k hk j hkj1 hkj2
    have hmul : (k + 1) * N = k * N + N := by ring
    have hrem : j - k * N ≤ N := by omega
    have hb := hblock (k * N) x hx (j - k * N) hrem
    rw [Nat.add_sub_cancel' hkj1] at hb
    have h2 : dist (ndsBlock f (shift (k * N) σ) (j - k * N) (x (k * N))) (x j) < ε / 4 :=
      lt_of_lt_of_le hb (min_le_right δ₀ (ε / 4))
    calc dist (ndsBlock f σ j y) (x j)
        ≤ dist (ndsBlock f σ j y) (ndsBlock f (shift (k * N) σ) (j - k * N) (x (k * N))) +
            dist (ndsBlock f (shift (k * N) σ) (j - k * N) (x (k * N))) (x j) :=
          dist_triangle _ _ _
      _ < ε / 4 + ε / 4 := add_lt_add h1 h2
      _ = ε / 2 := by ring
  choose y_seq hy_seq using happrox
  obtain ⟨y, _, φ, hφ_mono, hφ_tendsto⟩ :=
    isCompact_univ.tendsto_subseq (x := y_seq) (fun _ ↦ mem_univ _)
  refine ⟨y, fun i ↦ ?_⟩
  have hcont_i : Continuous (fun z : X ↦ dist (ndsBlock f σ i z) (x i)) :=
    Continuous.dist (continuous_ndsBlock hf_cont σ i) continuous_const
  have htend : Tendsto (fun m : ℕ ↦ dist (ndsBlock f σ i (y_seq (φ m))) (x i)) atTop
      (𝓝 (dist (ndsBlock f σ i y) (x i))) :=
    (hcont_i.tendsto y).comp hφ_tendsto
  have hle : dist (ndsBlock f σ i y) (x i) ≤ ε / 2 := by
    refine le_of_tendsto htend (eventually_atTop.mpr ⟨i, fun m hm ↦ ?_⟩)
    have hφm : i ≤ φ m := hm.trans (hφ_mono.id_le m)
    have hi_lt : i < (φ m + 1) * N := by
      have h1 : i + 1 ≤ φ m + 1 := Nat.succ_le_succ hφm
      have h2 : (φ m + 1) * 1 ≤ (φ m + 1) * N := Nat.mul_le_mul_left _ hN
      omega
    exact (hy_seq (φ m) i hi_lt).le
  linarith

/-- **Vasisht–Das Theorem 4.1**: on a compact metric space `X`, repaired local weak specification
along `σ` is equivalent to the shadowing property along `σ` for any equicontinuous family `f`. -/
theorem hasLWSAlong_iff_hasShadowingAlong {X A : Type*} [MetricSpace X] [CompactSpace X]
    {f : A → X → X} (hequi : Equicontinuous f) (σ : ℕ → A) :
    HasLWSAlong f σ ↔ HasShadowingAlong f σ :=
  ⟨HasLWSAlong.hasShadowingAlong hequi, HasShadowingAlong.hasLWSAlong⟩

/-- **Proposition 3.9 / Corollary 3.12 (`\label{prop shadowing}`)**: on a compact metric space
`X`, if `I` is a surjective generalized IFS over a discrete alphabet `A` (possibly infinite),
`HasShadowingAlong I.maps t`, and `σ` lies in the $\omega$-limit set of `t`, then
`HasShadowingAlong I.maps σ`. -/
theorem GeneralizedIFS.IsSurjective.hasShadowingAlong_of_mem_omegaLimit
    {X A : Type*} [MetricSpace X] [CompactSpace X] [TopologicalSpace A] [DiscreteTopology A]
    {I : GeneralizedIFS X A} (hsurj : I.IsSurjective) {t σ : ℕ → A}
    (ht : HasShadowingAlong I.maps t)
    (hω : MapClusterPt σ atTop (fun i : ℕ ↦ shift i t)) :
    HasShadowingAlong I.maps σ := by
  intro ε hε
  obtain ⟨δ, hδ, htrace⟩ := ht (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have happrox : ∀ n : ℕ, ∃ y : X, ∀ r ≤ n, dist (ndsBlock I.maps σ r y) (x r) < ε / 2 := by
    intro n
    obtain ⟨L, hL1, hmatch⟩ := exists_shift_match_of_mem_omegaLimit hω 1 n
    obtain ⟨x_under, hx_under⟩ := surjective_ndsBlock hsurj t L (x 0)
    let γ : ℕ → X := fun i ↦
      if i < L then ndsBlock I.maps t i x_under
      else if i ≤ L + n then x (i - L)
      else ndsBlock I.maps (shift (L + n) t) (i - (L + n)) (x n)
    have hγ : IsPseudoOrbitAlong I.maps t δ γ := by
      intro i
      by_cases hi1 : i + 1 < L
      · have hi0 : i < L := by omega
        simp only [γ, hi1, hi0, ↓reduceIte, ndsBlock_succ, comp_apply, dist_self]
        exact hδ
      · by_cases hi2 : i + 1 = L
        · have hi0 : i < L := by omega
          have hnL : ¬ L < L := lt_irrefl L
          have hleL : L ≤ L + n := Nat.le_add_right L n
          have hstep : I.maps (t i) (ndsBlock I.maps t i x_under) = x 0 := by
            change (I.maps (t i) ∘ ndsBlock I.maps t i) x_under = x 0
            rw [← ndsBlock_succ, hi2, hx_under]
          simp only [γ, hi0, hi2, hnL, hleL, ↓reduceIte, Nat.sub_self, hstep, dist_self]
          exact hδ
        · by_cases hi3 : i < L + n
          · have hgeL : ¬ i < L := by omega
            have hgeL1 : ¬ i + 1 < L := by omega
            have hle1 : i ≤ L + n := by omega
            have hle2 : i + 1 ≤ L + n := by omega
            let r := i - L
            have hrn : r ≤ n := by omega
            have hti : t i = σ r := by rw [← hmatch r hrn]; congr 1; omega
            have hsub1 : i + 1 - L = r + 1 := by omega
            simp only [γ, hgeL, hgeL1, hle1, hle2, ↓reduceIte, hti, hsub1]
            exact hx r
          · by_cases hi4 : i = L + n
            · subst hi4
              simp only [γ, show ¬ L + n < L by omega, show ¬ L + n + 1 < L by omega, le_rfl,
                show ¬ L + n + 1 ≤ L + n by omega, ↓reduceIte, Nat.add_sub_cancel_left,
                ndsBlock_one, shift_apply, add_zero, dist_self]
              exact hδ
            · have hsub : i + 1 - (L + n) = (i - (L + n)) + 1 := by omega
              have hsh : shift (L + n) t (i - (L + n)) = t i := by
                simp only [shift_apply]; congr 1; omega
              simp only [γ, show ¬ i < L by omega, show ¬ i + 1 < L by omega,
                show ¬ i ≤ L + n by omega, show ¬ i + 1 ≤ L + n by omega, ↓reduceIte, hsub,
                ndsBlock_succ, comp_apply, hsh, dist_self]
              exact hδ
    obtain ⟨z_n, hz_n⟩ := htrace γ hγ
    refine ⟨ndsBlock I.maps t L z_n, fun r hr ↦ ?_⟩
    have hcongr : ndsBlock I.maps (shift L t) r = ndsBlock I.maps σ r :=
      ndsBlock_congr I.maps fun j hj ↦ hmatch j (le_of_lt (lt_of_lt_of_le hj hr))
    have h1 := hz_n (L + r)
    simp only [γ, show ¬ L + r < L by omega, show L + r ≤ L + n by omega, ↓reduceIte,
      Nat.add_sub_cancel_left] at h1
    rw [ndsBlock_add, hcongr] at h1
    exact h1
  choose y_seq hy_seq using happrox
  obtain ⟨y, _, φ, hφ_mono, hφ_tendsto⟩ :=
    isCompact_univ.tendsto_subseq (x := y_seq) (fun _ ↦ mem_univ _)
  refine ⟨y, fun r ↦ ?_⟩
  have hcont_r : Continuous (fun z : X ↦ dist (ndsBlock I.maps σ r z) (x r)) :=
    Continuous.dist (continuous_ndsBlock I.continuous_maps σ r) continuous_const
  have htend : Tendsto (fun k : ℕ ↦ dist (ndsBlock I.maps σ r (y_seq (φ k))) (x r)) atTop
      (𝓝 (dist (ndsBlock I.maps σ r y) (x r))) :=
    (hcont_r.tendsto y).comp hφ_tendsto
  have hle : dist (ndsBlock I.maps σ r y) (x r) ≤ ε / 2 := by
    refine le_of_tendsto htend (eventually_atTop.mpr ⟨r, fun k hk ↦ ?_⟩)
    exact (hy_seq (φ k) r (hk.trans (hφ_mono.id_le k))).le
  linarith

/-- **Proposition 3.9 (`\label{prop shadowing}`)**: on a compact metric space `X`, if `I` is a
surjective generalized IFS over a discrete alphabet `A` and has shadowing along a transitive point
`t ∈ I.subshift`, then `I` has shadowing along every `σ ∈ I.subshift`. -/
theorem GeneralizedIFS.IsSurjective.hasShadowing_of_hasShadowingAlong_transitive
    {X A : Type*} [MetricSpace X] [CompactSpace X] [TopologicalSpace A] [DiscreteTopology A]
    {I : GeneralizedIFS X A} (hsurj : I.IsSurjective) {t : ℕ → A}
    (ht_trans : IsTransitivePt I.subshift t) (ht_shad : HasShadowingAlong I.maps t) :
    I.HasShadowing :=
  fun _ hσ ↦ hsurj.hasShadowingAlong_of_mem_omegaLimit ht_shad
    (mem_omegaLimit_of_isTransitivePt ht_trans hσ)

/-- **Corollary 3.11 / Corollary 3.12 (LWS)**: on a compact metric space `X`, for a surjective
generalized IFS `I` over a discrete alphabet `A` with equicontinuous generating maps, LWS along
`t` transfers to any `σ` in the $\omega$-limit set of `t`. -/
theorem GeneralizedIFS.IsSurjective.hasLWSAlong_of_mem_omegaLimit
    {X A : Type*} [MetricSpace X] [CompactSpace X] [TopologicalSpace A] [DiscreteTopology A]
    {I : GeneralizedIFS X A} (hsurj : I.IsSurjective) (hequi : Equicontinuous I.maps)
    {t σ : ℕ → A} (ht_lws : HasLWSAlong I.maps t)
    (hω : MapClusterPt σ atTop (fun i : ℕ ↦ shift i t)) :
    HasLWSAlong I.maps σ :=
  (hsurj.hasShadowingAlong_of_mem_omegaLimit (ht_lws.hasShadowingAlong hequi) hω).hasLWSAlong

/-- **Corollary 3.11**: on a compact metric space `X`, if `I` is a surjective generalized IFS
over a finite discrete alphabet `A` and has LWS along a transitive point `t ∈ I.subshift`, then
`I` has LWS along every `σ ∈ I.subshift`. -/
theorem GeneralizedIFS.IsSurjective.hasLWS_of_hasLWSAlong_transitive
    {X A : Type*} [MetricSpace X] [CompactSpace X] [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] {I : GeneralizedIFS X A} (hsurj : I.IsSurjective) {t : ℕ → A}
    (ht_trans : IsTransitivePt I.subshift t) (ht_lws : HasLWSAlong I.maps t) :
    I.HasLWS :=
  fun _ hσ ↦ hsurj.hasLWSAlong_of_mem_omegaLimit (equicontinuous_of_finite I.continuous_maps)
    ht_lws (mem_omegaLimit_of_isTransitivePt ht_trans hσ)

/-- **Corollary 3.12**: for a surjective generalized IFS over an arbitrary discrete alphabet `A`
(possibly infinite) on a compact metric space `X`, each property `γ ∈ {SP, LWS, shadowing}`
transfers from `t` to every `σ` in the $\omega$-limit set of `t` (assuming `Equicontinuous I.maps`
in the `.localWeakSpecification` case, while `.specification` and `.shadowing` are
unconditional). -/
theorem GeneralizedIFS.IsSurjective.hasIFSPropertyAlong_of_mem_omegaLimit
    {X A : Type*} [MetricSpace X] [CompactSpace X] [TopologicalSpace A] [DiscreteTopology A]
    {I : GeneralizedIFS X A} (hsurj : I.IsSurjective) {t σ : ℕ → A}
    (hω : MapClusterPt σ atTop (fun i : ℕ ↦ shift i t))
    {γ : IFSProperty} (hequi : γ = .localWeakSpecification → Equicontinuous I.maps)
    (hγ : γ ≠ .strongSpecification)
    (ht : HasIFSPropertyAlong I.maps t γ) :
    HasIFSPropertyAlong I.maps σ γ := by
  cases γ with
  | specification => exact hsurj.hasSpecificationAlong_of_mem_omegaLimit ht hω
  | strongSpecification => exact absurd rfl hγ
  | localWeakSpecification => exact hsurj.hasLWSAlong_of_mem_omegaLimit (hequi rfl) ht hω
  | shadowing => exact hsurj.hasShadowingAlong_of_mem_omegaLimit ht hω

/-- **Corollary 3.12 (all `γ ∈ Γ`)**: for a surjective generalized IFS over an arbitrary discrete
alphabet `A` on a compact metric space `X`, every `γ : IFSProperty` (including
`.strongSpecification` when periodic points are dense along `σ`, and `.localWeakSpecification` when
`I.maps` is equicontinuous) transfers from `t` to every `σ` in the $\omega$-limit set of `t`. -/
theorem GeneralizedIFS.IsSurjective.hasIFSPropertyAlong_of_mem_omegaLimit_of_dense_periodicPts
    {X A : Type*} [MetricSpace X] [CompactSpace X] [TopologicalSpace A] [DiscreteTopology A]
    {I : GeneralizedIFS X A} (hsurj : I.IsSurjective) {t σ : ℕ → A}
    (hω : MapClusterPt σ atTop (fun i : ℕ ↦ shift i t))
    (hdense : Dense {x : X | ∃ p : ℕ, IsPeriodicAlong I.maps σ p x})
    (γ : IFSProperty) (hequi : γ = .localWeakSpecification → Equicontinuous I.maps)
    (ht : HasIFSPropertyAlong I.maps t γ) :
    HasIFSPropertyAlong I.maps σ γ := by
  cases γ with
  | strongSpecification =>
    have ht_sp : HasSpecificationAlong I.maps t := fun ε hε ↦
      let ⟨N, hN⟩ := ht ε hε
      ⟨N, fun s hs x_seq j k hj0 hjk hgap ↦
        let ⟨x, _, hx0, hxi⟩ := hN s hs x_seq j k hj0 hjk hgap; ⟨x, hx0, hxi⟩⟩
    exact (hsurj.hasSpecificationAlong_of_mem_omegaLimit ht_sp hω)
      |>.hasStrongSpecificationAlong_of_dense_periodicPts I.continuous_maps hdense
  | _ => exact hsurj.hasIFSPropertyAlong_of_mem_omegaLimit hω hequi (by simp) ht

end ShadowingAndLWS

end Papers.arxiv_2206_10511
