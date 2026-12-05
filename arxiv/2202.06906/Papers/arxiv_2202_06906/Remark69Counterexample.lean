module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Larki, "Exel-Pardo algebras of
   self-similar $k$-graphs", arXiv:2202.06906, https://arxiv.org/abs/2202.06906. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06906.SteinbergAlgebra
public import Papers.arxiv_2202_06906.ZappaSzep
public import Papers.arxiv_2202_06906.CuntzKriegerUniqueness
import all Papers.arxiv_2202_06906.Defs
import all Papers.arxiv_2202_06906.SteinbergGroupoid
import all Papers.arxiv_2202_06906.SteinbergTopology
import all Papers.arxiv_2202_06906.CuntzKriegerUniqueness
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Finset.Union

/-!
# Remark 6.9 Counterexample (Binary Odometer) and Sharp Repair

In Remark 6.9 (`main.tex:671-675`) of Hossein Larki, *Exel-Pardo algebras of self-similar
$k$-graphs* (`arXiv:2202.06906v1`), the paper defines the groupoid $1$-cocycle
$$c : \mathcal{G}_{G, \Lambda} \to \Gamma := Q(\mathbb{N}^k, G) \rtimes_{\mathcal{T}} \mathbb{Z}^k,
\qquad c(x; \gamma; y) := \gamma,$$
and asserts (citing `[cla18, Proposition 5.1]`) that $c$ induces a $\Gamma$-grading on
$A_R(\mathcal{G}_{G, \Lambda}) = \mathrm{EP}_R(G, \Lambda)$ with homogeneous components
$$A_\gamma := \mathrm{span}_R\{1_V : V \subseteq c^{-1}(\gamma)
  \text{ is a compact open bisection}\}.$$

However, `[cla18, Proposition 5.1]` requires the cocycle $c : \mathcal{G}_{G, \Lambda} \to \Gamma$
to be *continuous* (into discrete $\Gamma$, i.e. locally constant). Without continuity of $c$, the
submodules $A_\gamma$ fail in general to span $A_R(\mathcal{G}_{G, \Lambda})$, even for a
pseudo-free self-similar $1$-graph.

This module formalizes:
1. The Remark 6.9 candidate homogeneous submodules `SteinbergAlgebra.gammaHomogSubmodule`
   (`main.tex:673`), together with their unconditional graded multiplication and involution closure.
2. A genuine-carrier counterexample — the binary odometer self-similar $1$-graph
   $(G, \Lambda) = (\mathbb{Z}, \{0, 1\}^*)$ (`odometerKGraph`, `odometerSelfSimilar`,
   `odometerSelfSimilar_isPseudoFree`) — proving that `EPGroupoid.gammaCocycle` is not continuous
   into discrete $\Gamma$ (`not_continuous_gammaCocycle_odometer`) and that for every nontrivial
   commutative $*$-ring $R$, the basic indicator $1_{Z(\emptyset, 1, \emptyset)}$ does not lie in
   $\sum_{\gamma \in \Gamma} A_\gamma$ (`remark69_not_spanning_odometer`,
   `remark69_isEmpty_directSumDecomposition_odometer`), with an explicit non-vacuity witness over
   $R = \mathbb{Z}$ (`exists_nontrivial_pseudoFree_counterexample_remark69`).
3. The sharp repair (`gammaHomogSubmodule_directSumDecomposition_of_continuous`): whenever
   `EPGroupoid.gammaCocycle` is continuous into discrete $\Gamma$, the submodules
   `SteinbergAlgebra.gammaHomogSubmodule` do form a `DirectSum.Decomposition` ($\Gamma$-grading) of
   $A_R(\mathcal{G}_{G, \Lambda})$.
4. A concrete inhabited family (`trivialSelfSimilar`) where continuity holds, including on the same
   underlying $1$-graph `odometerKGraph` and group `Multiplicative ℤ`.
-/

namespace Papers.arxiv_2202_06906

open scoped BigOperators

universe u v w

public section

/-! ## Candidate $\Gamma$-homogeneous submodules from Remark 6.9 (`main.tex:673`) -/

namespace SteinbergAlgebra

variable {R : Type w} [CommRing R] [StarRing R]
variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ} {S : SelfSimilarKGraph G Γ} {hpf : S.IsPseudoFree}

variable (R S hpf)

/-- The Remark 6.9 candidate homogeneous component
$$A_\gamma := \mathrm{span}_R\{1_V : V \subseteq c^{-1}(\gamma)
  \text{ is a compact open bisection}\}$$
for $\gamma \in \Gamma = Q(\mathbb{N}^k, G) \rtimes_{\mathcal{T}} \mathbb{Z}^k$
(`main.tex:673`). -/
noncomputable def gammaHomogSubmodule (γ : TailSemidirect G k) :
    Submodule R (SteinbergAlgebra R S hpf) :=
  Submodule.span R
    { f : SteinbergAlgebra R S hpf |
      ∃ (V : Set (EPGroupoid S)) (hV : IsCompactOpenBisection S V),
        V ⊆ EPGroupoid.gammaCocycle ⁻¹' {γ} ∧
          f = indicatorBisection R S hpf V hV }

variable {R S hpf}

theorem indicatorBisection_mem_gammaHomogSubmodule {γ : TailSemidirect G k}
    {V : Set (EPGroupoid S)} (hV : IsCompactOpenBisection S V)
    (hsub : V ⊆ EPGroupoid.gammaCocycle ⁻¹' {γ}) :
    indicatorBisection R S hpf V hV ∈ gammaHomogSubmodule R S hpf γ :=
  Submodule.subset_span ⟨V, hV, hsub, rfl⟩

/-- Every element of `gammaHomogSubmodule R S hpf γ` is supported in
`EPGroupoid.gammaCocycle ⁻¹' {γ}`. -/
theorem gammaCocycle_eq_of_mem_gammaHomogSubmodule {γ : TailSemidirect G k}
    {f : SteinbergAlgebra R S hpf} (hf : f ∈ gammaHomogSubmodule R S hpf γ)
    {α : EPGroupoid S} (hα : f.val α ≠ 0) :
    α.gammaCocycle = γ := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨V, hV, hsub, rfl⟩
    by_contra hne
    have hnot : α ∉ V := fun hmem ↦ hne (hsub hmem)
    exact hα (by rw [indicatorBisection_val, Set.indicator_of_notMem hnot])
  | zero => exact absurd rfl hα
  | add x y _ _ ihx ihy =>
    by_cases hx : x.val α = 0
    · exact ihy (fun hy ↦ hα (by rw [add_val, hx, hy, add_zero]))
    · exact ihx hx
  | smul r x _ ih =>
    exact ih (fun hx ↦ hα (by rw [smul_val, hx, mul_zero]))

/-- The candidate homogeneous submodules satisfy $A_{\gamma_1} A_{\gamma_2} \subseteq
A_{\gamma_1 \gamma_2}$ unconditionally. -/
theorem mul_mem_gammaHomogSubmodule {γ₁ γ₂ : TailSemidirect G k}
    {f g : SteinbergAlgebra R S hpf}
    (hf : f ∈ gammaHomogSubmodule R S hpf γ₁)
    (hg : g ∈ gammaHomogSubmodule R S hpf γ₂) :
    f * g ∈ gammaHomogSubmodule R S hpf (γ₁ * γ₂) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨V, hV, hVsub, rfl⟩
    induction hg using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨W, hW, hWsub, rfl⟩
      rw [indicatorBisection_mul_indicatorBisection]
      refine indicatorBisection_mem_gammaHomogSubmodule (hV.mul hpf hW) ?_
      intro δ hδ
      rcases S.mem_bisectionMul_iff.mp hδ with ⟨α, hα, β, hβ, h, rfl⟩
      change (EPGroupoid.comp α β h).gammaCocycle = γ₁ * γ₂
      rw [EPGroupoid.gammaCocycle_comp, Set.mem_singleton_iff.mp (hVsub hα),
        Set.mem_singleton_iff.mp (hWsub hβ)]
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r y _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
  | smul r x _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih

/-- The candidate homogeneous submodules satisfy $A_\gamma^* \subseteq A_{\gamma^{-1}}$
unconditionally. -/
theorem star_mem_gammaHomogSubmodule {γ : TailSemidirect G k}
    {f : SteinbergAlgebra R S hpf} (hf : f ∈ gammaHomogSubmodule R S hpf γ) :
    star f ∈ gammaHomogSubmodule R S hpf γ⁻¹ := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨V, hV, hVsub, rfl⟩
    rw [star_indicatorBisection]
    refine indicatorBisection_mem_gammaHomogSubmodule hV.inv ?_
    rintro _ ⟨α, hα, rfl⟩
    change α.inv.gammaCocycle = γ⁻¹
    rw [EPGroupoid.gammaCocycle_inv, Set.mem_singleton_iff.mp (hVsub hα)]
  | zero => rw [star_zero]; exact Submodule.zero_mem _
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [star_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul r x _ ih => rw [star_smul]; exact Submodule.smul_mem _ (star r) ih

end SteinbergAlgebra

/-! ## Binary odometer counterexample to Remark 6.9 (`main.tex:671-675`) -/

/-- The finite set of all binary words (`List Bool`) of length `n`. -/
def odometerWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 =>
    (odometerWords n).image (fun w ↦ false :: w) ∪ (odometerWords n).image (fun w ↦ true :: w)

theorem mem_odometerWords {n : ℕ} {w : List Bool} :
    w ∈ odometerWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp [odometerWords]
  | succ n ih =>
    simp only [odometerWords, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [hu]
    · intro hw
      cases w with
      | nil => simp at hw
      | cons b u =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hw
        cases b
        · exact Or.inl ⟨u, hw, rfl⟩
        · exact Or.inr ⟨u, hw, rfl⟩

/-- The single-vertex binary rose $1$-graph $\Lambda = \{0, 1\}^*$ (`List Bool`) with path
concatenation `++` and degree $d(w)(0) = |w|$. -/
def odometerKGraph : KGraph 1 (List Bool) where
  r _ := []
  s _ := []
  d w _ := w.length
  comp u v := u ++ v
  d_r _ := by funext _; rfl
  d_s _ := by funext _; rfl
  r_of_d_eq_zero {v} hv := by
    have hlen : v.length = 0 := congrFun hv 0
    exact (List.eq_nil_of_length_eq_zero hlen).symm
  s_of_d_eq_zero {v} hv := by
    have hlen : v.length = 0 := congrFun hv 0
    exact (List.eq_nil_of_length_eq_zero hlen).symm
  r_comp _ := rfl
  s_comp _ := rfl
  d_comp _ := by funext _; exact List.length_append
  comp_assoc _ _ := List.append_assoc _ _ _
  r_comp_self _ := List.nil_append _
  comp_s_self _ := List.append_nil _
  unique_factorization w m n h := by
    have hlen : w.length = m 0 + n 0 := congrFun h 0
    refine ⟨(w.take (m 0), w.drop (m 0)), ⟨rfl, ?_, ?_, List.take_append_drop (m 0) w⟩, ?_⟩
    · funext i; fin_cases i
      change (w.take (m 0)).length = m 0
      rw [List.length_take]; omega
    · funext i; fin_cases i
      change (w.drop (m 0)).length = n 0
      rw [List.length_drop]; omega
    · rintro ⟨u, v⟩ ⟨_, hdu, _, hcomp⟩
      have hu : u.length = m 0 := congrFun hdu 0
      apply Prod.ext
      · rw [← hcomp, ← hu, List.take_left]
      · rw [← hcomp, ← hu, List.drop_left]
  rowSlice v n := if v = [] then odometerWords (n 0) else ∅
  mem_rowSlice {v n μ} := by
    by_cases hv : v = []
    · subst hv
      simp only [↓reduceIte, mem_odometerWords]
      constructor
      · intro hlen
        exact ⟨by funext _; rfl, trivial, by funext i; fin_cases i; exact hlen⟩
      · rintro ⟨_, _, hd⟩
        exact congrFun hd 0
    · simp only [hv, ↓reduceIte, Finset.notMem_empty, false_iff]
      rintro ⟨hdv, _, _⟩
      exact hv (List.eq_nil_of_length_eq_zero (congrFun hdv 0))
  rowSlice_nonempty {v} hv n := by
    have hv0 : v = [] := List.eq_nil_of_length_eq_zero (congrFun hv 0)
    subst hv0
    refine ⟨List.replicate (n 0) false, ?_⟩
    simp [mem_odometerWords]

/-- Little-endian binary addition of $m \in \mathbb{Z}$ on finite binary words (`List Bool`):
the standard binary odometer action on $\{0, 1\}^*$. -/
def odometerActAux (m : ℤ) : List Bool → List Bool
  | [] => []
  | b :: w =>
    let s : ℤ := m + if b then 1 else 0
    decide (s % 2 = 1) :: odometerActAux (s / 2) w

/-- Carry cocycle $\varphi(m, w) \in \mathbb{Z}$ for the binary odometer action on $\{0, 1\}^*$. -/
def odometerPhiAux (m : ℤ) : List Bool → ℤ
  | [] => m
  | b :: w =>
    let s : ℤ := m + if b then 1 else 0
    odometerPhiAux (s / 2) w

private theorem odometerActAux_zero (w : List Bool) : odometerActAux 0 w = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [odometerActAux, ih]

private theorem odometerPhiAux_zero (w : List Bool) : odometerPhiAux 0 w = 0 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [odometerPhiAux, ih]

private theorem odometer_carry_step (m n : ℤ) (b : Bool) :
    let s₁ : ℤ := n + if b then 1 else 0
    let b₁ : Bool := decide (s₁ % 2 = 1)
    let s₂ : ℤ := m + if b₁ then 1 else 0
    let s : ℤ := m + n + if b then 1 else 0
    s % 2 = s₂ % 2 ∧ s / 2 = s₂ / 2 + s₁ / 2 := by
  dsimp only
  cases b <;> by_cases h : (n + 1) % 2 = 1 <;> by_cases h0 : n % 2 = 1 <;> simp [h, h0] <;> omega

private theorem odometerActAux_add (m n : ℤ) (w : List Bool) :
    odometerActAux (m + n) w = odometerActAux m (odometerActAux n w) := by
  induction w generalizing m n with
  | nil => rfl
  | cons b w ih =>
    simp only [odometerActAux]
    have hstep := odometer_carry_step m n b
    dsimp only at hstep
    rw [hstep.1, hstep.2, ih]

private theorem odometerPhiAux_add (m n : ℤ) (w : List Bool) :
    odometerPhiAux (m + n) w = odometerPhiAux m (odometerActAux n w) + odometerPhiAux n w := by
  induction w generalizing m n with
  | nil => rfl
  | cons b w ih =>
    simp only [odometerPhiAux, odometerActAux]
    have hstep := odometer_carry_step m n b
    dsimp only at hstep
    rw [hstep.2, ih]

private theorem odometerActAux_length (m : ℤ) (w : List Bool) :
    (odometerActAux m w).length = w.length := by
  induction w generalizing m with
  | nil => rfl
  | cons b w ih => simp [odometerActAux, ih]

private theorem odometerActAux_append (m : ℤ) (u v : List Bool) :
    odometerActAux m (u ++ v) =
      odometerActAux m u ++ odometerActAux (odometerPhiAux m u) v := by
  induction u generalizing m with
  | nil => rfl
  | cons b u ih => simp [odometerActAux, odometerPhiAux, ih]

private theorem odometerPhiAux_append (m : ℤ) (u v : List Bool) :
    odometerPhiAux m (u ++ v) = odometerPhiAux (odometerPhiAux m u) v := by
  induction u generalizing m with
  | nil => rfl
  | cons b u ih => simp [odometerPhiAux, ih]

private theorem odometerActAux_eq_self_imp_zero {m : ℤ} {w : List Bool}
    (hact : odometerActAux m w = w) (hphi : odometerPhiAux m w = 0) : m = 0 := by
  induction w generalizing m with
  | nil => exact hphi
  | cons b w ih =>
    simp only [odometerActAux, List.cons.injEq] at hact
    simp only [odometerPhiAux] at hphi
    have hq : (m + if b then 1 else 0) / 2 = 0 := ih hact.2 hphi
    cases b
    · have hr : ¬ (m % 2 = 1) := by simpa using hact.1
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hq
      omega
    · have hr : (m + 1) % 2 = 1 := by simpa using hact.1
      simp only [↓reduceIte] at hq
      omega

private theorem odometerPhiAux_one_replicate_true (n : ℕ) :
    odometerPhiAux 1 (List.replicate n true) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    simpa [odometerPhiAux] using ih

private theorem odometerPhiAux_one_false_cons (w : List Bool) :
    odometerPhiAux 1 (false :: w) = 0 := by
  simpa [odometerPhiAux] using odometerPhiAux_zero w

/-- The binary odometer self-similar $1$-graph $(\mathbb{Z}, \{0, 1\}^*)$ packaged as a
`SelfSimilarKGraph (Multiplicative ℤ) odometerKGraph`. -/
def odometerSelfSimilar : SelfSimilarKGraph (Multiplicative ℤ) odometerKGraph where
  act g w := odometerActAux (Multiplicative.toAdd g) w
  phi g w := Multiplicative.ofAdd (odometerPhiAux (Multiplicative.toAdd g) w)
  one_act w := odometerActAux_zero w
  mul_act g h w := by
    change odometerActAux (Multiplicative.toAdd (g * h)) w = _
    rw [toAdd_mul]
    exact odometerActAux_add _ _ w
  d_act g w := by
    funext _
    exact odometerActAux_length _ w
  r_act _ _ := rfl
  s_act _ _ := rfl
  phi_mul g h w := by
    change Multiplicative.ofAdd (odometerPhiAux (Multiplicative.toAdd (g * h)) w) = _
    rw [toAdd_mul, odometerPhiAux_add, ofAdd_add]
  act_comp g {u v} _ := by
    change odometerActAux (Multiplicative.toAdd g) (u ++ v) = _
    exact odometerActAux_append _ u v
  phi_act_s _ _ := rfl
  phi_comp g {u v} _ := by
    change Multiplicative.ofAdd (odometerPhiAux (Multiplicative.toAdd g) (u ++ v)) = _
    rw [odometerPhiAux_append]
    rfl
  phi_vertex g {v} hv := by
    have hv0 : v = [] := List.eq_nil_of_length_eq_zero (congrFun hv 0)
    subst hv0
    exact ofAdd_toAdd g

/-- The binary odometer self-similar $1$-graph is pseudo-free (Definition 5.1, `main.tex:455-457`).
-/
theorem odometerSelfSimilar_isPseudoFree : odometerSelfSimilar.IsPseudoFree := by
  intro g w hact hphi
  have hphi' : odometerPhiAux (Multiplicative.toAdd g) w = 0 := by
    have h := congrArg Multiplicative.toAdd hphi
    simpa [odometerSelfSimilar] using h
  have hm : Multiplicative.toAdd g = 0 := odometerActAux_eq_self_imp_zero hact hphi'
  exact Multiplicative.toAdd.injective (by simpa using hm)

/-- The constant infinite path $b^\infty \in \Lambda^\infty$ in the binary rose `odometerKGraph`. -/
def odometerConstPath (b : Bool) : odometerKGraph.InfinitePath where
  seg m n := if m ≤ n then List.replicate (n 0 - m 0) b else []
  d_seg {m n} hmn := by
    simp only [hmn, ↓reduceIte]
    funext i; fin_cases i
    exact List.length_replicate
  s_seg_eq_r_seg _ _ := rfl
  comp_seg {m n l} hmn hnl := by
    have hml : m ≤ l := le_trans hmn hnl
    simp only [hmn, hnl, hml, ↓reduceIte]
    change List.replicate (n 0 - m 0) b ++ List.replicate (l 0 - n 0) b =
      List.replicate (l 0 - m 0) b
    rw [← List.replicate_add]
    congr 1
    have h1 : m 0 ≤ n 0 := hmn 0
    have h2 : n 0 ≤ l 0 := hnl 0
    omega
  seg_of_not_le {m n} hmn := by
    simp [hmn]

private theorem odometerConstPath_seg_zero (b : Bool) (n : Fin 1 → ℕ) :
    (odometerConstPath b).seg 0 n = List.replicate (n 0) b := by
  have h0 : (0 : Fin 1 → ℕ) ≤ n := fun _ ↦ Nat.zero_le _
  simp [odometerConstPath, h0]

private theorem odometerConstPath_r (b : Bool) : (odometerConstPath b).r = [] := by
  change (odometerConstPath b).seg 0 0 = []
  rw [odometerConstPath_seg_zero]; rfl

private theorem odometerConstPath_prepend_nil (b : Bool) :
    (odometerConstPath b).prepend [] (odometerConstPath_r b).symm = odometerConstPath b := by
  apply KGraph.InfinitePath.ext
  intro n
  have h := (odometerConstPath b).prepend_seg_zero_add [] (odometerConstPath_r b).symm n
  have hd0 : odometerKGraph.d [] = 0 := by funext _; rfl
  rw [hd0, zero_add] at h
  exact h

private theorem odometer_s_eq_act (μ ν : List Bool) (g : Multiplicative ℤ) :
    odometerKGraph.s μ = odometerSelfSimilar.act g (odometerKGraph.s ν) := rfl

private theorem odometer_s_eq_constPath_r (ν : List Bool) (b : Bool) :
    odometerKGraph.s ν = (odometerConstPath b).r := (odometerConstPath_r b).symm

/-- The distinguished element $\alpha_0 := (0^\infty;\, [\mathrm{const}\, 1], 0;\, 1^\infty)$ of the
binary odometer groupoid at which `EPGroupoid.gammaCocycle` is discontinuous. -/
noncomputable def odometerDiscontPoint : EPGroupoid odometerSelfSimilar :=
  EPGroupoid.ofParams odometerSelfSimilar [] [] (Multiplicative.ofAdd 1)
    (odometerConstPath true) (odometer_s_eq_act [] [] (Multiplicative.ofAdd 1))
    (odometer_s_eq_constPath_r [] true)

private theorem odometerSelfSimilar_phiInfClass_true :
    odometerSelfSimilar.phiInfClass (Multiplicative.ofAdd 1) (odometerConstPath true) =
      TailGroup.mk (fun _ ↦ Multiplicative.ofAdd 1) := by
  rw [SelfSimilarKGraph.phiInfClass_def, TailGroup.mk_eq_mk_iff]
  refine ⟨0, fun n _ ↦ ?_⟩
  rw [SelfSimilarKGraph.phiInf_apply, odometerConstPath_seg_zero]
  change Multiplicative.ofAdd (odometerPhiAux 1 (List.replicate (n 0) true)) =
    Multiplicative.ofAdd 1
  rw [odometerPhiAux_one_replicate_true]

private theorem odometerSelfSimilar_phiInfClass_false :
    odometerSelfSimilar.phiInfClass (Multiplicative.ofAdd 1) (odometerConstPath false) = 1 := by
  rw [SelfSimilarKGraph.phiInfClass_def, ← TailGroup.mk_one, TailGroup.mk_eq_mk_iff]
  refine ⟨fun _ ↦ 1, fun n hn ↦ ?_⟩
  have h1 : 1 ≤ n 0 := hn 0
  rw [SelfSimilarKGraph.phiInf_apply, odometerConstPath_seg_zero]
  have hrep : List.replicate (n 0) false = false :: List.replicate (n 0 - 1) false := by
    conv_lhs => rw [show n 0 = (n 0 - 1) + 1 by omega]
    exact List.replicate_succ
  change Multiplicative.ofAdd (odometerPhiAux 1 (List.replicate (n 0) false)) = 1
  rw [hrep, odometerPhiAux_one_false_cons]
  rfl

private theorem odometerDiscontPoint_gammaCocycle_tail :
    odometerDiscontPoint.gammaCocycle.tail =
      TailGroup.mk (fun _ ↦ Multiplicative.ofAdd 1) := by
  unfold odometerDiscontPoint
  rw [EPGroupoid.gammaCocycle_ofParams]
  have hd0 : odometerKGraph.d [] = 0 := by funext _; rfl
  rw [hd0, degToInt_zero, shiftAut_zero]
  exact odometerSelfSimilar_phiInfClass_true

private theorem tailGroup_const_one_ne_one :
    TailGroup.mk (G := Multiplicative ℤ) (k := 1) (fun _ ↦ Multiplicative.ofAdd 1) ≠ 1 := by
  intro h
  rw [← TailGroup.mk_one, TailGroup.mk_eq_mk_iff] at h
  rcases h with ⟨n₀, hn₀⟩
  have heq := hn₀ n₀ le_rfl
  have := congrArg Multiplicative.toAdd heq
  simp at this

/-- Every open neighborhood of `odometerDiscontPoint` in the binary odometer groupoid contains a
point with strictly different `EPGroupoid.gammaCocycle`. -/
theorem exists_mem_open_gammaCocycle_ne {U : Set (EPGroupoid odometerSelfSimilar)}
    (hU : IsOpen U) (hmem : odometerDiscontPoint ∈ U) :
    ∃ β ∈ U, β.gammaCocycle ≠ odometerDiscontPoint.gammaCocycle := by
  rw [(odometerSelfSimilar_isPseudoFree.isTopologicalBasis_basicSetFamily).isOpen_iff] at hU
  rcases hU odometerDiscontPoint hmem with ⟨_, ⟨μ, ν, g, hμν, rfl⟩, hαB, hBU⟩
  have hdeg0 : odometerDiscontPoint.degCocycle = 0 := by
    unfold odometerDiscontPoint
    rw [EPGroupoid.degCocycle_ofParams, sub_self]
  have hd_eq : odometerKGraph.d μ = odometerKGraph.d ν := by
    have h1 := odometerSelfSimilar.degCocycle_of_mem_basicSet hαB
    rw [hdeg0] at h1
    exact degToInt_eq_iff.mp (sub_eq_zero.mp h1.symm)
  have hν_eq : ν = List.replicate ν.length true := by
    have hs := odometerSelfSimilar.s_seg_of_mem_basicSet hαB
    unfold odometerDiscontPoint at hs
    rw [EPGroupoid.s_ofParams, odometerConstPath_prepend_nil, odometerConstPath_seg_zero] at hs
    exact hs.symm
  have hα0 : odometerDiscontPoint ∈
      odometerSelfSimilar.basicSet [] (Multiplicative.ofAdd 1) [] :=
    odometerSelfSimilar.ofParams_mem_basicSet [] [] (Multiplicative.ofAdd 1)
      (odometerConstPath true) (odometer_s_eq_act [] [] (Multiplicative.ofAdd 1))
      (odometer_s_eq_constPath_r [] true)
  rw [odometerSelfSimilar.basicSet_eq_biUnion_rowSlice
    (odometer_s_eq_act [] [] (Multiplicative.ofAdd 1)) (odometerKGraph.d ν)] at hα0
  rcases Set.mem_iUnion₂.mp hα0 with ⟨η, hη, hα_ref⟩
  have hη_d : odometerKGraph.d η = odometerKGraph.d ν :=
    ((odometerKGraph.mem_rowSlice).mp hη).2.2
  have hd_ref : odometerKGraph.d
      (odometerKGraph.comp [] (odometerSelfSimilar.act (Multiplicative.ofAdd 1) η)) =
      odometerKGraph.d μ := by
    have hcomp : odometerKGraph.comp [] (odometerSelfSimilar.act (Multiplicative.ofAdd 1) η) =
        odometerSelfSimilar.act (Multiplicative.ofAdd 1) η := rfl
    rw [hcomp, odometerSelfSimilar.d_act, hη_d, hd_eq]
  have hd_η : odometerKGraph.d (odometerKGraph.comp [] η) = odometerKGraph.d ν := by
    have hcomp : odometerKGraph.comp [] η = η := rfl
    rw [hcomp, hη_d]
  have hparams :=
    odometerSelfSimilar_isPseudoFree.eq_params_of_mem_basicSet_inter hd_ref hd_η hα_ref hαB
  have hη_eq : η = ν := hparams.2.2
  have hg_eq : g = Multiplicative.ofAdd 1 := by
    rw [← hparams.2.1, hη_eq, hν_eq]
    change Multiplicative.ofAdd (odometerPhiAux 1 (List.replicate ν.length true)) =
      Multiplicative.ofAdd 1
    rw [odometerPhiAux_one_replicate_true]
  let β : EPGroupoid odometerSelfSimilar :=
    EPGroupoid.ofParams odometerSelfSimilar μ ν g (odometerConstPath false) hμν
      (odometer_s_eq_constPath_r ν false)
  have hβB : β ∈ odometerSelfSimilar.basicSet μ g ν :=
    odometerSelfSimilar.ofParams_mem_basicSet μ ν g (odometerConstPath false) hμν
      (odometer_s_eq_constPath_r ν false)
  refine ⟨β, hBU hβB, ?_⟩
  intro hγeq
  have htail_eq : β.gammaCocycle.tail = odometerDiscontPoint.gammaCocycle.tail :=
    congrArg TailSemidirect.tail hγeq
  have hβ_tail : β.gammaCocycle.tail = 1 := by
    dsimp [β]
    rw [EPGroupoid.gammaCocycle_ofParams, hg_eq, odometerSelfSimilar_phiInfClass_false, map_one]
  rw [hβ_tail, odometerDiscontPoint_gammaCocycle_tail] at htail_eq
  exact tailGroup_const_one_ne_one htail_eq.symm

/-- The $\Gamma$-cocycle `EPGroupoid.gammaCocycle` of the pseudo-free binary odometer self-similar
$1$-graph is not continuous into discrete $\Gamma = Q(\mathbb{N}, \mathbb{Z}) \rtimes \mathbb{Z}$.
-/
theorem not_continuous_gammaCocycle_odometer
    (t : TopologicalSpace (TailSemidirect (Multiplicative ℤ) 1))
    (ht : @DiscreteTopology _ t) :
    ¬ @Continuous _ _ _ t (EPGroupoid.gammaCocycle (S := odometerSelfSimilar)) := by
  let : TopologicalSpace (TailSemidirect (Multiplicative ℤ) 1) := t
  have : DiscreteTopology (TailSemidirect (Multiplicative ℤ) 1) := ht
  intro hcont
  have hopen : IsOpen
      (EPGroupoid.gammaCocycle (S := odometerSelfSimilar) ⁻¹'
        {odometerDiscontPoint.gammaCocycle}) :=
    (isOpen_discrete _).preimage hcont
  obtain ⟨β, hβU, hne⟩ := exists_mem_open_gammaCocycle_ne hopen rfl
  exact hne hβU

private theorem eval_odometerDiscontPoint_eq_zero_of_mem_gammaHomogSubmodule
    {R : Type w} [CommRing R] [StarRing R]
    (γ : TailSemidirect (Multiplicative ℤ) 1)
    {f : SteinbergAlgebra R odometerSelfSimilar odometerSelfSimilar_isPseudoFree}
    (hf : f ∈ SteinbergAlgebra.gammaHomogSubmodule R odometerSelfSimilar
      odometerSelfSimilar_isPseudoFree γ) :
    f.val odometerDiscontPoint = 0 := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨V, hV, hsub, rfl⟩
    have hnot : odometerDiscontPoint ∉ V := by
      intro hmem
      obtain ⟨β, hβV, hne⟩ := exists_mem_open_gammaCocycle_ne hV.isOpen hmem
      have h1 : β.gammaCocycle = γ := hsub hβV
      have h2 : odometerDiscontPoint.gammaCocycle = γ := hsub hmem
      exact hne (h1.trans h2.symm)
    rw [SteinbergAlgebra.indicatorBisection_val, Set.indicator_of_notMem hnot]
  | zero => rfl
  | add x y _ _ ihx ihy => rw [SteinbergAlgebra.add_val, ihx, ihy, add_zero]
  | smul r x _ ih => rw [SteinbergAlgebra.smul_val, ih, mul_zero]

/-- Disproof of Remark 6.9 (`main.tex:671-675`): for every nontrivial commutative $*$-ring $R$,
the basic indicator $1_{Z(\emptyset, 1, \emptyset)} \in A_R(\mathcal{G}_{\mathbb{Z}, \{0,1\}^*})$
does not lie in $\sum_{\gamma \in \Gamma} A_\gamma$. -/
theorem remark69_not_spanning_odometer (R : Type w) [CommRing R] [StarRing R] [Nontrivial R] :
    SteinbergAlgebra.indicatorBasic R odometerSelfSimilar odometerSelfSimilar_isPseudoFree
        [] (Multiplicative.ofAdd 1) [] ∉
      ⨆ γ : TailSemidirect (Multiplicative ℤ) 1,
        SteinbergAlgebra.gammaHomogSubmodule R odometerSelfSimilar
          odometerSelfSimilar_isPseudoFree γ := by
  let kerSub : Submodule R
      (SteinbergAlgebra R odometerSelfSimilar odometerSelfSimilar_isPseudoFree) :=
    { carrier := { f | f.val odometerDiscontPoint = 0 }
      zero_mem' := rfl
      add_mem' := fun {x y} hx hy ↦ by
        change (x + y).val odometerDiscontPoint = 0
        rw [SteinbergAlgebra.add_val, hx, hy, add_zero]
      smul_mem' := fun r {x} hx ↦ by
        change (r • x).val odometerDiscontPoint = 0
        rw [SteinbergAlgebra.smul_val, hx, mul_zero] }
  have hle :
      (⨆ γ : TailSemidirect (Multiplicative ℤ) 1,
        SteinbergAlgebra.gammaHomogSubmodule R odometerSelfSimilar
          odometerSelfSimilar_isPseudoFree γ) ≤ kerSub :=
    iSup_le fun γ _ hf ↦ eval_odometerDiscontPoint_eq_zero_of_mem_gammaHomogSubmodule γ hf
  intro hmem
  have hzero :
      (SteinbergAlgebra.indicatorBasic R odometerSelfSimilar odometerSelfSimilar_isPseudoFree
        [] (Multiplicative.ofAdd 1) []).val odometerDiscontPoint = 0 := hle hmem
  have hαB : odometerDiscontPoint ∈
      odometerSelfSimilar.basicSet [] (Multiplicative.ofAdd 1) [] :=
    odometerSelfSimilar.ofParams_mem_basicSet [] [] (Multiplicative.ofAdd 1)
      (odometerConstPath true) rfl (odometerConstPath_r true).symm
  rw [SteinbergAlgebra.indicatorBasic_val, Set.indicator_of_mem hαB] at hzero
  exact one_ne_zero hzero

/-- Corollary of `remark69_not_spanning_odometer`: the Remark 6.9 submodules do not span
$A_R(\mathcal{G}_{\mathbb{Z}, \{0,1\}^*})$. -/
theorem remark69_iSup_ne_top_odometer (R : Type w) [CommRing R] [StarRing R] [Nontrivial R] :
    (⨆ γ : TailSemidirect (Multiplicative ℤ) 1,
      SteinbergAlgebra.gammaHomogSubmodule R odometerSelfSimilar
        odometerSelfSimilar_isPseudoFree γ) ≠ ⊤ := by
  intro htop
  exact remark69_not_spanning_odometer R (htop.symm ▸ Submodule.mem_top)

/-- Corollary of `remark69_not_spanning_odometer`: for every `DecidableEq` instance on $\Gamma$,
the Remark 6.9 submodules admit no `DirectSum.Decomposition` ($\Gamma$-grading) of
$A_R(\mathcal{G}_{\mathbb{Z}, \{0,1\}^*})$. -/
theorem remark69_isEmpty_directSumDecomposition_odometer
    (R : Type w) [CommRing R] [StarRing R] [Nontrivial R]
    (dec : DecidableEq (TailSemidirect (Multiplicative ℤ) 1)) :
    let : DecidableEq (TailSemidirect (Multiplicative ℤ) 1) := dec
    IsEmpty
      (DirectSum.Decomposition
        (SteinbergAlgebra.gammaHomogSubmodule R odometerSelfSimilar
          odometerSelfSimilar_isPseudoFree)) := by
  let : DecidableEq (TailSemidirect (Multiplicative ℤ) 1) := dec
  refine ⟨fun inst ↦ ?_⟩
  have hint := inst.isInternal
  exact remark69_iSup_ne_top_odometer R hint.submodule_iSup_eq_top

/-- Non-vacuity witness for the Remark 6.9 counterexample over $R = \mathbb{Z}$: all standing
hypotheses of Remark 6.9 (`main.tex:671-675`) are inhabited while the claimed $\Gamma$-grading
fails. -/
theorem exists_nontrivial_pseudoFree_counterexample_remark69 :
    ∃ (k : ℕ) (Λ : Type) (_ : Countable Λ) (_ : DecidableEq Λ) (Γ : KGraph k Λ)
      (G : Type) (_ : Group G) (S : SelfSimilarKGraph G Γ) (hpf : S.IsPseudoFree),
      (∀ (t : TopologicalSpace (TailSemidirect G k)), @DiscreteTopology _ t →
        ¬ @Continuous _ _ _ t (EPGroupoid.gammaCocycle (S := S))) ∧
      (⨆ γ : TailSemidirect G k, SteinbergAlgebra.gammaHomogSubmodule ℤ S hpf γ) ≠ ⊤ ∧
      (∀ [DecidableEq (TailSemidirect G k)],
        IsEmpty (DirectSum.Decomposition (SteinbergAlgebra.gammaHomogSubmodule ℤ S hpf))) :=
  ⟨1, List Bool, inferInstance, inferInstance, odometerKGraph, Multiplicative ℤ, inferInstance,
    odometerSelfSimilar, odometerSelfSimilar_isPseudoFree,
    not_continuous_gammaCocycle_odometer,
    remark69_iSup_ne_top_odometer ℤ,
    fun {dec} ↦ remark69_isEmpty_directSumDecomposition_odometer ℤ dec⟩

/-! ## Sharp repair of Remark 6.9 under continuity of `EPGroupoid.gammaCocycle` -/

namespace SteinbergAlgebra

variable {R : Type w} [CommRing R] [StarRing R]
variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ} {S : SelfSimilarKGraph G Γ} {hpf : S.IsPseudoFree}

section ContinuousRepair

variable [TopologicalSpace (TailSemidirect G k)] [DiscreteTopology (TailSemidirect G k)]

/-- When `EPGroupoid.gammaCocycle` is continuous into discrete $\Gamma$, intersecting a compact
open bisection with any fiber $c^{-1}(\gamma)$ yields a compact open bisection. -/
theorem isCompactOpenBisection_inter_gammaCocycle_fiber
    (hcont : Continuous (EPGroupoid.gammaCocycle (S := S)))
    {B : Set (EPGroupoid S)} (hB : IsCompactOpenBisection S B)
    (γ : TailSemidirect G k) :
    IsCompactOpenBisection S (B ∩ EPGroupoid.gammaCocycle ⁻¹' {γ}) where
  isCompact := hB.isCompact.inter_right ((isClosed_discrete {γ}).preimage hcont)
  isOpen := hB.isOpen.inter ((isOpen_discrete {γ}).preimage hcont)
  injOn_r := hB.injOn_r.mono Set.inter_subset_left
  injOn_s := hB.injOn_s.mono Set.inter_subset_left

variable [DecidableEq (TailSemidirect G k)]

private theorem gammaHomogFilter_mem_steinbergSubmodule
    (hcont : Continuous (EPGroupoid.gammaCocycle (S := S)))
    (γ : TailSemidirect G k) (f : SteinbergAlgebra R S hpf) :
    (fun α : EPGroupoid S ↦ if α.gammaCocycle = γ then f.val α else 0) ∈
      steinbergSubmodule R S := by
  induction f using SteinbergAlgebra.induction with
  | bisection B hB =>
    have heq :
        (fun α : EPGroupoid S ↦
          if α.gammaCocycle = γ then (indicatorBisection R S hpf B hB).val α else 0) =
        (indicatorBisection R S hpf (B ∩ EPGroupoid.gammaCocycle ⁻¹' {γ})
          (isCompactOpenBisection_inter_gammaCocycle_fiber hcont hB γ)).val := by
      funext α
      rw [indicatorBisection_val, indicatorBisection_val]
      by_cases hαB : α ∈ B <;> by_cases hαγ : α.gammaCocycle = γ <;>
        simp [hαB, hαγ]
    rw [heq]
    exact (indicatorBisection R S hpf (B ∩ EPGroupoid.gammaCocycle ⁻¹' {γ})
      (isCompactOpenBisection_inter_gammaCocycle_fiber hcont hB γ)).mem
  | zero =>
    have heq : (fun α : EPGroupoid S ↦
        if α.gammaCocycle = γ then (0 : SteinbergAlgebra R S hpf).val α else 0) = 0 := by
      funext α; simp
    rw [heq]; exact Submodule.zero_mem _
  | add x y ihx ihy =>
    have heq : (fun α : EPGroupoid S ↦
          if α.gammaCocycle = γ then (x + y).val α else 0) =
        (fun α : EPGroupoid S ↦ if α.gammaCocycle = γ then x.val α else 0) +
        (fun α : EPGroupoid S ↦ if α.gammaCocycle = γ then y.val α else 0) := by
      funext α
      rw [add_val, Pi.add_apply]
      split_ifs <;> simp
    rw [heq]; exact Submodule.add_mem _ ihx ihy
  | smul r x ih =>
    have heq : (fun α : EPGroupoid S ↦
          if α.gammaCocycle = γ then (r • x).val α else 0) =
        r • (fun α : EPGroupoid S ↦ if α.gammaCocycle = γ then x.val α else 0) := by
      funext α
      rw [smul_val, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [heq]; exact Submodule.smul_mem _ r ih

variable (R S hpf)

/-- Homogeneous degree-$\gamma$ projection on $A_R(\mathcal{G}_{G, \Lambda})$ when the cocycle
$c : \mathcal{G}_{G, \Lambda} \to \Gamma$ is continuous into discrete $\Gamma$. -/
noncomputable def gammaHomogProj (hcont : Continuous (EPGroupoid.gammaCocycle (S := S)))
    (γ : TailSemidirect G k) :
    SteinbergAlgebra R S hpf →ₗ[R] SteinbergAlgebra R S hpf where
  toFun f := ⟨fun α ↦ if α.gammaCocycle = γ then f.val α else 0,
    gammaHomogFilter_mem_steinbergSubmodule hcont γ f⟩
  map_add' x y := ext fun α ↦ by
    change (if α.gammaCocycle = γ then x.val α + y.val α else 0) =
      (if α.gammaCocycle = γ then x.val α else 0) + (if α.gammaCocycle = γ then y.val α else 0)
    split_ifs <;> simp
  map_smul' r x := ext fun α ↦ by
    change (if α.gammaCocycle = γ then r * x.val α else 0) =
      r * (if α.gammaCocycle = γ then x.val α else 0)
    split_ifs <;> simp

variable {R S hpf}

@[simp]
theorem gammaHomogProj_val (hcont : Continuous (EPGroupoid.gammaCocycle (S := S)))
    (γ : TailSemidirect G k) (f : SteinbergAlgebra R S hpf) (α : EPGroupoid S) :
    (gammaHomogProj R S hpf hcont γ f).val α =
      if α.gammaCocycle = γ then f.val α else 0 := by
  rfl

theorem gammaHomogProj_indicatorBisection
    (hcont : Continuous (EPGroupoid.gammaCocycle (S := S)))
    (γ : TailSemidirect G k) {B : Set (EPGroupoid S)} (hB : IsCompactOpenBisection S B) :
    gammaHomogProj R S hpf hcont γ (indicatorBisection R S hpf B hB) =
      indicatorBisection R S hpf (B ∩ EPGroupoid.gammaCocycle ⁻¹' {γ})
        (isCompactOpenBisection_inter_gammaCocycle_fiber hcont hB γ) := by
  ext α
  rw [gammaHomogProj_val, indicatorBisection_val, indicatorBisection_val]
  by_cases hαB : α ∈ B <;> by_cases hαγ : α.gammaCocycle = γ <;> simp [hαB, hαγ]

theorem gammaHomogProj_mem (hcont : Continuous (EPGroupoid.gammaCocycle (S := S)))
    (γ : TailSemidirect G k) (f : SteinbergAlgebra R S hpf) :
    gammaHomogProj R S hpf hcont γ f ∈ gammaHomogSubmodule R S hpf γ := by
  induction f using SteinbergAlgebra.induction with
  | bisection B hB =>
    rw [gammaHomogProj_indicatorBisection]
    exact indicatorBisection_mem_gammaHomogSubmodule _ Set.inter_subset_right
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul r x ih => rw [map_smul]; exact Submodule.smul_mem _ r ih

omit [DecidableEq (TailSemidirect G k)] in
/-- Characterization of `gammaHomogSubmodule` when `EPGroupoid.gammaCocycle` is continuous:
$f \in A_\gamma$ if and only if $f$ is supported on $c^{-1}(\gamma)$. -/
theorem mem_gammaHomogSubmodule_iff_of_continuous
    (hcont : Continuous (EPGroupoid.gammaCocycle (S := S)))
    {γ : TailSemidirect G k} {f : SteinbergAlgebra R S hpf} :
    f ∈ gammaHomogSubmodule R S hpf γ ↔
      ∀ α : EPGroupoid S, f.val α ≠ 0 → α.gammaCocycle = γ := by
  classical
  constructor
  · intro hf α hα
    exact gammaCocycle_eq_of_mem_gammaHomogSubmodule hf hα
  · intro hsupp
    have heq : f = gammaHomogProj R S hpf hcont γ f := by
      ext α
      rw [gammaHomogProj_val]
      by_cases h0 : f.val α = 0
      · simp [h0]
      · simp [hsupp α h0]
    rw [heq]
    exact gammaHomogProj_mem hcont γ f

theorem gammaHomogProj_of_mem (hcont : Continuous (EPGroupoid.gammaCocycle (S := S)))
    {γ₀ : TailSemidirect G k} {f : SteinbergAlgebra R S hpf}
    (hf : f ∈ gammaHomogSubmodule R S hpf γ₀) (γ : TailSemidirect G k) :
    gammaHomogProj R S hpf hcont γ f = if γ₀ = γ then f else 0 := by
  ext α
  rw [gammaHomogProj_val]
  by_cases hγ : γ₀ = γ
  · subst hγ
    simp only [↓reduceIte]
    by_cases h0 : f.val α = 0
    · simp [h0]
    · simp [gammaCocycle_eq_of_mem_gammaHomogSubmodule hf h0]
  · simp only [hγ, ↓reduceIte, zero_val]
    by_cases h0 : f.val α = 0
    · simp [h0]
    · simp [gammaCocycle_eq_of_mem_gammaHomogSubmodule hf h0, hγ]

theorem gammaHomogProj_finite_support
    (hcont : Continuous (EPGroupoid.gammaCocycle (S := S)))
    (f : SteinbergAlgebra R S hpf) :
    ∃ F : Finset (TailSemidirect G k),
      (∀ γ : TailSemidirect G k, γ ∉ F → gammaHomogProj R S hpf hcont γ f = 0) ∧
        f = ∑ γ ∈ F, gammaHomogProj R S hpf hcont γ f := by
  classical
  induction f using SteinbergAlgebra.induction with
  | bisection B hB =>
    have hfin : (EPGroupoid.gammaCocycle '' B).Finite :=
      (hB.isCompact.image hcont).finite_of_discrete
    refine ⟨hfin.toFinset, ?_, ?_⟩
    · intro γ hγ
      ext α
      rw [gammaHomogProj_val, zero_val, indicatorBisection_val]
      by_cases hαγ : α.gammaCocycle = γ
      · have hnot : α ∉ B := fun hαB ↦
          hγ (hfin.mem_toFinset.mpr ⟨α, hαB, hαγ⟩)
        simp [hαγ, hnot]
      · simp [hαγ]
    · ext α
      rw [finset_sum_val, indicatorBisection_val]
      simp_rw [gammaHomogProj_val, indicatorBisection_val]
      by_cases hαB : α ∈ B
      · rw [Set.indicator_of_mem hαB, Finset.sum_eq_single α.gammaCocycle]
        · simp
        · intro γ _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (hfin.mem_toFinset.mpr ⟨α, hαB, rfl⟩) hnot
      · rw [Set.indicator_of_notMem hαB]
        symm
        exact Finset.sum_eq_zero fun γ _ ↦ by simp
  | zero => exact ⟨∅, fun _ _ ↦ by simp, by simp⟩
  | add x y ihx ihy =>
    rcases ihx with ⟨Fx, hFx_out, hx⟩
    rcases ihy with ⟨Fy, hFy_out, hy⟩
    refine ⟨Fx ∪ Fy, fun γ hγ ↦ ?_, ?_⟩
    · rw [Finset.mem_union, not_or] at hγ
      rw [map_add, hFx_out γ hγ.1, hFy_out γ hγ.2, add_zero]
    · simp_rw [map_add, Finset.sum_add_distrib]
      have hsx : x = ∑ γ ∈ Fx ∪ Fy, gammaHomogProj R S hpf hcont γ x :=
        hx.trans (Finset.sum_subset Finset.subset_union_left fun γ _ hγ ↦ hFx_out γ hγ)
      have hsy : y = ∑ γ ∈ Fx ∪ Fy, gammaHomogProj R S hpf hcont γ y :=
        hy.trans (Finset.sum_subset Finset.subset_union_right fun γ _ hγ ↦ hFy_out γ hγ)
      rw [← hsx, ← hsy]
  | smul r x ih =>
    rcases ih with ⟨Fx, hFx_out, hx⟩
    exact ⟨Fx, fun γ hγ ↦ by rw [map_smul, hFx_out γ hγ, smul_zero],
      by simp_rw [map_smul, ← Finset.smul_sum, ← hx]⟩

variable (R S hpf)

/-- Homogeneous decomposition map $A_R(\mathcal{G}_{G, \Lambda}) \to \bigoplus_{\gamma \in \Gamma}
A_\gamma$ when `EPGroupoid.gammaCocycle` is continuous into discrete $\Gamma$. -/
noncomputable def decomposeGammaHomog (hcont : Continuous (EPGroupoid.gammaCocycle (S := S)))
    (f : SteinbergAlgebra R S hpf) :
    DirectSum (TailSemidirect G k) (fun γ ↦ gammaHomogSubmodule R S hpf γ) :=
  DFinsupp.mk (gammaHomogProj_finite_support hcont f).choose
    (fun γ ↦ ⟨gammaHomogProj R S hpf hcont γ.1 f, gammaHomogProj_mem hcont γ.1 f⟩)

@[simp]
theorem decomposeGammaHomog_apply (hcont : Continuous (EPGroupoid.gammaCocycle (S := S)))
    (f : SteinbergAlgebra R S hpf) (γ : TailSemidirect G k) :
    (decomposeGammaHomog R S hpf hcont f γ : SteinbergAlgebra R S hpf) =
      gammaHomogProj R S hpf hcont γ f := by
  classical
  dsimp [decomposeGammaHomog]
  split_ifs with h
  · rfl
  · exact ((gammaHomogProj_finite_support hcont f).choose_spec.1 γ h).symm

/-- Sharp repair of Remark 6.9 (`main.tex:671-675`): whenever the cocycle
$c : \mathcal{G}_{G, \Lambda} \to \Gamma$ is continuous into discrete $\Gamma$, the submodules
`SteinbergAlgebra.gammaHomogSubmodule` form a genuine `DirectSum.Decomposition` ($\Gamma$-grading)
of $A_R(\mathcal{G}_{G, \Lambda})$. -/
@[instance_reducible]
noncomputable def gammaHomogSubmodule_directSumDecomposition_of_continuous
    (hcont : Continuous (EPGroupoid.gammaCocycle (S := S))) :
    DirectSum.Decomposition (gammaHomogSubmodule R S hpf) where
  decompose' := decomposeGammaHomog R S hpf hcont
  left_inv f := by
    classical
    have hspec := (gammaHomogProj_finite_support hcont f).choose_spec
    let F := (gammaHomogProj_finite_support hcont f).choose
    change DirectSum.coeAddMonoidHom (gammaHomogSubmodule R S hpf)
      (decomposeGammaHomog R S hpf hcont f) = f
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum]; dsimp [DFinsupp.sum]
    have hsupp : (decomposeGammaHomog R S hpf hcont f).support ⊆ F := fun γ hγ ↦ by
      rw [DFinsupp.mem_support_toFun] at hγ
      by_contra hnot
      exact hγ (Subtype.ext (by rw [decomposeGammaHomog_apply]; exact hspec.1 γ hnot))
    rw [Finset.sum_subset hsupp fun γ _ hγ ↦ by rw [DFinsupp.notMem_support_iff.mp hγ]; rfl,
      Finset.sum_congr rfl fun γ _ ↦ decomposeGammaHomog_apply R S hpf hcont f γ]
    exact hspec.2.symm
  right_inv d := by
    classical
    ext γ α
    change ((decomposeGammaHomog R S hpf hcont
      (DirectSum.coeAddMonoidHom (gammaHomogSubmodule R S hpf) d) γ :
        SteinbergAlgebra R S hpf)).val α =
      ((d γ : SteinbergAlgebra R S hpf)).val α
    rw [decomposeGammaHomog_apply, DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
    dsimp [DFinsupp.sum]
    rw [map_sum, Finset.sum_congr rfl fun δ _ ↦ gammaHomogProj_of_mem hcont (d δ).2 γ,
      Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [DFinsupp.notMem_support_iff.mp h]; rfl

end ContinuousRepair

end SteinbergAlgebra

/-! ## Concrete inhabited example where continuity of `EPGroupoid.gammaCocycle` holds -/

/-- The trivial self-similar $k$-graph on any $k$-graph $\Gamma$ and group $G$: $g \cdot \mu = \mu$
and $\varphi(g, \mu) = g$. -/
def trivialSelfSimilar {k : ℕ} {Λ : Type u} [Countable Λ] [DecidableEq Λ]
    (Γ : KGraph k Λ) (G : Type v) [Group G] : SelfSimilarKGraph G Γ where
  act _ μ := μ
  phi g _ := g
  one_act _ := rfl
  mul_act _ _ _ := rfl
  d_act _ _ := rfl
  r_act _ _ := rfl
  s_act _ _ := rfl
  phi_mul _ _ _ := rfl
  act_comp _ {_ _} _ := rfl
  phi_act_s _ _ := rfl
  phi_comp _ {_ _} _ := rfl
  phi_vertex _ {_} _ := rfl

/-- Every trivial self-similar $k$-graph is pseudo-free. -/
theorem trivialSelfSimilar_isPseudoFree {k : ℕ} {Λ : Type u} [Countable Λ] [DecidableEq Λ]
    (Γ : KGraph k Λ) (G : Type v) [Group G] :
    (trivialSelfSimilar Γ G).IsPseudoFree :=
  fun _ _ _ hphi ↦ hphi

/-- On a trivial self-similar $k$-graph, `EPGroupoid.gammaCocycle` is locally constant on every
basic open set $Z(\mu, g, \nu)$, hence continuous into discrete $\Gamma$. -/
theorem continuous_gammaCocycle_trivialSelfSimilar
    {k : ℕ} {Λ : Type u} [Countable Λ] [DecidableEq Λ]
    (Γ : KGraph k Λ) (G : Type v) [Group G]
    [TopologicalSpace (TailSemidirect G k)] [DiscreteTopology (TailSemidirect G k)] :
    Continuous (EPGroupoid.gammaCocycle (S := trivialSelfSimilar Γ G)) := by
  rw [continuous_discrete_rng]
  intro γ
  rw [isOpen_iff_forall_mem_open]
  intro α hα
  rcases α.exists_params with ⟨μ, ν, g, x, hμ, hx, hval⟩
  have hαB : α ∈ (trivialSelfSimilar Γ G).basicSet μ g ν :=
    (trivialSelfSimilar Γ G).mem_basicSet_iff.mpr ⟨hμ, x, hx, hval⟩
  refine ⟨(trivialSelfSimilar Γ G).basicSet μ g ν, ?_,
    (trivialSelfSimilar Γ G).isOpen_basicSet μ g ν, hαB⟩
  intro β hβ
  rcases (trivialSelfSimilar Γ G).mem_basicSet_iff.mp hβ with ⟨hβμ, y, hβy, hβval⟩
  have hαeq : α = EPGroupoid.ofParams (trivialSelfSimilar Γ G) μ ν g x hμ hx :=
    EPGroupoid.ext hval
  have hβeq : β = EPGroupoid.ofParams (trivialSelfSimilar Γ G) μ ν g y hβμ hβy :=
    EPGroupoid.ext hβval
  have hconst : ∀ z : Γ.InfinitePath,
      (trivialSelfSimilar Γ G).phiInfClass g z = TailGroup.mk (fun _ ↦ g) := fun _ ↦ rfl
  have hβα : β.gammaCocycle = α.gammaCocycle := by
    rw [hβeq, hαeq, EPGroupoid.gammaCocycle_ofParams, EPGroupoid.gammaCocycle_ofParams,
      hconst y, hconst x]
  rw [Set.mem_preimage, Set.mem_singleton_iff, hβα]
  exact hα

/-- Concrete contrast on the same underlying $1$-graph `odometerKGraph` and group
`Multiplicative ℤ`: with the trivial self-similar structure, `EPGroupoid.gammaCocycle` is
continuous and `SteinbergAlgebra.gammaHomogSubmodule` forms a genuine $\Gamma$-grading. -/
@[instance_reducible]
noncomputable def trivialOdometer_gammaDirectSumDecomposition
    (R : Type w) [CommRing R] [StarRing R]
    (dec : DecidableEq (TailSemidirect (Multiplicative ℤ) 1)) :
    let : DecidableEq (TailSemidirect (Multiplicative ℤ) 1) := dec
    DirectSum.Decomposition
      (SteinbergAlgebra.gammaHomogSubmodule R
        (trivialSelfSimilar odometerKGraph (Multiplicative ℤ))
        (trivialSelfSimilar_isPseudoFree odometerKGraph (Multiplicative ℤ))) := by
  let : TopologicalSpace (TailSemidirect (Multiplicative ℤ) 1) := ⊥
  have : DiscreteTopology (TailSemidirect (Multiplicative ℤ) 1) := discreteTopology_bot _
  let : DecidableEq (TailSemidirect (Multiplicative ℤ) 1) := dec
  exact SteinbergAlgebra.gammaHomogSubmodule_directSumDecomposition_of_continuous R
    (trivialSelfSimilar odometerKGraph (Multiplicative ℤ))
    (trivialSelfSimilar_isPseudoFree odometerKGraph (Multiplicative ℤ))
    (continuous_gammaCocycle_trivialSelfSimilar odometerKGraph (Multiplicative ℤ))

/-! ## Non-vacuity witnesses for the main theorems (`main.tex` Theorems 3.6, 4.2, 5.5, 5.10, 6.8) -/

/-- The binary rose $1$-graph `odometerKGraph` is a single-vertex $1$-graph with unique vertex `[]`
(standing hypothesis of Section 3 / Theorem 3.6, `main.tex:282, 325`). -/
@[instance_reducible]
def instSingleVertexKGraphOdometer : SingleVertexKGraph odometerKGraph where
  v₀ := []
  d_v₀ := by funext _; rfl
  eq_v₀ {v} hv := List.eq_nil_of_length_eq_zero (congrFun hv 0)

private theorem odometerPhiAux_surjective (w : List Bool) :
    Function.Surjective (fun m : ℤ ↦ odometerPhiAux m w) := by
  induction w with
  | nil => exact fun y ↦ ⟨y, rfl⟩
  | cons b w ih =>
    intro y
    rcases ih y with ⟨m, hm⟩
    cases b
    · refine ⟨2 * m, ?_⟩
      have hstep : (2 * m + 0) / 2 = m := by omega
      simpa [odometerPhiAux, hstep] using hm
    · refine ⟨2 * m - 1, ?_⟩
      have hstep : (2 * m - 1 + 1) / 2 = m := by omega
      simpa [odometerPhiAux, hstep] using hm

/-- For every finite word $\mu \in \{0, 1\}^*$, the restriction map $g \mapsto \varphi(g, \mu)$ of
the binary odometer is surjective (hypothesis of Lemma 3.4 and Theorem 3.6, `main.tex:297, 325`). -/
theorem odometerSelfSimilar_phi_surjective :
    ∀ μ : List Bool,
      Function.Surjective (fun g : Multiplicative ℤ ↦ odometerSelfSimilar.phi g μ) := by
  intro μ y
  rcases odometerPhiAux_surjective μ (Multiplicative.toAdd y) with ⟨m, hm⟩
  refine ⟨Multiplicative.ofAdd m, ?_⟩
  apply Multiplicative.toAdd.injective
  simpa [odometerSelfSimilar] using hm

private def odometerPathOfSeq (f : ℕ → Bool) : odometerKGraph.InfinitePath where
  seg m n := if m ≤ n then List.ofFn (fun i : Fin (n 0 - m 0) ↦ f (m 0 + i.1)) else []
  d_seg {m n} hmn := by
    simp only [hmn, ↓reduceIte]
    funext i; fin_cases i
    exact List.length_ofFn
  s_seg_eq_r_seg _ _ := rfl
  comp_seg {m n l} hmn hnl := by
    have hml : m ≤ l := le_trans hmn hnl
    simp only [hmn, hnl, hml, ↓reduceIte]
    change List.ofFn (fun i : Fin (n 0 - m 0) ↦ f (m 0 + i.1)) ++
      List.ofFn (fun i : Fin (l 0 - n 0) ↦ f (n 0 + i.1)) =
      List.ofFn (fun i : Fin (l 0 - m 0) ↦ f (m 0 + i.1))
    have h1 : m 0 ≤ n 0 := hmn 0
    have h2 : n 0 ≤ l 0 := hnl 0
    apply List.ext_getElem
    · simp only [List.length_append, List.length_ofFn]; omega
    · intro idx hidx1 hidx2
      have hidx1' : idx < (n 0 - m 0) + (l 0 - n 0) := by
        simpa [List.length_append, List.length_ofFn] using hidx1
      rw [List.getElem_append]
      split_ifs with hlt
      · simp
      · simp only [List.length_ofFn] at hlt
        simp only [List.getElem_ofFn, List.length_ofFn]
        congr 1
        omega
  seg_of_not_le {m n} hmn := by
    simp [hmn]

private theorem odometerPathOfSeq_r (f : ℕ → Bool) : (odometerPathOfSeq f).r = [] := by
  change (if (0 : Fin 1 → ℕ) ≤ 0 then
    List.ofFn (fun i : Fin ((0 : Fin 1 → ℕ) 0 - (0 : Fin 1 → ℕ) 0) ↦ f ((0 : Fin 1 → ℕ) 0 + i.1))
    else []) = []
  simp

private theorem odometerPathOfSeq_shift (f : ℕ → Bool) (p : Fin 1 → ℕ) :
    (odometerPathOfSeq f).shift p = odometerPathOfSeq (fun i ↦ f (p 0 + i)) := by
  apply KGraph.InfinitePath.ext
  intro n
  have h0n : (0 : Fin 1 → ℕ) ≤ n := fun _ ↦ Nat.zero_le _
  have hpn : p + 0 ≤ p + n := fun i ↦ Nat.add_le_add_left (Nat.zero_le (n i)) (p i)
  rw [KGraph.InfinitePath.shift_seg _ p h0n]
  change (if p + 0 ≤ p + n then
      List.ofFn (fun i : Fin ((p + n) 0 - (p + 0) 0) ↦ f ((p + 0) 0 + i.1)) else []) =
    (if (0 : Fin 1 → ℕ) ≤ n then
      List.ofFn (fun i : Fin (n 0 - (0 : Fin 1 → ℕ) 0) ↦ f (p 0 + ((0 : Fin 1 → ℕ) 0 + i.1)))
      else [])
  split_ifs
  apply List.ext_getElem
  · simp only [List.length_ofFn]
    change (p 0 + n 0) - (p 0 + 0) = n 0 - 0
    omega
  · intro idx _ _
    simp only [List.getElem_ofFn]
    congr 1
    change (p 0 + 0) + idx = p 0 + (0 + idx)
    omega

private theorem odometerActAux_replicate_false_of_nonneg {L : ℕ} {m : ℤ}
    (hm0 : 0 ≤ m) (hmlt : m < (2 ^ L : ℤ)) :
    odometerPhiAux m (List.replicate L false) = 0 ∧
      (∀ (k : ℕ) (w : List Bool),
        odometerActAux m (List.replicate (L + k) false ++ w) =
          odometerActAux m (List.replicate L false) ++ List.replicate k false ++ w) := by
  induction L generalizing m with
  | zero =>
    have hm : m = 0 := by simp at hmlt; omega
    subst hm
    refine ⟨rfl, fun k w ↦ ?_⟩
    simp [odometerActAux_zero]
  | succ L ih =>
    have hm0' : 0 ≤ m / 2 := by omega
    have hmlt' : m / 2 < (2 ^ L : ℤ) := by
      have hp : (2 ^ (L + 1) : ℤ) = 2 * (2 ^ L : ℤ) := by ring
      omega
    obtain ⟨hphi, hact⟩ := ih hm0' hmlt'
    refine ⟨?_, fun k w ↦ ?_⟩
    · simp only [List.replicate_succ, odometerPhiAux, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact hphi
    · have hrep : List.replicate (L + 1 + k) false = false :: List.replicate (L + k) false := by
        rw [show L + 1 + k = (L + k) + 1 by omega]
        exact List.replicate_succ
      rw [hrep]
      simp only [List.replicate_succ, List.cons_append, odometerActAux, Bool.false_eq_true,
        ↓reduceIte, add_zero]
      rw [hact k w]

private theorem odometerActAux_replicate_false_of_neg {L : ℕ} {m : ℤ}
    (hmge : -((2 ^ L : ℤ)) ≤ m) (hm0 : m < 0) :
    odometerPhiAux m (List.replicate L false) = -1 ∧
      (∀ (k : ℕ) (w : List Bool),
        odometerActAux m (List.replicate (L + k) false ++ w) =
          odometerActAux m (List.replicate L false) ++ List.replicate k true ++
            odometerActAux (-1) w) := by
  induction L generalizing m with
  | zero =>
    have hm : m = -1 := by simp at hmge; omega
    subst hm
    refine ⟨rfl, fun k w ↦ ?_⟩
    induction k with
    | zero => simp [odometerActAux]
    | succ k ihk =>
      rw [zero_add] at ihk ⊢
      have hstep : odometerActAux (-1) (false :: (List.replicate k false ++ w)) =
          true :: odometerActAux (-1) (List.replicate k false ++ w) := by
        simp only [odometerActAux, Bool.false_eq_true, ↓reduceIte, add_zero]
        have hmod : (-1 : ℤ) % 2 = 1 := by omega
        have hdiv : (-1 : ℤ) / 2 = -1 := by omega
        simp [hmod, hdiv]
      rw [List.replicate_succ, List.cons_append, hstep, ihk]
      simp [odometerActAux, List.replicate_succ]
  | succ L ih =>
    have hmge' : -((2 ^ L : ℤ)) ≤ m / 2 := by
      have hp : (2 ^ (L + 1) : ℤ) = 2 * (2 ^ L : ℤ) := by ring
      omega
    have hm0' : m / 2 < 0 := by omega
    obtain ⟨hphi, hact⟩ := ih hmge' hm0'
    refine ⟨?_, fun k w ↦ ?_⟩
    · simp only [List.replicate_succ, odometerPhiAux, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact hphi
    · have hrep : List.replicate (L + 1 + k) false = false :: List.replicate (L + k) false := by
        rw [show L + 1 + k = (L + k) + 1 by omega]
        exact List.replicate_succ
      rw [hrep]
      simp only [List.replicate_succ, List.cons_append, odometerActAux, Bool.false_eq_true,
        ↓reduceIte, add_zero]
      rw [hact k w]

private theorem odometerPhiAux_bounds (m : ℤ) (w : List Bool) :
    -(m.natAbs : ℤ) ≤ odometerPhiAux m w ∧ odometerPhiAux m w ≤ (m.natAbs : ℤ) := by
  induction w generalizing m with
  | nil =>
    simp only [odometerPhiAux]
    omega
  | cons b w ih =>
    simp only [odometerPhiAux]
    set s : ℤ := m + if b then 1 else 0
    have hs_abs : (s / 2).natAbs ≤ m.natAbs := by
      cases b <;> simp only [s] <;> omega
    have h := ih (s / 2)
    omega

private noncomputable def aperiodicSeq (n : ℕ) : Bool := by
  classical
  exact decide (∃ r : ℕ, n = 2 ^ (r + 2))

private theorem aperiodicSeq_pow_two (r : ℕ) : aperiodicSeq (2 ^ (r + 2)) = true := by
  classical
  change @decide (∃ s : ℕ, 2 ^ (r + 2) = 2 ^ (s + 2)) (Classical.propDecidable _) = true
  rw [decide_eq_true_eq]
  exact ⟨r, rfl⟩

private theorem aperiodicSeq_between (r : ℕ) {j : ℕ}
    (hlo : 2 ^ (r + 2) < j) (hhi : j < 2 ^ (r + 3)) :
    aperiodicSeq j = false := by
  classical
  change @decide (∃ s : ℕ, j = 2 ^ (s + 2)) (Classical.propDecidable _) = false
  rw [decide_eq_false_iff_not]
  rintro ⟨s, rfl⟩
  have h1 : 2 ^ (r + 2) < 2 ^ (s + 2) := hlo
  have h2 : 2 ^ (s + 2) < 2 ^ (r + 3) := hhi
  rw [Nat.pow_lt_pow_iff_right (by omega : 1 < 2)] at h1 h2
  omega

private theorem list_ofFn_split {n m : ℕ} (f : ℕ → Bool) :
    List.ofFn (fun i : Fin (n + m) ↦ f i.1) =
      List.ofFn (fun i : Fin n ↦ f i.1) ++ List.ofFn (fun i : Fin m ↦ f (n + i.1)) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append]
  · intro idx h1 h2
    simp only [List.length_ofFn, List.length_append] at h1 h2
    rw [List.getElem_append]
    split_ifs with hlt
    · simp only [List.getElem_ofFn]
    · simp only [List.length_ofFn] at hlt
      simp only [List.getElem_ofFn, List.length_ofFn]
      congr 1
      omega

private theorem list_ofFn_eq_replicate_false {a len : ℕ}
    (hzero : ∀ i < len, aperiodicSeq (a + i) = false) :
    List.ofFn (fun i : Fin len ↦ aperiodicSeq (a + i.1)) = List.replicate len false := by
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    simp only [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn, List.getElem_replicate]
    exact hzero i hi1

/-- The binary odometer self-similar $1$-graph is $G$-aperiodic
(Definition 5.9, `main.tex:536-539`), providing an unconditional non-degenerate witness for the
Cuntz-Krieger Uniqueness Theorem (Theorem 5.10, `main.tex:542-544`). -/
theorem odometerSelfSimilar_isGAperiodic : odometerSelfSimilar.IsGAperiodic := by
  intro v hv
  have hv0 : v = [] := List.eq_nil_of_length_eq_zero (congrFun hv 0)
  subst hv0
  let x := odometerPathOfSeq aperiodicSeq
  refine ⟨x, odometerPathOfSeq_r aperiodicSeq, fun g p q hshift ↦ ?_⟩
  let m : ℤ := Multiplicative.toAdd g
  have hseg_eq : ∀ N : ℕ,
      List.ofFn (fun i : Fin N ↦ aperiodicSeq (p 0 + i.1)) =
        odometerActAux m (List.ofFn (fun i : Fin N ↦ aperiodicSeq (q 0 + i.1))) := by
    intro N
    have h0 : (0 : Fin 1 → ℕ) ≤ fun _ ↦ N := fun _ ↦ Nat.zero_le _
    have h1 := congrArg (fun y : odometerKGraph.InfinitePath ↦ y.seg 0 (fun _ ↦ N)) hshift
    rw [odometerPathOfSeq_shift, odometerPathOfSeq_shift,
      odometerSelfSimilar.actInfinitePath_seg_zero] at h1
    change (if (0 : Fin 1 → ℕ) ≤ fun _ ↦ N then
        List.ofFn (fun i : Fin ((fun _ : Fin 1 ↦ N) 0 - (0 : Fin 1 → ℕ) 0) ↦
          aperiodicSeq (p 0 + ((0 : Fin 1 → ℕ) 0 + i.1))) else []) =
      odometerActAux m (if (0 : Fin 1 → ℕ) ≤ fun _ ↦ N then
        List.ofFn (fun i : Fin ((fun _ : Fin 1 ↦ N) 0 - (0 : Fin 1 → ℕ) 0) ↦
          aperiodicSeq (q 0 + ((0 : Fin 1 → ℕ) 0 + i.1))) else []) at h1
    simpa [h0] using h1
  let L : ℕ := m.natAbs + 1
  have hL_pow : (m.natAbs : ℤ) < (2 ^ L : ℤ) := by
    have hlt : m.natAbs < 2 ^ L := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) Nat.lt_two_pow_self.le
    exact_mod_cast hlt
  have hpq : p 0 = q 0 := by
    by_contra hpq_ne
    have hex_r : ∃ r : ℕ, p 0 + q 0 + L + 8 < 2 ^ (r + 2) :=
      ⟨p 0 + q 0 + L + 8, Nat.lt_of_lt_of_le (by omega) Nat.lt_two_pow_self.le⟩
    rcases hex_r with ⟨r, hr⟩
    have hpow3 : 2 ^ (r + 3) = 2 * 2 ^ (r + 2) := by ring
    by_cases hgt : q 0 < p 0
    · obtain ⟨a, ha_eq⟩ : ∃ a, 2 ^ (r + 3) = p 0 + a + (L + 1) :=
        ⟨2 ^ (r + 3) - (p 0 + L + 1), by omega⟩
      let j : ℕ := a + (L + 1)
      have hj_def : j = a + (L + 1) := rfl
      have hzero_q : ∀ i < L + 2, aperiodicSeq (q 0 + a + i) = false := fun i hi ↦
        aperiodicSeq_between r (by omega) (by omega)
      have hprefix : List.ofFn (fun i : Fin (j + 1) ↦ aperiodicSeq (q 0 + i.1)) =
          List.ofFn (fun i : Fin a ↦ aperiodicSeq (q 0 + i.1)) ++
            List.replicate (L + 2) false := by
        have hsp := list_ofFn_split (n := a) (m := L + 2) (fun i ↦ aperiodicSeq (q 0 + i))
        have hlen_eq : j + 1 = a + (L + 2) := hj_def ▸ rfl
        have hfn : List.ofFn (fun i : Fin (j + 1) ↦ aperiodicSeq (q 0 + i.1)) =
            List.ofFn (fun i : Fin (a + (L + 2)) ↦ aperiodicSeq (q 0 + i.1)) := by
          apply List.ext_getElem
          · simp only [List.length_ofFn]; exact hlen_eq
          · intro idx h1 _; simp only [List.getElem_ofFn]
        rw [hfn, hsp, ← list_ofFn_eq_replicate_false hzero_q]
        congr 2
        ext i
        simp [Nat.add_assoc]
      have hact_split := odometerActAux_append m
        (List.ofFn (fun i : Fin a ↦ aperiodicSeq (q 0 + i.1))) (List.replicate (L + 2) false)
      set c := odometerPhiAux m (List.ofFn (fun i : Fin a ↦ aperiodicSeq (q 0 + i.1)))
      have hc_bds := odometerPhiAux_bounds m (List.ofFn (fun i : Fin a ↦ aperiodicSeq (q 0 + i.1)))
      have hlen_l : (odometerActAux m (List.ofFn (fun i : Fin a ↦ aperiodicSeq (q 0 +
        i.1)))).length =
          a := by rw [odometerActAux_length, List.length_ofFn]
      have hbit_eq :
          (odometerActAux m (List.ofFn (fun i : Fin (j + 1) ↦ aperiodicSeq (q 0 + i.1))))[j - 1]? =
          (odometerActAux m (List.ofFn (fun i : Fin (j + 1) ↦ aperiodicSeq (q 0 + i.1))))[j]? := by
        rw [hprefix, hact_split,
          List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen_l]
        by_cases hc : 0 ≤ c
        · obtain ⟨_, hact0⟩ := odometerActAux_replicate_false_of_nonneg (L := L) hc (by omega)
          have h2 := hact0 2 []
          rw [List.append_nil, List.append_nil] at h2
          rw [h2]
          have hlen_r : (odometerActAux c (List.replicate L false)).length = L := by
            rw [odometerActAux_length, List.length_replicate]
          rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen_r,
            show j - 1 - a - L = 0 by omega, show j - a - L = 1 by omega]
          rfl
        · push Not at hc
          obtain ⟨_, hact1⟩ := odometerActAux_replicate_false_of_neg (L := L) (by omega) hc
          have h2 := hact1 2 []
          rw [List.append_nil, odometerActAux, List.append_nil] at h2
          rw [h2]
          have hlen_r : (odometerActAux c (List.replicate L false)).length = L := by
            rw [odometerActAux_length, List.length_replicate]
          rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen_r,
            show j - 1 - a - L = 0 by omega, show j - a - L = 1 by omega]
          rfl
      have hlhs := congrArg (fun l : List Bool ↦ l[j - 1]? = l[j]?) (hseg_eq (j + 1))
      rw [hbit_eq,
        List.getElem?_eq_getElem (by simp only [List.length_ofFn]; omega),
        List.getElem?_eq_getElem (by simp only [List.length_ofFn]; omega)] at hlhs
      simp only [List.getElem_ofFn, Option.some.injEq] at hlhs
      have hp_j1 : p 0 + (j - 1) = 2 ^ (r + 3) - 1 := by omega
      have hp_j : p 0 + j = 2 ^ (r + 3) := by omega
      have h_eq_bool : aperiodicSeq (p 0 + (j - 1)) = aperiodicSeq (p 0 + j) := of_eq_true hlhs
      rw [hp_j1, hp_j, aperiodicSeq_between r (by omega) (by omega), aperiodicSeq_pow_two (r + 1)]
        at h_eq_bool
      exact Bool.false_ne_true h_eq_bool
    · have hlt : p 0 < q 0 := by omega
      obtain ⟨a, ha_eq⟩ : ∃ a, 2 ^ (r + 3) = q 0 + a + (L + 1) :=
        ⟨2 ^ (r + 3) - (q 0 + L + 1), by omega⟩
      let j : ℕ := a + (L + 1)
      have hj_def : j = a + (L + 1) := rfl
      have hzero_q : ∀ i < L + 1, aperiodicSeq (q 0 + a + i) = false := fun i hi ↦
        aperiodicSeq_between r (by omega) (by omega)
      have hprefix : List.ofFn (fun i : Fin (j + 1) ↦ aperiodicSeq (q 0 + i.1)) =
          List.ofFn (fun i : Fin a ↦ aperiodicSeq (q 0 + i.1)) ++
            (List.replicate (L + 1) false ++ [true]) := by
        have hsp1 := list_ofFn_split (n := j) (m := 1) (fun i ↦ aperiodicSeq (q 0 + i))
        have hsp2 := list_ofFn_split (n := a) (m := L + 1) (fun i ↦ aperiodicSeq (q 0 + i))
        have hfn : List.ofFn (fun i : Fin j ↦ aperiodicSeq (q 0 + i.1)) =
            List.ofFn (fun i : Fin (a + (L + 1)) ↦ aperiodicSeq (q 0 + i.1)) := by
          apply List.ext_getElem
          · simp only [List.length_ofFn]; exact hj_def
          · intro idx h1 _; simp only [List.getElem_ofFn]
        have htail : List.ofFn (fun i : Fin 1 ↦ aperiodicSeq (q 0 + (j + i.1))) = [true] := by
          apply List.ext_getElem
          · simp
          · intro idx h1 _
            have hidx0 : idx = 0 := by simp at h1; omega
            subst hidx0
            simp only [List.getElem_ofFn, List.getElem_singleton]
            rw [show q 0 + (j + 0) = 2 ^ (r + 3) by omega]
            exact aperiodicSeq_pow_two (r + 1)
        rw [hsp1, hfn, hsp2, ← list_ofFn_eq_replicate_false hzero_q, htail, List.append_assoc]
        simp only [Nat.add_assoc]
      have hact_split := odometerActAux_append m
        (List.ofFn (fun i : Fin a ↦ aperiodicSeq (q 0 + i.1)))
        (List.replicate (L + 1) false ++ [true])
      set c := odometerPhiAux m (List.ofFn (fun i : Fin a ↦ aperiodicSeq (q 0 + i.1)))
      have hc_bds := odometerPhiAux_bounds m (List.ofFn (fun i : Fin a ↦ aperiodicSeq (q 0 + i.1)))
      have hlen_l : (odometerActAux m (List.ofFn (fun i : Fin a ↦ aperiodicSeq (q 0 +
        i.1)))).length =
          a := by rw [odometerActAux_length, List.length_ofFn]
      have hbit_ne :
          (odometerActAux m (List.ofFn (fun i : Fin (j + 1) ↦ aperiodicSeq (q 0 + i.1))))[j - 1]? ≠
          (odometerActAux m (List.ofFn (fun i : Fin (j + 1) ↦ aperiodicSeq (q 0 + i.1))))[j]? := by
        rw [hprefix, hact_split]
        dsimp only [j]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen_l]
        have ha_eq_len : a = (odometerActAux m (List.ofFn (fun i : Fin a ↦
            aperiodicSeq (q 0 + i.1)))).length := hlen_l.symm
        by_cases hc : 0 ≤ c
        · obtain ⟨_, hact0⟩ := odometerActAux_replicate_false_of_nonneg (L := L) hc (by omega)
          have h1 := hact0 1 [true]
          rw [List.append_assoc] at h1
          have hlen_r : (odometerActAux c (List.replicate L false)).length = L := by
            rw [odometerActAux_length, List.length_replicate]
          have hsub1 : a + (L + 1) - 1 - a = L := by omega
          have hsub2 : a + (L + 1) - a = L + 1 := by omega
          rw [h1, hsub1, hsub2,
            List.getElem?_append_right (i := L) hlen_r.le,
            List.getElem?_append_right (i := L + 1) (by rw [hlen_r]; exact Nat.le_succ L),
            hlen_r, show L - L = 0 by omega, show L + 1 - L = 1 by omega]
          simp
        · push Not at hc
          obtain ⟨_, hact1⟩ := odometerActAux_replicate_false_of_neg (L := L) (by omega) hc
          have h1 := hact1 1 [true]
          rw [List.append_assoc] at h1
          have hlen_r : (odometerActAux c (List.replicate L false)).length = L := by
            rw [odometerActAux_length, List.length_replicate]
          have hsub1 : a + (L + 1) - 1 - a = L := by omega
          have hsub2 : a + (L + 1) - a = L + 1 := by omega
          rw [h1, hsub1, hsub2,
            List.getElem?_append_right (i := L) hlen_r.le,
            List.getElem?_append_right (i := L + 1) (by rw [hlen_r]; exact Nat.le_succ L),
            hlen_r, show L - L = 0 by omega, show L + 1 - L = 1 by omega]
          simp [odometerActAux]
      have hlhs := congrArg (fun l : List Bool ↦ l[j - 1]? = l[j]?) (hseg_eq (j + 1))
      rw [List.getElem?_eq_getElem (by simp only [List.length_ofFn]; omega),
        List.getElem?_eq_getElem (by simp only [List.length_ofFn]; omega)] at hlhs
      simp only [List.getElem_ofFn, Option.some.injEq] at hlhs
      have hp_j1 : p 0 + (j - 1) ∈ Set.Ioo (2 ^ (r + 2)) (2 ^ (r + 3)) := ⟨by omega, by omega⟩
      have hp_j : p 0 + j ∈ Set.Ioo (2 ^ (r + 2)) (2 ^ (r + 3)) := ⟨by omega, by omega⟩
      have heq_p : aperiodicSeq (p 0 + (j - 1)) = aperiodicSeq (p 0 + j) :=
        (aperiodicSeq_between r hp_j1.1 hp_j1.2).trans (aperiodicSeq_between r hp_j.1 hp_j.2).symm
      exact hbit_ne (hlhs.mp heq_p)
  have hp_eq : p = q := by ext i; fin_cases i; exact hpq
  subst hp_eq
  refine ⟨?_, rfl⟩
  have hex_r : ∃ r : ℕ, p 0 + L + 4 < 2 ^ (r + 2) :=
    ⟨p 0 + L + 4, Nat.lt_of_lt_of_le (by omega) Nat.lt_two_pow_self.le⟩
  rcases hex_r with ⟨r, hr⟩
  have hpow3 : 2 ^ (r + 3) = 2 * 2 ^ (r + 2) := by ring
  obtain ⟨a, ha_eq⟩ : ∃ a, 2 ^ (r + 2) + 1 = p 0 + a := ⟨2 ^ (r + 2) + 1 - p 0, by omega⟩
  have hzero_p : ∀ i < L, aperiodicSeq (p 0 + a + i) = false := fun i hi ↦
    aperiodicSeq_between r (by omega) (by omega)
  have hprefix := hseg_eq (a + L)
  have hsplit_ofFn : List.ofFn (fun i : Fin (a + L) ↦ aperiodicSeq (p 0 + i.1)) =
      List.ofFn (fun i : Fin a ↦ aperiodicSeq (p 0 + i.1)) ++ List.replicate L false := by
    have hsp := list_ofFn_split (n := a) (m := L) (fun i ↦ aperiodicSeq (p 0 + i))
    simp only [← Nat.add_assoc] at hsp
    rw [← list_ofFn_eq_replicate_false hzero_p, ← hsp]
  rw [hsplit_ofFn, odometerActAux_append] at hprefix
  have hcancel := List.append_inj_right hprefix
    (by rw [odometerActAux_length, List.length_ofFn])
  set c := odometerPhiAux m (List.ofFn (fun i : Fin a ↦ aperiodicSeq (p 0 + i.1)))
  have hc_bds := odometerPhiAux_bounds m (List.ofFn (fun i : Fin a ↦ aperiodicSeq (p 0 + i.1)))
  have hc_nonneg : 0 ≤ c := by
    have haux : ∀ (K : ℕ) (z : ℤ), -(2 ^ K : ℤ) < z →
        odometerActAux z (List.replicate K false) = List.replicate K false → 0 ≤ z := by
      intro K
      induction K with
      | zero => intro z hz _; simp at hz; omega
      | succ K ih =>
        intro z hz heq
        simp only [List.replicate_succ, odometerActAux, Bool.false_eq_true, ↓reduceIte,
          add_zero, List.cons.injEq] at heq
        rcases heq with ⟨hhead, htail⟩
        rw [decide_eq_false_iff_not] at hhead
        have hp : (2 ^ (K + 1) : ℤ) = 2 * (2 ^ K : ℤ) := by ring
        have hdiv_nonneg := ih (z / 2) (by omega) htail
        omega
    exact haux L c (by omega) hcancel.symm
  have hphi_zero : c = 0 :=
    odometerActAux_eq_self_imp_zero hcancel.symm
      (odometerActAux_replicate_false_of_nonneg (L := L) hc_nonneg (by omega)).1
  have hm0 : m = 0 :=
    odometerActAux_eq_self_imp_zero
      (List.append_inj_left hprefix (by rw [odometerActAux_length, List.length_ofFn])).symm
      hphi_zero
  exact Multiplicative.toAdd.injective (by simpa [m] using hm0)

/-- Joint non-vacuity witness for the main theorems of `arXiv:2202.06906v1` (Theorems 3.6, 4.2,
5.5, 5.10, and 6.8) over $R = \mathbb{Q}$ on the binary odometer self-similar $1$-graph:
single-vertex $1$-graph with surjective $\varphi(\cdot, \mu)$, pseudo-free, $G$-aperiodic, and
inhabited boundary-quotient and Steinberg star-algebra isomorphisms. -/
theorem exists_joint_main_theorems_witness :
    ∃ (k : ℕ) (Λ : Type) (_ : Countable Λ) (_ : DecidableEq Λ) (Γ : KGraph k Λ)
      (_ : SingleVertexKGraph Γ) (G : Type) (_ : Group G) (S : SelfSimilarKGraph G Γ)
      (hpf : S.IsPseudoFree),
      (∀ μ : Λ, Function.Surjective (fun g : G ↦ S.phi g μ)) ∧
      S.IsGAperiodic ∧
      Nonempty (ExelPardoAlgebra ℚ S ≃⋆ₐ[ℚ] BoundaryQuotientAlgebra ℚ (ZappaSzepProduct S)) ∧
      Nonempty (ExelPardoAlgebra ℚ S ≃⋆ₐ[ℚ] SteinbergAlgebra ℚ S hpf) := by
  let _ : SingleVertexKGraph odometerKGraph := instSingleVertexKGraphOdometer
  exact ⟨1, List Bool, inferInstance, inferInstance, odometerKGraph, instSingleVertexKGraphOdometer,
    Multiplicative ℤ, inferInstance, odometerSelfSimilar, odometerSelfSimilar_isPseudoFree,
    odometerSelfSimilar_phi_surjective, odometerSelfSimilar_isGAperiodic,
    ⟨exelPardoStarAlgEquivBoundaryQuotient ℚ odometerSelfSimilar
      odometerSelfSimilar_phi_surjective⟩,
    ⟨exelPardoStarAlgEquivSteinberg ℚ odometerSelfSimilar odometerSelfSimilar_isPseudoFree⟩⟩

end

end Papers.arxiv_2202_06906
