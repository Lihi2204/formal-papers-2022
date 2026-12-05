module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamal K. Dey, Michał Lipiński, Marian
   Mrozek, Ryan Slechta, "Tracking Dynamical Features via Continuation and Persistence",
   arXiv:2203.05727, https://arxiv.org/abs/2203.05727v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05727.Continuation

/-!
# Index Pairs in Isolating Sets, Push-Forward, and Intersecting Index Pairs

This module formalizes Section 5.1 and the index-pair intersection theorems of Section 5.2 of Dey,
Lipiński, Mrozek, and Slechta (`arXiv:2203.05727`):

- **Definition 17**: index pairs $(P, E)$ for an isolated invariant
  set $S$ in an isolating set $N$ (`IsIndexPairIn`), together with the fact that every index pair
  in $N$ is an index pair (`IsIndexPairIn.toIsIndexPair`).
- **Push-forward $\mathrm{pf}_{\mathcal{V}}(A, N)$**: forward reachability inside $N$
  (`pushForward`) and **Theorem 18 (`\label{thm:push_forward_is_index_pair}`, citing
  `[DMS2020, Theorem 15]`)**: $(\mathrm{pf}_{\mathcal{V}}(\mathrm{cl}(S), N),
  \mathrm{pf}_{\mathcal{V}}(\mathrm{mo}(S), N))$ is an index pair in $N$ for $S$
  (`isIndexPairIn_pushForward`).
- **Intermediate multivector field $\mathcal{V}_1 \overline{\cap} \mathcal{V}_2$**: common
  refinement partition (`interMultivectorField`) and **Theorem 19
  (`\label{thm:intersecting_index_pairs}`, citing `[DMS2020, Theorem 10]`)**: the componentwise
  intersection $(P_1 \cap P_2, E_1 \cap E_2)$ of two index pairs in $N$ under $\mathcal{V}_1$ and
  $\mathcal{V}_2$ is an index pair in $N$ under $\mathcal{V}_1 \overline{\cap} \mathcal{V}_2$
  (`IsIndexPairIn.inter`).
- **Propositions 20 & 21 and Theorem 22**: for an index pair $(P, E)$ of $S$, $P$ is
  an isolating set for $S$, $(P, E)$ is an index pair for $S$ in $P$, and the intersection of two
  index pairs for $S$ in $N$ under $\mathcal{V}$ is again an index pair for $S$ in $N$ under
  $\mathcal{V}$.

## Source correspondence

- `5general.tex` (Sections 5.1–5.2): Definition 17, Theorems 18–19, Propositions 20–21, and
  Theorem 22.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_05727

/-! ### 1. Index pairs in an isolating set $N$ (Section 5.1) -/

section IndexPairIn

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι) (𝔽 : Type*) [Field 𝔽]

/-- **Definition 17**: given an isolated invariant set $S$ under
$\mathcal{V}$ and an isolating set $N$ for $S$, a pair of closed sets $(P, E)$ with
$E \subseteq P \subseteq N$ is an *index pair for $S$ in $N$* if:
1. $F_{\mathcal{V}}(P \setminus E) \subseteq N$,
2. $F_{\mathcal{V}}(E) \cap N \subseteq E$,
3. $F_{\mathcal{V}}(P) \cap N \subseteq P$, and
4. $S = \mathrm{Inv}_{\mathcal{V}}(P \setminus E)$. -/
structure IsIndexPairIn (𝒱 : MultivectorField K) (S N P E : Set (Finset ι)) : Prop where
  /-- $S$ is an isolated invariant set under $\mathcal{V}$. -/
  isolated : IsIsolatedInvariantSet K 𝔽 𝒱 S
  /-- $N$ is an isolating set for $S$. -/
  isolating_N : IsIsolatingSet K 𝔽 𝒱 S N
  /-- $P$ is closed in $K$. -/
  closed_P : IsClosedSet K P
  /-- $E$ is closed in $K$. -/
  closed_E : IsClosedSet K E
  /-- $E \subseteq P$. -/
  subset : E ⊆ P
  /-- $P \subseteq N$. -/
  subset_N : P ⊆ N
  /-- Condition (1): $F_{\mathcal{V}}(P \setminus E) \subseteq N$. -/
  forward_sdiff : mvMapSet K 𝒱 (P \ E) ⊆ N
  /-- Condition (2): $F_{\mathcal{V}}(E) \cap N \subseteq E$. -/
  exit_trap : mvMapSet K 𝒱 E ∩ N ⊆ E
  /-- Condition (3): $F_{\mathcal{V}}(P) \cap N \subseteq P$. -/
  forward_P : mvMapSet K 𝒱 P ∩ N ⊆ P
  /-- Condition (4): $\mathrm{Inv}_{\mathcal{V}}(P \setminus E) = S$. -/
  invPart_sdiff_eq : invPart K 𝔽 𝒱 (P \ E) = S

variable {K 𝔽}

/-- Every index pair $(P, E)$ for $S$ in $N$ is an index pair for $S$ in the sense of
Definition 5. -/
theorem IsIndexPairIn.toIsIndexPair {𝒱 : MultivectorField K} {S N P E : Set (Finset ι)}
    (h : IsIndexPairIn K 𝔽 𝒱 S N P E) : IsIndexPair K 𝔽 𝒱 S P E where
  isolated := h.isolated
  closed_P := h.closed_P
  closed_E := h.closed_E
  subset := h.subset
  forward_sdiff := by
    intro x hx
    exact h.forward_P ⟨mvMapSet_mono K 𝒱 Set.sdiff_subset hx, h.forward_sdiff hx⟩
  exit_trap := fun x ⟨hx1, hx2⟩ ↦ h.exit_trap ⟨hx1, h.subset_N hx2⟩
  invPart_sdiff_eq := h.invPart_sdiff_eq

variable (K 𝔽)

/-- Any pair of closed sets $(P, E)$ with $E \subseteq P \subseteq N$ inside a closed set $N$
satisfying Conditions (1)–(3) of Definition 17 automatically isolates
$S := \mathrm{Inv}_{\mathcal{V}}(P \setminus E)$ inside $N$, and hence is an index pair for $S$ in
$N$. -/
theorem isIndexPairIn_of_conds {𝒱 : MultivectorField K} {N P E : Set (Finset ι)}
    (hN : IsClosedSet K N) (hP : IsClosedSet K P) (hE : IsClosedSet K E)
    (hEP : E ⊆ P) (hPN : P ⊆ N)
    (h1 : mvMapSet K 𝒱 (P \ E) ⊆ N)
    (h2 : mvMapSet K 𝒱 E ∩ N ⊆ E)
    (h3 : mvMapSet K 𝒱 P ∩ N ⊆ P) :
    IsIndexPairIn K 𝔽 𝒱 (invPart K 𝔽 𝒱 (P \ E)) N P E := by
  set S := invPart K 𝔽 𝒱 (P \ E)
  have hS_sub : S ⊆ P \ E := invPart_subset K 𝔽 𝒱 (P \ E)
  have hisol_N : IsIsolatingSet K 𝔽 𝒱 S N := by
    refine ⟨isInvariantSet_invPart K 𝔽 𝒱 (Set.sdiff_subset.trans hP.subset_faces), hN,
      (mvMapSet_mono K 𝒱 hS_sub).trans h1, ?_⟩
    intro n ρ hρ hρ0 hρn i hi0 hin
    have hρP : ∀ j : ℤ, 0 ≤ j → j ≤ (n : ℤ) → ρ j ∈ P := by
      intro j hj0 hjn
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ℤ) = j := ⟨j.toNat, by lia⟩
      induction k with
      | zero => exact (hS_sub hρ0).1
      | succ k ih =>
        have hkP : ρ k ∈ P := ih (by lia) (by lia)
        have hstep : ρ ((k : ℤ) + 1) ∈ mvMap K 𝒱 (ρ k) := hρ.2 k (by lia) (by lia)
        have hmemN : ρ ((k : ℤ) + 1) ∈ N := hρ.1 ((k : ℤ) + 1) (by lia) hjn
        have heq : (((k + 1 : ℕ) : ℤ)) = (k : ℤ) + 1 := by lia
        rw [heq]
        exact h3 ⟨Set.mem_biUnion hkP hstep, hmemN⟩
    have hρ_not_E : ∀ j : ℤ, 0 ≤ j → j ≤ (n : ℤ) → ρ j ∉ E := by
      intro j hj0 hjn hjE
      have hreach : ∀ d : ℕ, j + (d : ℤ) ≤ (n : ℤ) → ρ (j + (d : ℤ)) ∈ E := by
        intro d
        induction d with
        | zero => intro _; simpa using hjE
        | succ d ih =>
          intro hjd
          have hprev : ρ (j + (d : ℤ)) ∈ E := ih (by lia)
          have hstep : ρ (j + (d : ℤ) + 1) ∈ mvMap K 𝒱 (ρ (j + (d : ℤ))) :=
            hρ.2 (j + (d : ℤ)) (by lia) (by lia)
          have hmemN : ρ (j + (d : ℤ) + 1) ∈ N := hρ.1 (j + (d : ℤ) + 1) (by lia) (by lia)
          have heq : j + ((d + 1 : ℕ) : ℤ) = j + (d : ℤ) + 1 := by lia
          rw [heq]
          exact h2 ⟨Set.mem_biUnion hprev hstep, hmemN⟩
      have hnE : ρ n ∈ E := by
        have h := hreach (n - j.toNat) (by lia)
        have heq : j + ((n - j.toNat : ℕ) : ℤ) = (n : ℤ) := by lia
        rwa [heq] at h
      exact (hS_sub hρn).2 hnE
    have hρPE : IsPath K 𝒱 (P \ E) n ρ :=
      ⟨fun j hj0 hjn ↦ ⟨hρP j hj0 hjn, hρ_not_E j hj0 hjn⟩, hρ.2⟩
    obtain ⟨_, ρ_neg, hnegPE, hneg_ess, i₀, hi₀⟩ := hρ0
    obtain ⟨_, ρ_pos, hposPE, hpos_ess, i₁, hi₁⟩ := hρn
    let ρ_neg' : ℤ → Finset ι := fun t ↦ ρ_neg (t + i₀)
    let ρ_pos' : ℤ → Finset ι := fun t ↦ ρ_pos (t + (i₁ - (n : ℤ)))
    have hneg'_0 : ρ_neg' 0 = ρ 0 := by simp [ρ_neg', hi₀]
    have hpos'_n : ρ_pos' n = ρ n := by
      dsimp [ρ_pos']
      have hidx : (n : ℤ) + (i₁ - (n : ℤ)) = i₁ := by lia
      rw [hidx, hi₁]
    obtain ⟨r, hrPE, hress, hr_eq⟩ := IsEssentialSolution.gluePath K 𝔽
      (Set.sdiff_subset.trans hP.subset_faces)
      (fun t ↦ hnegPE (t + i₀)) (IsEssentialSolution.shift K 𝔽 hneg_ess i₀)
      hρPE hneg'_0 hpos'_n
      (fun t ↦ hposPE (t + (i₁ - (n : ℤ)))) (IsEssentialSolution.shift K 𝔽 hpos_ess (i₁ - (n : ℤ)))
    exact ⟨hρPE.1 i hi0 hin, r, hrPE, hress, i, hr_eq i hi0 hin⟩
  exact ⟨⟨N, hisol_N⟩, hisol_N, hP, hE, hEP, hPN, h1, h2, h3, rfl⟩

end IndexPairIn

/-! ### 2. Push-forward $\mathrm{pf}_{\mathcal{V}}(A, N)$ and Theorem 18 -/

section PushForward

variable {ι : Type*} (K : AbstractSimplicialComplex ι)

/-- The push-forward $\mathrm{pf}_{\mathcal{V}}(A, N)$ of a set $A$ inside $N$ under $\mathcal{V}$:
all simplices $\sigma \in N$ reachable from some simplex in $A$ by a finite path in $N$. -/
def pushForward (𝒱 : MultivectorField K) (A N : Set (Finset ι)) : Set (Finset ι) :=
  {σ : Finset ι | σ ∈ N ∧ ∃ (n : ℕ) (ρ : ℤ → Finset ι),
    IsPath K 𝒱 N n ρ ∧ ρ 0 ∈ A ∧ ρ n = σ}

/-- Membership characterization for `pushForward`. -/
@[simp, grind =]
lemma mem_pushForward_iff {𝒱 : MultivectorField K} {A N : Set (Finset ι)} {σ : Finset ι} :
    σ ∈ pushForward K 𝒱 A N ↔
      σ ∈ N ∧ ∃ (n : ℕ) (ρ : ℤ → Finset ι), IsPath K 𝒱 N n ρ ∧ ρ 0 ∈ A ∧ ρ n = σ :=
  Iff.rfl

lemma pushForward_subset_right (𝒱 : MultivectorField K) (A N : Set (Finset ι)) :
    pushForward K 𝒱 A N ⊆ N :=
  fun _ h ↦ h.1

lemma pushForward_mono (𝒱 : MultivectorField K) {A B : Set (Finset ι)} (hAB : A ⊆ B)
    (N : Set (Finset ι)) :
    pushForward K 𝒱 A N ⊆ pushForward K 𝒱 B N :=
  fun _ ⟨hσN, n, ρ, hρ, h0, hn⟩ ↦ ⟨hσN, n, ρ, hρ, hAB h0, hn⟩

lemma subset_pushForward (𝒱 : MultivectorField K) {A N : Set (Finset ι)} (hAN : A ⊆ N) :
    A ⊆ pushForward K 𝒱 A N := by
  intro σ hσA
  refine ⟨hAN hσA, 0, fun _ ↦ σ, ⟨fun _ _ _ ↦ hAN hσA, fun i hi0 hi0' ↦ by lia⟩, hσA, rfl⟩

/-- Extending a path in $N$ by one step in $F_{\mathcal{V}}(\rho(n)) \cap N$ preserves membership in
$\mathrm{pf}_{\mathcal{V}}(A, N)$: hence $F_{\mathcal{V}}(\mathrm{pf}_{\mathcal{V}}(A, N)) \cap N
\subseteq \mathrm{pf}_{\mathcal{V}}(A, N)$. -/
lemma mvMapSet_pushForward_inter_subset (𝒱 : MultivectorField K) (A N : Set (Finset ι)) :
    mvMapSet K 𝒱 (pushForward K 𝒱 A N) ∩ N ⊆ pushForward K 𝒱 A N := by
  rintro τ ⟨⟨_, ⟨σ, rfl⟩, _, ⟨⟨_, n, ρ, hρ, h0, hn⟩, rfl⟩, hstep⟩, hτN⟩
  refine ⟨hτN, n + 1, fun i ↦ if i ≤ (n : ℤ) then ρ i else τ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i hi0 hin1
    dsimp only
    by_cases hin : i ≤ (n : ℤ)
    · rw [ite_eq_left_iff.mpr fun h ↦ by lia]
      exact hρ.1 i hi0 hin
    · rw [ite_eq_right_iff.mpr fun h ↦ by lia]
      exact hτN
  · intro i hi0 hin1
    dsimp only
    by_cases hi1 : i + 1 ≤ (n : ℤ)
    · rw [ite_eq_left_iff.mpr fun h ↦ by lia, ite_eq_left_iff.mpr fun h ↦ by lia]
      exact hρ.2 i hi0 (by lia)
    · have hi_eq : i = (n : ℤ) := by lia
      subst hi_eq
      have h1 : (if (n : ℤ) + 1 ≤ (n : ℤ) then ρ ((n : ℤ) + 1) else τ) = τ :=
        ite_eq_right_iff.mpr fun h ↦ by lia
      have h2 : (if (n : ℤ) ≤ (n : ℤ) then ρ (n : ℤ) else τ) = ρ (n : ℤ) :=
        ite_eq_left le_rfl
      rw [h1, h2, hn]
      exact hstep
  · simp [h0]
  · simp

/-- If $N$ is closed in $K$, then $\mathrm{pf}_{\mathcal{V}}(A, N)$ is closed in $K$. -/
lemma isClosedSet_pushForward (𝒱 : MultivectorField K) (A : Set (Finset ι))
    {N : Set (Finset ι)} (hN : IsClosedSet K N) :
    IsClosedSet K (pushForward K 𝒱 A N) := by
  rw [isClosedSet_iff]
  refine ⟨(pushForward_subset_right K 𝒱 A N).trans hN.subset_faces, fun σ hσ τ hτK hτσ ↦ ?_⟩
  have hσN : σ ∈ N := hσ.1
  have hτN : τ ∈ N := hN.mem_of_subset hσN hτK hτσ
  have hτ_mv : τ ∈ mvMap K 𝒱 σ := Or.inl ⟨hτK, σ, Set.mem_singleton σ, hτσ⟩
  exact mvMapSet_pushForward_inter_subset K 𝒱 A N ⟨Set.mem_biUnion hσ hτ_mv, hτN⟩

section Theorem18

variable [LinearOrder ι] (𝔽 : Type*) [Field 𝔽]

/-- For an isolated invariant set $S$ with isolating set $N$, the push-forward difference
$\mathrm{pf}_{\mathcal{V}}(\mathrm{cl}(S), N) \setminus
\mathrm{pf}_{\mathcal{V}}(\mathrm{mo}(S), N)$ equals $S$. -/
lemma pushForward_closure_sdiff_pushForward_mouth_eq
    {𝒱 : MultivectorField K} {S N : Set (Finset ι)}
    (hS : IsIsolatedInvariantSet K 𝔽 𝒱 S) (hN : IsIsolatingSet K 𝔽 𝒱 S N) :
    pushForward K 𝒱 (closure K S) N \ pushForward K 𝒱 (mouth K S) N = S := by
  obtain ⟨hconvS, hcompS⟩ :=
    (hS.isInvariantSet.isIsolatedInvariantSet_iff_isConvex_and_isVCompatible K 𝔽).mp hS
  have hclN : closure K S ⊆ N := by
    rw [← mvMapSet_eq_closure_of_isVCompatible K hcompS]
    exact hN.2.2.1
  apply Set.Subset.antisymm
  · rintro σ ⟨⟨hσN, n, ρ, hρ, h0_cl, hn⟩, hnot_mo⟩
    have hno_mo : ∀ i : ℤ, 0 ≤ i → i ≤ (n : ℤ) → ρ i ∉ mouth K S := by
      intro i hi0 hin hi_mo
      apply hnot_mo
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ℤ) = i := ⟨i.toNat, by lia⟩
      refine ⟨hσN, n - k, fun t ↦ ρ ((k : ℤ) + t), ⟨?_, ?_⟩, ?_, ?_⟩
      · intro t ht0 htnk
        exact hρ.1 ((k : ℤ) + t) (by lia) (by lia)
      · intro t ht0 htnk
        dsimp only
        have hidx : (k : ℤ) + (t + 1) = (k : ℤ) + t + 1 := by lia
        rw [hidx]
        exact hρ.2 ((k : ℤ) + t) (by lia) (by lia)
      · simpa using hi_mo
      · dsimp only
        have hidx : (k : ℤ) + ((n - k : ℕ) : ℤ) = (n : ℤ) := by lia
        rw [hidx, hn]
    have hall_S : ∀ i : ℤ, 0 ≤ i → i ≤ (n : ℤ) → ρ i ∈ S := by
      intro i hi0 hin
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ℤ) = i := ⟨i.toNat, by lia⟩
      induction k with
      | zero =>
        have h0_not_mo : ρ 0 ∉ mouth K S := hno_mo 0 le_rfl (by lia)
        rw [← closure_sdiff_mouth K hS.subset_faces]
        exact ⟨h0_cl, h0_not_mo⟩
      | succ k ih =>
        have hkS : ρ k ∈ S := ih (by lia) (by lia)
        have hstep : ρ ((k : ℤ) + 1) ∈ mvMap K 𝒱 (ρ k) := hρ.2 k (by lia) (by lia)
        have hcl : ρ ((k : ℤ) + 1) ∈ closure K S := by
          rw [← mvMapSet_eq_closure_of_isVCompatible K hcompS]
          exact Set.mem_biUnion hkS hstep
        have heq : (((k + 1 : ℕ) : ℤ)) = (k : ℤ) + 1 := by lia
        rw [heq]
        rw [← closure_sdiff_mouth K hS.subset_faces]
        exact ⟨hcl, hno_mo ((k + 1 : ℕ) : ℤ) (by lia) hin⟩
    rw [← hn]
    exact hall_S n (by lia) le_rfl
  · intro σ hσS
    refine ⟨subset_pushForward K 𝒱 hclN (subset_closure K hS.subset_faces hσS), ?_⟩
    rintro ⟨_, n, ρ, hρ, h0_mo, hn⟩
    obtain ⟨⟨h0K, τ, hτS, h0τ⟩, h0_not_S⟩ := h0_mo
    let γ : ℤ → Finset ι := fun i ↦ if i ≤ 0 then τ else ρ (i - 1)
    have hγ : IsPath K 𝒱 N (n + 1) γ := by
      refine ⟨fun i hi0 hin1 ↦ ?_, fun i hi0 hin1 ↦ ?_⟩
      · dsimp [γ]; split_ifs
        · exact hclN (subset_closure K hS.subset_faces hτS)
        · exact hρ.1 (i - 1) (by lia) (by lia)
      · by_cases hi0' : i ≤ 0
        · have hi_eq : i = 0 := by lia
          subst hi_eq
          have h0 : γ 0 = τ := by simp [γ]
          have h1 : γ (0 + 1) = ρ 0 := by simp [γ]
          rw [h0, h1]
          exact Or.inl ⟨h0K, τ, Set.mem_singleton τ, h0τ⟩
        · dsimp [γ]
          rw [ite_eq_right_iff.mpr fun h ↦ by lia, ite_eq_right_iff.mpr fun h ↦ by lia]
          have hidx : (i + 1) - 1 = (i - 1) + 1 := by lia
          rw [hidx]
          exact hρ.2 (i - 1) (by lia) (by lia)
    have hγ0 : γ 0 = τ := by simp [γ]
    have hγn1 : γ (n + 1) = σ := by
      dsimp [γ]
      rw [ite_eq_right_iff.mpr fun h ↦ by lia]
      simp [hn]
    have h1_in_S := hN.2.2.2 (n + 1) γ hγ (hγ0 ▸ hτS) (hγn1 ▸ hσS) 1 (by lia) (by lia)
    have hγ1 : γ 1 = ρ 0 := by simp [γ]
    exact h0_not_S (hγ1 ▸ h1_in_S)

/-- **Theorem 18 (`\label{thm:push_forward_is_index_pair}`, citing `[DMS2020, Theorem 15]`)**:
if $S$ is an isolated invariant set under $\mathcal{V}$ and $N$ is an isolating set for $S$, then
$(\mathrm{pf}_{\mathcal{V}}(\mathrm{cl}(S), N), \mathrm{pf}_{\mathcal{V}}(\mathrm{mo}(S), N))$ is
an index pair for $S$ in $N$. -/
theorem isIndexPairIn_pushForward
    {𝒱 : MultivectorField K} {S N : Set (Finset ι)}
    (hS : IsIsolatedInvariantSet K 𝔽 𝒱 S) (hN : IsIsolatingSet K 𝔽 𝒱 S N) :
    IsIndexPairIn K 𝔽 𝒱 S N
      (pushForward K 𝒱 (closure K S) N)
      (pushForward K 𝒱 (mouth K S) N) where
  isolated := hS
  isolating_N := hN
  closed_P := isClosedSet_pushForward K 𝒱 (closure K S) hN.2.1
  closed_E := isClosedSet_pushForward K 𝒱 (mouth K S) hN.2.1
  subset := pushForward_mono K 𝒱 (mouth_subset_closure K S) N
  subset_N := pushForward_subset_right K 𝒱 (closure K S) N
  forward_sdiff := by
    rw [pushForward_closure_sdiff_pushForward_mouth_eq K 𝔽 hS hN]
    exact hN.2.2.1
  exit_trap := mvMapSet_pushForward_inter_subset K 𝒱 (mouth K S) N
  forward_P := mvMapSet_pushForward_inter_subset K 𝒱 (closure K S) N
  invPart_sdiff_eq := by
    rw [pushForward_closure_sdiff_pushForward_mouth_eq K 𝔽 hS hN]
    exact hS.isInvariantSet.2

end Theorem18

end PushForward

/-! ### 3. Intermediate multivector field $\mathcal{V}_1 \overline{\cap} \mathcal{V}_2$ and
Theorem 19 -/

section InterMultivectorField

variable {ι : Type*} (K : AbstractSimplicialComplex ι)

/-- The intermediate multivector field
$\mathcal{V}_1 \overline{\cap} \mathcal{V}_2 := \{V_1 \cap V_2 \mid V_1 \in \mathcal{V}_1,\,
V_2 \in \mathcal{V}_2,\, V_1 \cap V_2 \neq \emptyset\}$
formed by nonempty pairwise intersections of multivectors. -/
def interMultivectorField (𝒱₁ 𝒱₂ : MultivectorField K) : MultivectorField K where
  parts := {W : Set (Finset ι) | ∃ V₁ ∈ 𝒱₁.parts, ∃ V₂ ∈ 𝒱₂.parts, W = V₁ ∩ V₂ ∧ W.Nonempty}
  nonempty_of_mem := by
    rintro _ ⟨_, _, _, _, _, hne⟩
    exact hne
  convex_of_mem := by
    rintro _ ⟨V₁, hV₁, V₂, hV₂, rfl, _⟩
    exact (𝒱₁.convex_of_mem hV₁).inter (𝒱₂.convex_of_mem hV₂)
  pairwiseDisjoint := by
    rintro _ ⟨V₁, hV₁, V₂, hV₂, rfl, _⟩ _ ⟨U₁, hU₁, U₂, hU₂, rfl, _⟩ hne
    dsimp [Function.onFun, id]
    rw [Set.disjoint_left]
    intro σ ⟨hσV₁, hσV₂⟩ ⟨hσU₁, hσU₂⟩
    apply hne
    have h1 : V₁ = U₁ := by
      by_contra h1ne
      exact Set.disjoint_left.mp (𝒱₁.pairwiseDisjoint hV₁ hU₁ h1ne) hσV₁ hσU₁
    have h2 : V₂ = U₂ := by
      by_contra h2ne
      exact Set.disjoint_left.mp (𝒱₂.pairwiseDisjoint hV₂ hU₂ h2ne) hσV₂ hσU₂
    rw [h1, h2]
  sUnion_eq := by
    apply Set.Subset.antisymm
    · rintro σ ⟨_, ⟨V₁, hV₁, _, _, rfl, _⟩, hσV₁, _⟩
      exact (𝒱₁.convex_of_mem hV₁).1 hσV₁
    · intro σ hσK
      refine ⟨multivectorOf 𝒱₁ σ ∩ multivectorOf 𝒱₂ σ,
        ⟨multivectorOf 𝒱₁ σ, multivectorOf_mem_parts 𝒱₁ hσK,
         multivectorOf 𝒱₂ σ, multivectorOf_mem_parts 𝒱₂ hσK, rfl,
         ⟨σ, mem_multivectorOf 𝒱₁ hσK, mem_multivectorOf 𝒱₂ hσK⟩⟩,
        mem_multivectorOf 𝒱₁ hσK, mem_multivectorOf 𝒱₂ hσK⟩

variable {K}

/-- The multivector of $\sigma$ in $\mathcal{V}_1 \overline{\cap} \mathcal{V}_2$ is
$[\sigma]_{\mathcal{V}_1} \cap [\sigma]_{\mathcal{V}_2}$. -/
lemma multivectorOf_interMultivectorField (𝒱₁ 𝒱₂ : MultivectorField K) (σ : Finset ι) :
    multivectorOf (interMultivectorField K 𝒱₁ 𝒱₂) σ =
      multivectorOf 𝒱₁ σ ∩ multivectorOf 𝒱₂ σ := by
  by_cases hσK : σ ∈ K.faces
  · exact multivectorOf_eq_of_mem (interMultivectorField K 𝒱₁ 𝒱₂)
      ⟨multivectorOf 𝒱₁ σ, multivectorOf_mem_parts 𝒱₁ hσK,
       multivectorOf 𝒱₂ σ, multivectorOf_mem_parts 𝒱₂ hσK, rfl,
       ⟨σ, mem_multivectorOf 𝒱₁ hσK, mem_multivectorOf 𝒱₂ hσK⟩⟩
      ⟨mem_multivectorOf 𝒱₁ hσK, mem_multivectorOf 𝒱₂ hσK⟩
  · rw [multivectorOf_of_notMem _ hσK, multivectorOf_of_notMem _ hσK,
      multivectorOf_of_notMem _ hσK, Set.inter_self]

/-- The dynamical map of $\mathcal{V}_1 \overline{\cap} \mathcal{V}_2$ satisfies
$F_{\mathcal{V}_1 \overline{\cap} \mathcal{V}_2}(\sigma) = F_{\mathcal{V}_1}(\sigma) \cap
F_{\mathcal{V}_2}(\sigma)$. -/
lemma mvMap_interMultivectorField (𝒱₁ 𝒱₂ : MultivectorField K) (σ : Finset ι) :
    mvMap K (interMultivectorField K 𝒱₁ 𝒱₂) σ = mvMap K 𝒱₁ σ ∩ mvMap K 𝒱₂ σ := by
  rw [mvMap_def, mvMap_def, mvMap_def, multivectorOf_interMultivectorField]
  ext τ
  simp only [Set.mem_union, Set.mem_inter_iff]
  tauto

lemma mvMapSet_interMultivectorField_subset (𝒱₁ 𝒱₂ : MultivectorField K) (A : Set (Finset ι)) :
    mvMapSet K (interMultivectorField K 𝒱₁ 𝒱₂) A ⊆ mvMapSet K 𝒱₁ A ∩ mvMapSet K 𝒱₂ A := by
  rintro τ ⟨_, ⟨σ, rfl⟩, _, ⟨hσA, rfl⟩, hτ⟩
  rw [mvMap_interMultivectorField] at hτ
  exact ⟨Set.mem_biUnion hσA hτ.1, Set.mem_biUnion hσA hτ.2⟩

variable (K)

/-- Idempotence of the intermediate multivector field:
$\mathcal{V} \overline{\cap} \mathcal{V} = \mathcal{V}$. -/
@[simp]
lemma interMultivectorField_self (𝒱 : MultivectorField K) :
    interMultivectorField K 𝒱 𝒱 = 𝒱 := by
  ext V
  constructor
  · rintro ⟨V₁, hV₁, V₂, hV₂, rfl, σ, hσ1, hσ2⟩
    have heq : V₁ = V₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (𝒱.pairwiseDisjoint hV₁ hV₂ hne) hσ1 hσ2
    rw [heq, Set.inter_self]
    exact hV₂
  · intro hV
    exact ⟨V, hV, V, hV, (Set.inter_self V).symm, 𝒱.nonempty_of_mem hV⟩

section Theorem19

variable [LinearOrder ι] (𝔽 : Type*) [Field 𝔽]

/-- **Theorem 19 (`\label{thm:intersecting_index_pairs}`, citing `[DMS2020, Theorem 10]`)**:
if $(P_1, E_1)$ and $(P_2, E_2)$ are index pairs in $N$ under $\mathcal{V}_1$ and
$\mathcal{V}_2$, respectively, then $(P_1 \cap P_2, E_1 \cap E_2)$ is an index pair in $N$ under
$\mathcal{V}_1 \overline{\cap} \mathcal{V}_2$. -/
theorem IsIndexPairIn.inter
    {𝒱₁ 𝒱₂ : MultivectorField K} {S₁ S₂ N P₁ E₁ P₂ E₂ : Set (Finset ι)}
    (h1 : IsIndexPairIn K 𝔽 𝒱₁ S₁ N P₁ E₁) (h2 : IsIndexPairIn K 𝔽 𝒱₂ S₂ N P₂ E₂) :
    IsIndexPairIn K 𝔽 (interMultivectorField K 𝒱₁ 𝒱₂)
      (invPart K 𝔽 (interMultivectorField K 𝒱₁ 𝒱₂) ((P₁ ∩ P₂) \ (E₁ ∩ E₂)))
      N (P₁ ∩ P₂) (E₁ ∩ E₂) := by
  refine isIndexPairIn_of_conds K 𝔽 h1.isolating_N.2.1
    (h1.closed_P.inter h2.closed_P) (h1.closed_E.inter h2.closed_E)
    (Set.inter_subset_inter h1.subset h2.subset)
    (Set.inter_subset_left.trans h1.subset_N)
    ?_ ?_ ?_
  · rintro τ ⟨_, ⟨σ, rfl⟩, _, ⟨⟨⟨hσP₁, hσP₂⟩, hσE⟩, rfl⟩, hτ⟩
    rw [mvMap_interMultivectorField] at hτ
    by_cases hσE₁ : σ ∈ E₁
    · have hσE₂ : σ ∉ E₂ := fun h ↦ hσE ⟨hσE₁, h⟩
      exact h2.forward_sdiff (Set.mem_biUnion ⟨hσP₂, hσE₂⟩ hτ.2)
    · exact h1.forward_sdiff (Set.mem_biUnion ⟨hσP₁, hσE₁⟩ hτ.1)
  · rintro τ ⟨hτ, hτN⟩
    have hτ' := mvMapSet_interMultivectorField_subset 𝒱₁ 𝒱₂ (E₁ ∩ E₂) hτ
    exact ⟨h1.exit_trap ⟨mvMapSet_mono K 𝒱₁ Set.inter_subset_left hτ'.1, hτN⟩,
           h2.exit_trap ⟨mvMapSet_mono K 𝒱₂ Set.inter_subset_right hτ'.2, hτN⟩⟩
  · rintro τ ⟨hτ, hτN⟩
    have hτ' := mvMapSet_interMultivectorField_subset 𝒱₁ 𝒱₂ (P₁ ∩ P₂) hτ
    exact ⟨h1.forward_P ⟨mvMapSet_mono K 𝒱₁ Set.inter_subset_left hτ'.1, hτN⟩,
           h2.forward_P ⟨mvMapSet_mono K 𝒱₂ Set.inter_subset_right hτ'.2, hτN⟩⟩

end Theorem19

end InterMultivectorField

/-! ### 4. Propositions 20–21 and Theorem 22 (Section 5.2) -/

section SameInvariantSet

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι) (𝔽 : Type*) [Field 𝔽]

/-- **Proposition 20 (`\label{prop:p_isolates}`, citing `[LKMW2020, Proposition 5.2]`)**:
if $(P, E)$ is an index pair for $S$ under $\mathcal{V}$, then $P$ is an isolating set for $S$. -/
theorem IsIndexPair.isIsolatingSet_P
    {𝒱 : MultivectorField K} {S P E : Set (Finset ι)}
    (hPE : IsIndexPair K 𝔽 𝒱 S P E) :
    IsIsolatingSet K 𝔽 𝒱 S P := by
  have hS_sub : S ⊆ P \ E := by
    rw [← hPE.invPart_sdiff_eq]
    exact invPart_subset K 𝔽 𝒱 (P \ E)
  refine ⟨hPE.isolated.isInvariantSet, hPE.closed_P,
    (mvMapSet_mono K 𝒱 hS_sub).trans hPE.forward_sdiff, ?_⟩
  intro n ρ hρ hρ0 hρn i hi0 hin
  have hρ_not_E : ∀ j : ℤ, 0 ≤ j → j ≤ (n : ℤ) → ρ j ∉ E := by
    intro j hj0 hjn hjE
    have hreach : ∀ d : ℕ, j + (d : ℤ) ≤ (n : ℤ) → ρ (j + (d : ℤ)) ∈ E := by
      intro d
      induction d with
      | zero => intro _; simpa using hjE
      | succ d ih =>
        intro hjd
        have hprev : ρ (j + (d : ℤ)) ∈ E := ih (by lia)
        have hstep : ρ (j + (d : ℤ) + 1) ∈ mvMap K 𝒱 (ρ (j + (d : ℤ))) :=
          hρ.2 (j + (d : ℤ)) (by lia) (by lia)
        have hmemP : ρ (j + (d : ℤ) + 1) ∈ P := hρ.1 (j + (d : ℤ) + 1) (by lia) (by lia)
        have heq : j + ((d + 1 : ℕ) : ℤ) = j + (d : ℤ) + 1 := by lia
        rw [heq]
        exact hPE.exit_trap ⟨Set.mem_biUnion hprev hstep, hmemP⟩
    have hnE : ρ n ∈ E := by
      have h := hreach (n - j.toNat) (by lia)
      have heq : j + ((n - j.toNat : ℕ) : ℤ) = (n : ℤ) := by lia
      rwa [heq] at h
    exact (hS_sub hρn).2 hnE
  have hρPE : IsPath K 𝒱 (P \ E) n ρ :=
    ⟨fun j hj0 hjn ↦ ⟨hρ.1 j hj0 hjn, hρ_not_E j hj0 hjn⟩, hρ.2⟩
  obtain ⟨_, ρ_neg, hnegPE, hneg_ess, i₀, hi₀⟩ := hPE.invPart_sdiff_eq.symm ▸ hρ0
  obtain ⟨_, ρ_pos, hposPE, hpos_ess, i₁, hi₁⟩ := hPE.invPart_sdiff_eq.symm ▸ hρn
  let ρ_neg' : ℤ → Finset ι := fun t ↦ ρ_neg (t + i₀)
  let ρ_pos' : ℤ → Finset ι := fun t ↦ ρ_pos (t + (i₁ - (n : ℤ)))
  have hneg'_0 : ρ_neg' 0 = ρ 0 := by simp [ρ_neg', hi₀]
  have hpos'_n : ρ_pos' n = ρ n := by
    dsimp [ρ_pos']
    have hidx : (n : ℤ) + (i₁ - (n : ℤ)) = i₁ := by lia
    rw [hidx, hi₁]
  obtain ⟨r, hrPE, hress, hr_eq⟩ := IsEssentialSolution.gluePath K 𝔽
    (Set.sdiff_subset.trans hPE.closed_P.subset_faces)
    (fun t ↦ hnegPE (t + i₀)) (IsEssentialSolution.shift K 𝔽 hneg_ess i₀)
    hρPE hneg'_0 hpos'_n
    (fun t ↦ hposPE (t + (i₁ - (n : ℤ)))) (IsEssentialSolution.shift K 𝔽 hpos_ess (i₁ - (n : ℤ)))
  rw [← hPE.invPart_sdiff_eq]
  exact ⟨hρPE.1 i hi0 hin, r, hrPE, hress, i, hr_eq i hi0 hin⟩

/-- **Proposition 21**: if $(P, E)$ is an index pair for $S$
under $\mathcal{V}$, then $(P, E)$ is an index pair for $S$ in $P$ under $\mathcal{V}$. -/
theorem IsIndexPair.toIsIndexPairIn_self
    {𝒱 : MultivectorField K} {S P E : Set (Finset ι)}
    (hPE : IsIndexPair K 𝔽 𝒱 S P E) :
    IsIndexPairIn K 𝔽 𝒱 S P P E where
  isolated := hPE.isolated
  isolating_N := hPE.isIsolatingSet_P K 𝔽
  closed_P := hPE.closed_P
  closed_E := hPE.closed_E
  subset := hPE.subset
  subset_N := Set.Subset.refl P
  forward_sdiff := hPE.forward_sdiff
  exit_trap := hPE.exit_trap
  forward_P := Set.inter_subset_right
  invPart_sdiff_eq := hPE.invPart_sdiff_eq

/-- **Theorem 22**: if $(P_1, E_1)$ and
$(P_2, E_2)$ are index pairs for the same isolated invariant set $S$ in $N$ under $\mathcal{V}$,
then $(P_1 \cap P_2, E_1 \cap E_2)$ is an index pair for $S$ in $N$ under $\mathcal{V}$. -/
theorem IsIndexPairIn.inter_same
    {𝒱 : MultivectorField K} {S N P₁ E₁ P₂ E₂ : Set (Finset ι)}
    (h1 : IsIndexPairIn K 𝔽 𝒱 S N P₁ E₁) (h2 : IsIndexPairIn K 𝔽 𝒱 S N P₂ E₂) :
    IsIndexPairIn K 𝔽 𝒱 S N (P₁ ∩ P₂) (E₁ ∩ E₂) := by
  have hinter := h1.inter K 𝔽 h2
  rw [interMultivectorField_self K 𝒱] at hinter
  have heq_S : invPart K 𝔽 𝒱 ((P₁ ∩ P₂) \ (E₁ ∩ E₂)) = S := by
    apply Set.Subset.antisymm
    · rintro σ ⟨hσ_mem, ρ, hρ_mem, hρ_ess, i₀, hi₀⟩
      have hS_eq : S = invPart K 𝔽 𝒱 (P₁ \ E₁) := h1.invPart_sdiff_eq.symm
      rw [hS_eq]
      refine ⟨⟨hσ_mem.1.1, fun hσE₁ ↦ ?_⟩, ρ, fun t ↦ ⟨(hρ_mem t).1.1, fun htE₁ ↦ ?_⟩,
        hρ_ess, i₀, hi₀⟩
      · have hnot : ¬ (∀ t : ℤ, ρ t ∈ P₁ \ E₁) := fun hall ↦ (hall i₀).2 (hi₀.symm ▸ hσE₁)
        push Not at hnot
        obtain ⟨i₁, hi₁⟩ := hnot
        have hi₁E₁ : ρ i₁ ∈ E₁ := by
          by_contra hnotE₁
          exact hi₁ ⟨(hρ_mem i₁).1.1, hnotE₁⟩
        have hnot2 : ¬ (∀ t : ℤ, ρ t ∈ P₂ \ E₂) := by
          intro hall2
          have hσS : σ ∈ S := by
            rw [← h2.invPart_sdiff_eq]
            exact ⟨⟨hσ_mem.1.2, hi₀ ▸ (hall2 i₀).2⟩, ρ, hall2, hρ_ess, i₀, hi₀⟩
          have hσPE₁ : σ ∈ P₁ \ E₁ := by
            rw [← h1.invPart_sdiff_eq] at hσS
            exact (invPart_subset K 𝔽 𝒱 (P₁ \ E₁)) hσS
          exact hσPE₁.2 hσE₁
        push Not at hnot2
        obtain ⟨i₂, hi₂⟩ := hnot2
        have hi₂E₂ : ρ i₂ ∈ E₂ := by
          by_contra hnotE₂
          exact hi₂ ⟨(hρ_mem i₂).1.2, hnotE₂⟩
        have htrap₁ : ∀ d : ℕ, ρ (i₁ + (d : ℤ)) ∈ E₁ := by
          intro d
          induction d with
          | zero => simpa using hi₁E₁
          | succ d ih =>
            have hstep : ρ (i₁ + (d : ℤ) + 1) ∈ mvMap K 𝒱 (ρ (i₁ + (d : ℤ))) :=
              hρ_ess.1.2 (i₁ + (d : ℤ))
            have hmemN : ρ (i₁ + (d : ℤ) + 1) ∈ N := h1.subset_N (hρ_mem _).1.1
            have heq : i₁ + ((d + 1 : ℕ) : ℤ) = i₁ + (d : ℤ) + 1 := by lia
            rw [heq]
            exact h1.exit_trap ⟨Set.mem_biUnion ih hstep, hmemN⟩
        have htrap₂ : ∀ d : ℕ, ρ (i₂ + (d : ℤ)) ∈ E₂ := by
          intro d
          induction d with
          | zero => simpa using hi₂E₂
          | succ d ih =>
            have hstep : ρ (i₂ + (d : ℤ) + 1) ∈ mvMap K 𝒱 (ρ (i₂ + (d : ℤ))) :=
              hρ_ess.1.2 (i₂ + (d : ℤ))
            have hmemN : ρ (i₂ + (d : ℤ) + 1) ∈ N := h2.subset_N (hρ_mem _).1.2
            have heq : i₂ + ((d + 1 : ℕ) : ℤ) = i₂ + (d : ℤ) + 1 := by lia
            rw [heq]
            exact h2.exit_trap ⟨Set.mem_biUnion ih hstep, hmemN⟩
        let m : ℤ := max i₁ i₂
        have hmE₁ : ρ m ∈ E₁ := by
          have h := htrap₁ (m - i₁).toNat
          have heq : i₁ + (((m - i₁).toNat : ℕ) : ℤ) = m := by dsimp [m]; lia
          rwa [heq] at h
        have hmE₂ : ρ m ∈ E₂ := by
          have h := htrap₂ (m - i₂).toNat
          have heq : i₂ + (((m - i₂).toNat : ℕ) : ℤ) = m := by dsimp [m]; lia
          rwa [heq] at h
        exact (hρ_mem m).2 ⟨hmE₁, hmE₂⟩
      · have hnot2 : ¬ (∀ s : ℤ, ρ s ∈ P₂ \ E₂) := by
          intro hall2
          have htS : ρ t ∈ S := by
            rw [← h2.invPart_sdiff_eq]
            exact ⟨⟨(hρ_mem t).1.2, (hall2 t).2⟩, ρ, hall2, hρ_ess, t, rfl⟩
          have htPE₁ : ρ t ∈ P₁ \ E₁ := by
            rw [← h1.invPart_sdiff_eq] at htS
            exact (invPart_subset K 𝔽 𝒱 (P₁ \ E₁)) htS
          exact htPE₁.2 htE₁
        push Not at hnot2
        obtain ⟨i₂, hi₂⟩ := hnot2
        have hi₂E₂ : ρ i₂ ∈ E₂ := by
          by_contra hnotE₂
          exact hi₂ ⟨(hρ_mem i₂).1.2, hnotE₂⟩
        have htrap₁ : ∀ d : ℕ, ρ (t + (d : ℤ)) ∈ E₁ := by
          intro d
          induction d with
          | zero => simpa using htE₁
          | succ d ih =>
            have hstep : ρ (t + (d : ℤ) + 1) ∈ mvMap K 𝒱 (ρ (t + (d : ℤ))) :=
              hρ_ess.1.2 (t + (d : ℤ))
            have hmemN : ρ (t + (d : ℤ) + 1) ∈ N := h1.subset_N (hρ_mem _).1.1
            have heq : t + ((d + 1 : ℕ) : ℤ) = t + (d : ℤ) + 1 := by lia
            rw [heq]
            exact h1.exit_trap ⟨Set.mem_biUnion ih hstep, hmemN⟩
        have htrap₂ : ∀ d : ℕ, ρ (i₂ + (d : ℤ)) ∈ E₂ := by
          intro d
          induction d with
          | zero => simpa using hi₂E₂
          | succ d ih =>
            have hstep : ρ (i₂ + (d : ℤ) + 1) ∈ mvMap K 𝒱 (ρ (i₂ + (d : ℤ))) :=
              hρ_ess.1.2 (i₂ + (d : ℤ))
            have hmemN : ρ (i₂ + (d : ℤ) + 1) ∈ N := h2.subset_N (hρ_mem _).1.2
            have heq : i₂ + ((d + 1 : ℕ) : ℤ) = i₂ + (d : ℤ) + 1 := by lia
            rw [heq]
            exact h2.exit_trap ⟨Set.mem_biUnion ih hstep, hmemN⟩
        let m : ℤ := max t i₂
        have hmE₁ : ρ m ∈ E₁ := by
          have h := htrap₁ (m - t).toNat
          have heq : t + (((m - t).toNat : ℕ) : ℤ) = m := by dsimp [m]; lia
          rwa [heq] at h
        have hmE₂ : ρ m ∈ E₂ := by
          have h := htrap₂ (m - i₂).toNat
          have heq : i₂ + (((m - i₂).toNat : ℕ) : ℤ) = m := by dsimp [m]; lia
          rwa [heq] at h
        exact (hρ_mem m).2 ⟨hmE₁, hmE₂⟩
    · have hS1 : S ⊆ P₁ \ E₁ := by
        rw [← h1.invPart_sdiff_eq]; exact invPart_subset K 𝔽 𝒱 (P₁ \ E₁)
      have hS2 : S ⊆ P₂ \ E₂ := by
        rw [← h2.invPart_sdiff_eq]; exact invPart_subset K 𝔽 𝒱 (P₂ \ E₂)
      have hS12 : S ⊆ (P₁ ∩ P₂) \ (E₁ ∩ E₂) :=
        fun σ hσ ↦ ⟨⟨(hS1 hσ).1, (hS2 hσ).1⟩, fun hE ↦ (hS1 hσ).2 hE.1⟩
      calc S = invPart K 𝔽 𝒱 S := h1.isolated.isInvariantSet.2.symm
        _ ⊆ invPart K 𝔽 𝒱 ((P₁ ∩ P₂) \ (E₁ ∩ E₂)) := invPart_mono K 𝔽 𝒱 hS12
  rwa [heq_S] at hinter

end SameInvariantSet

end Papers.arxiv_2203_05727
