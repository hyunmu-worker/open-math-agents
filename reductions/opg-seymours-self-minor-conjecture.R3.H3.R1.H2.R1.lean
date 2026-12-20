import OMAReductions.R_opg_seymours_self_minor_conjecture_R3_H3_R1

-- Credit: @hyunmu-worker
/-!
# Shifting finite pieces of bounded neighbourhood diversity

For each finite separator and each bound on the number of vertex types, only
finitely many finite components of that complexity need remain in the mixed
case. The internal adjacency table can vary with the component. The pieces
can have unbounded order and treewidth, for example growing cliques.

The proof of H1 matches the table, type and neighbourhood on the separator
simultaneously. The injection fixes the exterior and misses an entire piece.
H2 retains the hypotheses of the mixed case from @para1lel. It is left open.
For the singleton model construction see also @csjune in
https://github.com/lefttosolve2/open-math-agents/blob/0e01f9a2bf1bd6db2ca523df72cfc8581b7f8ae1/reductions/opg-seymours-self-minor-conjecture.R2.H2.R1.lean
-/

namespace OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R1_H2_R1
open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

/-- An edge-preserving injection missing a piece and fixing the exterior. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (S : Finset V) (P : ℕ → Set V) (k : ℕ),
    (∀ i, (P i).Finite) →
    (Pairwise fun i j => Disjoint (P i) (P j)) →
    (∀ i, Disjoint (P i) (↑S : Set V)) →
    (∀ i, ∀ x ∈ P i, ∀ y, G.Adj x y → y ∈ P i ∨ y ∈ S) →
    (∀ i, ∃ t : V → Fin (k+1), ∃ E : Fin (k+1) → Fin (k+1) → Prop,
      ∀ x ∈ P i, ∀ y ∈ P i, x ≠ y → (G.Adj x y ↔ E (t x) (t y))) →
    ∃ (f : V ↪ V) (i : ℕ), (∀ x y, G.Adj x y → G.Adj (f x) (f y)) ∧
      (∀ x ∈ P i, x ∉ Set.range f) ∧ (∀ x, (∀ j, x ∉ P j) → f x = x)

/-- The residual mixed case, now with only finitely many finite components
of each bounded neighbourhood diversity after any finite deletion. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∃ v, (G.neighborSet v).Infinite) →
    (∃ r : ℕ ↪ V, ∀ n, G.Adj (r n) (r (n+1))) →
    (¬∃ F : Finset V, ∀ u v : V, G.Adj u v → u ∈ F ∨ v ∈ F) →
    (¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)) →
    (∀ r : ℕ ↪ V, (∀ n, G.Adj (r n) (r (n+1))) →
      (∃ i j, G.Adj (r i) (r j) ∧ ¬G.Adj (r (i+1)) (r (j+1))) ∨
      (∃ i x, x ∉ Set.range r ∧ G.Adj (r (i+1)) x ∧ ¬G.Adj (r (i+2)) x)) →
    (∀ (z : V) (k : ℕ), ¬∃ C : ℕ → Set V,
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i, (C i).Nonempty ∧ z ∉ C i) ∧
      (∀ i ⦃v w⦄, v ∈ C i → G.Adj v w → w ∈ C i ∨ w = z) ∧
      ∀ i, ∃ (I : Type) (T : SimpleGraph I) (bag : I → Finset (C i)), T.IsTree ∧
        (∀ t, (bag t).card ≤ k+1) ∧
        (∀ u v, (G.induce (C i)).Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t) ∧
        ∀ v, (T.induce {t | v ∈ bag t}).Connected) →
    (∀ (S : Finset V) (k : ℕ),
      {C : G.ComponentCompl S | (C : Set V).Finite ∧
        ∃ t : V → Fin (k+1), ∃ E : Fin (k+1) → Fin (k+1) → Prop,
          ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (G.Adj x y ↔ E (t x) (t y))}.Finite) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

/-- Infinitely many such components suffice, with no restriction on the rest of G. -/
theorem of_components (shift : H1) {V : Type} (G : SimpleGraph V)
    (S : Finset V) (k : ℕ)
    (many : {C : G.ComponentCompl S | (C : Set V).Finite ∧
        ∃ t : V → Fin (k+1), ∃ E : Fin (k+1) → Fin (k+1) → Prop,
          ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (G.Adj x y ↔ E (t x) (t y))}.Infinite) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  let e := many.natEmbedding _
  let C (i : ℕ) : G.ComponentCompl S := (e i).val
  let P (i : ℕ) : Set V := C i
  have sep : Pairwise fun i j => Disjoint (P i) (P j) :=
    fun _ _ ne => ComponentCompl.pairwise_disjoint
      ((Subtype.val_injective.comp e.injective).ne ne)
  have boundary (i : ℕ) (x : V) (hx : x ∈ P i) (y : V) (h : G.Adj x y) :
      y ∈ P i ∨ y ∈ S := by
    by_cases hy : y ∈ S
    · exact Or.inr hy
    · exact Or.inl (ComponentCompl.mem_of_adj (C := C i) x y hx hy h)
  obtain ⟨f, i, maps, omitted, _⟩ := shift V G S P k (fun j => (e j).property.1) sep
    (fun j => (C j).disjoint_right.symm) boundary (fun j => (e j).property.2)
  obtain ⟨z,hz⟩ := (C i).nonempty
  refine ⟨fun x => {f x}, ⟨fun _ => Connected.of_subsingleton,?_,?_⟩, Or.inl ⟨z,?_⟩⟩
  · intro x y hxy
    exact Set.disjoint_singleton.mpr (f.injective.ne hxy)
  · intro x y edge
    exact ⟨f x,rfl,f y,rfl,maps x y edge⟩
  · intro v hv
    exact omitted z hz ⟨v,(Set.mem_singleton_iff.mp hv).symm⟩

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R1.H2 := by
  intro shift rest V _ _ G conn deg ray cover clique obstruction tree
  by_contra noModel
  apply noModel
  apply rest V G conn deg ray cover clique obstruction tree
  intro S k
  by_contra many
  exact noModel (of_components shift G S k many)

end OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R1_H2_R1
