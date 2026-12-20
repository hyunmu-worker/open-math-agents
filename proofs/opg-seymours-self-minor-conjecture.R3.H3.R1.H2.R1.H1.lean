import OMAReductions.R_opg_seymours_self_minor_conjecture_R3_H3_R1_H2_R1

-- Credit: @hyunmu-worker
/-!
# A simultaneous shift preserving the separator neighbourhood and internal types

A finite set of colours suffices even when the internal adjacency table changes.
Colour a vertex by the whole table, its type and the set of neighbours in the
finite boundary. Compare the vectors of colour multiplicities and shift along a
nondecreasing subsequence. The exterior is fixed and the first piece is missed.
-/

open SimpleGraph

/-- Simultaneously shift a subsequence of finite disjoint sets and preserve
every colour. Everything outside the selected subsequence is fixed. -/
theorem SeymourPieceShift.colourShift {V : Type*} {A : Type*} [Finite A] (P : ℕ → Set V)
    (fin : ∀ n, (P n).Finite) (sep : Pairwise fun i j => Disjoint (P i) (P j))
    (c : V → A) :
    ∃ (s : ℕ ↪o ℕ) (f : V ↪ V),
      (∀ i, ∀ x ∈ P (s i), f x ∈ P (s (i+1))) ∧
      (∀ x, (∀ i, x ∉ P (s i)) → f x = x) ∧
      (∀ x, c (f x) = c x) ∧ (∀ x ∈ P (s 0), x ∉ Set.range f) := by
  classical
  let F (i : ℕ) (a : A) := {x : V // x ∈ P i ∧ c x = a}
  let small (i : ℕ) (a : A) : Fintype (F i a) :=
    ((fin i).subset (show {x | x ∈ P i ∧ c x = a} ⊆ P i from fun _ h => h.1)).fintype
  let count (i : ℕ) (a : A) := Fintype.card (F i a)
  obtain ⟨s, inc⟩ := wellQuasiOrdered_le.exists_monotone_subseq count
  have emb (i : ℕ) (a : A) : Nonempty (F (s i) a ↪ F (s (i+1)) a) :=
    Function.Embedding.nonempty_of_card_le (inc i (i+1) (Nat.le_succ _) a)
  let e (i : ℕ) (a : A) := (emb i a).some
  let m (i : ℕ) (x : V) (h : x ∈ P (s i)) := (e i (c x) ⟨x,h,rfl⟩).val
  have aux (i : ℕ) (a b : A) (x : F (s i) a) (y : F (s i) b)
      (eq : (e i a x).val = (e i b y).val) : x.val = y.val := by
    have ab : a = b := (e i a x).property.2.symm.trans
      ((congrArg c eq).trans (e i b y).property.2)
    subst b
    exact congrArg Subtype.val ((e i a).injective (Subtype.ext eq))
  have unique {i j : ℕ} {x : V} (hi : x ∈ P (s i)) (hj : x ∈ P (s j)) : i = j := by
    by_contra ne
    exact Set.disjoint_left.mp (sep (s.injective.ne ne)) hi hj
  let f (x : V) : V :=
    if h : ∃ i, x ∈ P (s i) then m h.choose x h.choose_spec else x
  have onPiece (i : ℕ) (x : V) (hx : x ∈ P (s i)) : f x = m i x hx := by
    have h : ∃ j, x ∈ P (s j) := ⟨i,hx⟩
    simp only [f, dif_pos h]
    have eq := unique h.choose_spec hx
    subst i
    rfl
  have land (i : ℕ) (x : V) (hx : x ∈ P (s i)) : f x ∈ P (s (i+1)) := by
    rw [onPiece i x hx]
    exact (e i (c x) ⟨x,hx,rfl⟩).property.1
  have fixed (x : V) (hx : ∀ i, x ∉ P (s i)) : f x = x :=
    dif_neg (not_exists.mpr hx)
  have pre (i : ℕ) (x : V) (hx : f x ∈ P (s i)) :
      ∃ j, x ∈ P (s j) ∧ j+1 = i := by
    by_cases h : ∃ j, x ∈ P (s j)
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,hj,unique (land j x hj) hx⟩
    · rw [fixed x (not_exists.mp h)] at hx
      exact (h ⟨i,hx⟩).elim
  have inj : Function.Injective f := by
    intro x y eq
    by_cases h : ∃ i, f x ∈ P (s i)
    · obtain ⟨i,hi⟩ := h
      obtain ⟨j,hj,rfl⟩ := pre i x hi
      obtain ⟨k,hk,hkj⟩ := pre (j+1) y (eq ▸ hi)
      have kj := Nat.succ.inj hkj
      subst k
      rw [onPiece j x hj, onPiece j y hk] at eq
      exact aux j (c x) (c y) ⟨x,hj,rfl⟩ ⟨y,hk,rfl⟩ eq
    · have fx := fixed x (fun i hx => h ⟨i+1,land i x hx⟩)
      have fy := fixed y (fun i hy => h ⟨i+1,eq.symm ▸ land i y hy⟩)
      exact fx.symm.trans (eq.trans fy)
  refine ⟨s,⟨f,inj⟩,land,fixed,?_,?_⟩
  · intro x
    change c (f x) = c x
    by_cases h : ∃ i, x ∈ P (s i)
    · obtain ⟨i,hx⟩ := h
      rw [onPiece i x hx]
      exact (e i (c x) ⟨x,hx,rfl⟩).property.2
    · rw [fixed x (not_exists.mp h)]
  · rintro x hx ⟨y,rfl⟩
    obtain ⟨j,_,hj⟩ := pre 0 y hx
    exact Nat.succ_ne_zero j hj

/-- Dickson's lemma applies to the counts of a finite set of triples. -/
theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R1_H2_R1.H1 := by
  classical
  intro V G S P k fin sep off boundary desc
  choose t E table using desc
  let idx (x : V) := if h : ∃ i, x ∈ P i then h.choose else 0
  have idx_eq (i : ℕ) (x : V) (hx : x ∈ P i) : idx x = i := by
    have h : ∃ j, x ∈ P j := ⟨i,hx⟩
    rw [show idx x = h.choose from dif_pos h]
    by_contra ne
    exact Set.disjoint_left.mp (sep ne) h.choose_spec hx
  let c (x : V) : Set ↥S × Fin (k+1) × (Fin (k+1) → Fin (k+1) → Prop) :=
    ({a | G.Adj x a.val}, t (idx x) x, E (idx x))
  obtain ⟨s, f, land, fixed, colour, omitted⟩ := SeymourPieceShift.colourShift P fin sep c
  have typed (i : ℕ) (x : V) (hx : x ∈ P (s i)) :
      t (s (i+1)) (f x) = t (s i) x ∧ E (s (i+1)) = E (s i) := by
    have eq := congrArg Prod.snd (colour x)
    change (t (idx (f x)) (f x), E (idx (f x))) = (t (idx x) x, E (idx x)) at eq
    rw [idx_eq _ _ (land i x hx), idx_eq _ _ hx] at eq
    exact Prod.mk.inj eq
  have pinned {y : V} (hy : y ∈ S) : f y = y :=
    fixed y (fun i hi => Set.disjoint_left.mp (off (s i)) hi hy)
  have move (i : ℕ) (x y : V) (hx : x ∈ P (s i)) (edge : G.Adj x y) :
      G.Adj (f x) (f y) := by
    rcases boundary _ x hx y edge with inside | atS
    · apply (table _ _ (land i x hx) _ (land i y inside) (f.injective.ne edge.ne)).mpr
      rw [(typed i x hx).2, (typed i x hx).1, (typed i y inside).1]
      exact (table _ x hx y inside edge.ne).mp edge
    · rw [pinned atS]
      change (⟨y,atS⟩ : ↥S) ∈ (c (f x)).1
      rw [colour]
      exact edge
  have maps (x y : V) (edge : G.Adj x y) : G.Adj (f x) (f y) := by
    by_cases hx : ∃ i, x ∈ P (s i)
    · obtain ⟨i,hi⟩ := hx
      exact move i x y hi edge
    by_cases hy : ∃ j, y ∈ P (s j)
    · obtain ⟨j,hj⟩ := hy
      exact (move j y x hj edge.symm).symm
    rwa [fixed x (not_exists.mp hx), fixed y (not_exists.mp hy)]
  exact ⟨f, s 0, maps, omitted, fun x h => fixed x (fun i => h (s i))⟩
