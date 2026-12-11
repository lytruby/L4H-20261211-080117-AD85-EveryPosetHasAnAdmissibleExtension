import Target

/-!
Every poset has an admissible extension. Take `Q = P ×ₗ ℕ` with the lexicographic order.
The fibres `{x | x.1 = p}` partition `Q`, and each fibre is order-isomorphic to `ℕ`
through the second coordinate. The map `p ↦ (p, 0)` is an order embedding.
-/

theorem admissible_fibre (P : Type) [PartialOrder P] (p : P) :
    IsOmegaChain {x : P ×ₗ ℕ | (ofLex x).1 = p} := by
  refine ⟨⟨⟨fun x => (ofLex x.1).2, fun m => ⟨toLex (p, m), rfl⟩, ?_, ?_⟩, ?_⟩⟩
  · rintro ⟨x, hx⟩
    apply Subtype.ext
    obtain ⟨⟨x1, x2⟩, rfl⟩ := toLex.surjective x
    have hx' : x1 = p := hx
    subst hx'
    rfl
  · intro m
    rfl
  · intro x y
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    obtain ⟨⟨x1, x2⟩, rfl⟩ := toLex.surjective x
    obtain ⟨⟨y1, y2⟩, rfl⟩ := toLex.surjective y
    have hx' : x1 = p := hx
    have hy' : y1 = p := hy
    subst hx' hy'
    show x2 ≤ y2 ↔ toLex ((_ : P), x2) ≤ toLex ((_ : P), y2)
    rw [Prod.Lex.toLex_le_toLex]
    simp

theorem wishpool_solution : wishpool_target_prop := by
  intro P _
  refine ⟨P ×ₗ ℕ, inferInstance, ?_, ?_⟩
  · refine ⟨Set.range (fun p : P => {x : P ×ₗ ℕ | (ofLex x).1 = p}), ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨p, hp⟩
      exact (Set.ext_iff.mp hp (toLex (p, 0))).mp rfl
    · intro a
      refine ⟨{x : P ×ₗ ℕ | (ofLex x).1 = (ofLex a).1}, ⟨⟨_, rfl⟩, rfl⟩, ?_⟩
      rintro S ⟨⟨q, rfl⟩, haS⟩
      have hq : (ofLex a).1 = q := haS
      rw [hq]
    · rintro S ⟨p, rfl⟩
      exact admissible_fibre P p
  · refine ⟨OrderEmbedding.ofMapLEIff (fun p : P => toLex (p, (0 : ℕ))) ?_⟩
    intro a b
    show toLex (a, (0 : ℕ)) ≤ toLex (b, 0) ↔ a ≤ b
    rw [Prod.Lex.toLex_le_toLex]
    simp [le_iff_lt_or_eq]
