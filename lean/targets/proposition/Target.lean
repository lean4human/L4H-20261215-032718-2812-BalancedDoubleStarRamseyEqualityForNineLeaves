import Mathlib

def wishpool_target_prop : Prop :=
  let doubleStar : SimpleGraph (Bool ⊕ (Fin 9 ⊕ Fin 9)) :=
    { Adj := fun u v =>
        match u, v with
        | .inl b, .inl d => b ≠ d
        | .inl b, .inr (.inl _) | .inr (.inl _), .inl b => b = false
        | .inl b, .inr (.inr _) | .inr (.inr _), .inl b => b = true
        | .inr _, .inr _ => False
      symm := ⟨by
        intro u v
        rcases u with (u | (u | u)) <;> rcases v with (v | (v | v))
        all_goals first | exact Ne.symm | exact id⟩
      loopless := ⟨by rintro (b | (i | i)) <;> simp⟩ }
  ∀ χ : SimpleGraph.TopEdgeLabeling (Fin 20) (Fin 3),
    ∃ (c : Fin 3) (f : (Bool ⊕ (Fin 9 ⊕ Fin 9)) ≃ Fin 20),
      doubleStar.map f.toEmbedding ≤ (χ.labelGraph c)ᶜ
