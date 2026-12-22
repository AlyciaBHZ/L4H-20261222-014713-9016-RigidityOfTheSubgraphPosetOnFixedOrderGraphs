import Mathlib.Combinatorics.SimpleGraph.Maps

def spansInside {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  ∃ e : Fin n ≃ Fin n, ∀ u v, G.Adj u v → H.Adj (e u) (e v)

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 5 ≤ n →
    ∀ f : SimpleGraph (Fin n) → SimpleGraph (Fin n),
      (∀ G H, spansInside G H ↔ spansInside (f G) (f H)) →
      (∀ H : SimpleGraph (Fin n), ∃ G, Nonempty ((f G).Iso H)) →
      ∀ G, Nonempty ((f G).Iso G)
