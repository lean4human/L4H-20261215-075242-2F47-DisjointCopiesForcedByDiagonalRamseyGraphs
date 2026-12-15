import Mathlib

private def copies {v : ℕ} (c : ℕ) (G : SimpleGraph (Fin v)) :
    SimpleGraph (Fin c × Fin v) :=
  SimpleGraph.fromRel (fun u w ↦ u.1 = w.1 ∧ G.Adj u.2 w.2)

private def arrows {v a b : Type} (F : SimpleGraph v)
    (A : SimpleGraph a) (B : SimpleGraph b) : Prop :=
  ∀ R : SimpleGraph v, R ≤ F → A.IsContained R ∨ B.IsContained (F \ R)

private noncomputable def vertexRamsey {a b : Type}
    (A : SimpleGraph a) (B : SimpleGraph b) : ℕ :=
  sInf {N : ℕ | arrows (⊤ : SimpleGraph (Fin N)) A B}

def wishpool_target_prop : Prop :=
  ∀ (g : ℕ) (G : SimpleGraph (Fin g)) (n : ℕ) (f : ℕ) (F : SimpleGraph (Fin f)),
    0 < g → 0 < n → arrows F (copies n G) (copies n G) →
      (copies (vertexRamsey (copies n G) (copies n G) / g) G).IsContained F
