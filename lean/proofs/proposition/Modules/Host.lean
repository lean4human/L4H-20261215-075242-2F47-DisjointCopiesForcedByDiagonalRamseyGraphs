import Mathlib

open SimpleGraph
namespace Burr

def flock (k : ℕ) (G : SimpleGraph (Fin 6)) :=
  SimpleGraph.fromRel (fun u w : Fin k × Fin 6 => u.1 = w.1 ∧ G.Adj u.2 w.2)

def forces {V : Type} (F : SimpleGraph V) (G : SimpleGraph (Fin 6)) :=
  ∀ R : SimpleGraph V, R ≤ F → (flock 1 G).IsContained R ∨ (flock 1 G).IsContained (F \ R)

def splitGraph (n s : ℕ) : SimpleGraph (Fin n) where
  Adj i j := ¬ (i.val < s ↔ j.val < s)
  symm := ⟨by intro i j h p; exact h p.symm⟩
  loopless := ⟨fun _ h => h Iff.rfl⟩

abbrev G := splitGraph 6 3
abbrev F := splitGraph 70 5
def L (i : Fin 5) : Fin 70 := ⟨i.val, by omega⟩
def R (j : Fin 65) : Fin 70 := ⟨j.val + 5, by omega⟩
def left (i : Fin 3) : Fin 6 := ⟨i.val, by omega⟩
def right (i : Fin 3) : Fin 6 := ⟨i.val+3, by omega⟩

theorem edge {k : ℕ} (r : Fin k) (i j : Fin 3) :
    (flock k G).Adj (r,left i) (r,right j) := by
  apply (fromRel_adj _ _ _).mpr
  refine ⟨fun h => ?_,Or.inl ⟨rfl,?_⟩⟩
  · have u : i.val = j.val+3 := congrArg (fun p : Fin k × Fin 6 => p.2.val) h
    omega
  · change ¬ (i.val < 3 ↔ j.val+3 < 3)
    omega

theorem triple {n : ℕ} {β : Type} [Fintype β] (f : Fin n → β)
    (h : Fintype.card β * 2 < n) :
    ∃ b : β, ∃ u : Fin 3 ↪ Fin n, ∀ i, f (u i) = b := by
  classical
  obtain ⟨b,hb⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f
    (n := 2) (by simpa using h)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin 3) (β := ↥(Finset.univ.filter fun x => f x = b))
    (by rw [Fintype.card_fin,Fintype.card_coe]; exact hb)
  exact ⟨b,⟨fun i => (e i).val, fun _ _ a => e.injective (Subtype.ext a)⟩,
    fun i => (Finset.mem_filter.mp (e i).property).2⟩

def send (u : Fin 3 ↪ Fin 5) (v : Fin 3 ↪ Fin 65) (p : Fin 1 × Fin 6) : Fin 70 :=
  if h : p.2.val < 3 then L (u ⟨p.2.val,h⟩) else R (v ⟨p.2.val-3,by omega⟩)

theorem send_inj (u : Fin 3 ↪ Fin 5) (v : Fin 3 ↪ Fin 65) : Function.Injective (send u v) := by
  intro a b h
  suffices a.2.val = b.2.val from Prod.ext (Subsingleton.elim _ _) (Fin.ext this)
  unfold send L R at h
  split at h <;> split at h
  · have w := congrArg Fin.val h
    simp only at w
    have e := congrArg Fin.val (u.injective (Fin.ext w))
    exact e
  · have w := congrArg Fin.val h
    simp only at w
    omega
  · have w := congrArg Fin.val h
    simp only at w
    omega
  · have w := congrArg Fin.val h
    simp only [Nat.add_right_cancel_iff] at w
    have q := congrArg Fin.val (v.injective (Fin.ext w))
    simp only at q
    omega

theorem embed (H : SimpleGraph (Fin 70)) (u : Fin 3 ↪ Fin 5) (v : Fin 3 ↪ Fin 65)
    (h : ∀ i j, H.Adj (L (u i)) (R (v j))) : (flock 1 G).IsContained H := by
  refine ⟨⟨⟨send u v,?_⟩,send_inj u v⟩⟩
  intro a b e
  have d : ¬ (a.2.val < 3 ↔ b.2.val < 3) := by
    rcases ((fromRel_adj _ _ _).mp e).2 with t | t
    · exact t.2
    · exact fun p => t.2 p.symm
  unfold send
  split <;> split
  · omega
  · apply h
  · apply Adj.symm; apply h
  · omega

theorem host : forces F G := by
  classical
  intro H _
  let f (j : Fin 65) (i : Fin 5) := decide (H.Adj (L i) (R j))
  obtain ⟨a,v,hv⟩ := triple f (by simp)
  obtain ⟨b,u,hu⟩ := triple a (by simp)
  have e (i j) : decide (H.Adj (L (u i)) (R (v j))) = b :=
    (congrFun (hv j) (u i)).trans (hu i)
  cases b
  · right
    apply embed _ u v
    intro i j
    rw [sdiff_adj]
    refine ⟨?_,of_decide_eq_false (e i j)⟩
    change ¬ ((u i).val < 5 ↔ (v j).val + 5 < 5)
    omega
  · exact Or.inl (embed _ u v fun i j => of_decide_eq_true (e i j))
end Burr
