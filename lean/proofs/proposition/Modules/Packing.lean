import Host
import Eleven

open SimpleGraph
namespace Burr

theorem noMono {n : ℕ} (j : Fin n ↪ Fin 11) (c : Bool) {H : SimpleGraph (Fin n)}
    (h : ∀ u v, H.Adj u v → colour (j u) (j v) = c)
    (p : (flock 1 G).IsContained H) : False := by
  obtain ⟨f⟩ := p
  apply impossible (fun i => j (f (0,left i))) (fun i => j (f (0,right i))) c
  · intro a b e
    have u : left a = left b := congrArg Prod.snd (f.injective (j.injective e))
    exact Fin.ext (congrArg (@Fin.val 6) u)
  · intro a b e
    have u : right a = right b := congrArg Prod.snd (f.injective (j.injective e))
    have v : a.val + 3 = b.val + 3 := congrArg Fin.val u
    exact Fin.ext (Nat.add_right_cancel v)
  · intro a b e
    exact (edge (0 : Fin 1) a b).ne (f.injective (j.injective e))
  · exact fun a b => h _ _ (f.toHom.map_rel (edge 0 a b))

theorem lower (n : ℕ) (hn : forces (⊤ : SimpleGraph (Fin n)) G) : 12 ≤ n := by
  by_contra! hn'
  let j : Fin n ↪ Fin 11 := ⟨fun i => ⟨i.val,by omega⟩, fun _ _ h => Fin.ext (congrArg (@Fin.val 11) h)⟩
  let H := SimpleGraph.fromRel (fun x y => colour (j x) (j y) = true)
  rcases hn H le_top with a | a
  · refine noMono j true ?_ a
    intro u v e
    rcases ((fromRel_adj _ _ _).mp e).2 with p | p
    · exact p
    · exact (symm _ _).trans p
  · refine noMono j false ?_ a
    intro u v e
    obtain ⟨ne,b⟩ := (sdiff_adj _ _ _ _).mp e
    cases q : colour (j u) (j v)
    · rfl
    · exact False.elim (b ((fromRel_adj _ _ _).mpr ⟨ne.ne,Or.inl q⟩))

noncomputable def ramsey := sInf {n : ℕ | forces (⊤ : SimpleGraph (Fin n)) G}

theorem twelve : 12 ≤ ramsey := by
  apply lower
  apply Nat.sInf_mem (s := {n : ℕ | forces (⊤ : SimpleGraph (Fin n)) G})
  refine ⟨70,?_⟩
  intro H _
  rcases host (H ⊓ F) inf_le_right with h | h
  · exact Or.inl (h.mono_right inf_le_left)
  · right
    apply h.mono_right
    intro x y e
    obtain ⟨a,b⟩ := (sdiff_adj _ _ _ _).mp e
    exact (sdiff_adj _ _ _ _).mpr ⟨(top_adj _ _).mpr a.ne,fun t => b ⟨t,a⟩⟩

theorem sparse (k : ℕ) (h : (flock k G).IsContained F) : k < 2 := by
  obtain ⟨f⟩ := h
  let x (p : Fin k × Fin 3) := (p.1,left p.2)
  let y (p : Fin k × Fin 3) := (p.1,right p.2)
  let z (p : Fin k × Fin 3) := if (f (x p)).val < 5 then x p else y p
  have hz (p) : (f (z p)).val < 5 := by
    have e : ¬ ((f (x p)).val < 5 ↔ (f (y p)).val < 5) :=
      f.toHom.map_rel (edge p.1 p.2 p.2)
    unfold z
    split <;> omega
  let q : Fin k × Fin 3 → Fin 5 := fun p => ⟨(f (z p)).val,hz p⟩
  have iq : Function.Injective q := by
    intro a b he
    have eq : z a = z b := f.injective (Fin.ext (congrArg (@Fin.val 5) he))
    have h₁ := congrArg Prod.fst eq
    have h₂ := congrArg (fun p : Fin k × Fin 6 => p.2.val) eq
    unfold z x y left right at h₁ h₂
    split_ifs at h₁ h₂ <;> simp only at h₁ h₂ <;> exact Prod.ext h₁ (Fin.ext (by omega))
  have t := Fintype.card_le_of_injective q iq
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at t
  omega

end Burr
