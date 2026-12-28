import Mathlib

namespace Burr
def colour (i j : Fin 11) : Bool :=
  decide (4 ≤ (i-j).val ∧ (i-j).val ≤ 7)

theorem symm : ∀ i j, colour i j = colour j i := by decide +kernel

def common (a b : Fin 11) (c : Bool) :=
  Finset.univ.filter fun z : Fin 11 => z ≠ 0 ∧ z ≠ a ∧ z ≠ b ∧
    colour 0 z = c ∧ colour a z = c ∧ colour b z = c

theorem small : ∀ (a b : Fin 11) (c : Bool), a ≠ 0 → b ≠ 0 → a ≠ b →
    (common a b c).card ≤ 2 := by decide +kernel

theorem impossible (x y : Fin 3 → Fin 11) (c : Bool)
    (ix : Function.Injective x) (iy : Function.Injective y)
    (ne : ∀ i j, x i ≠ y j) (e : ∀ i j, colour (x i) (y j) = c) : False := by
  let X := fun i => x i - x 0
  let Y := fun i => y i - x 0
  have X0 : X 0 = 0 := sub_self _
  have iX : Function.Injective X := fun i j h => ix (sub_left_inj.mp h)
  have iY : Function.Injective Y := fun i j h => iy (sub_left_inj.mp h)
  have d (i j) : Y j ≠ X i := fun h => ne i j (sub_left_inj.mp h.symm)
  have t (i j) : colour (X i) (Y j) = c := by
    simpa only [X,Y,colour,sub_sub_sub_cancel_right] using e i j
  have bound := small (X 1) (X 2) c
    (X0 ▸ iX.ne (by decide : (1:Fin 3) ≠ 0))
    (X0 ▸ iX.ne (by decide : (2:Fin 3) ≠ 0))
    (iX.ne (by decide))
  let f : Fin 3 → ↥(common (X 1) (X 2) c) := fun j =>
    ⟨Y j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [← X0]; exact d 0 j,
      d 1 j,d 2 j,by rw [← X0]; exact t 0 j,t 1 j,t 2 j⟩⟩
  have card := Fintype.card_le_of_injective f (fun i j h => iY (congrArg Subtype.val h))
  rw [Fintype.card_fin,Fintype.card_coe] at card
  omega
end Burr
