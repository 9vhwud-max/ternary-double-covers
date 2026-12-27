import Ternary.KeaLine

/-! A varying column forces all the other columns of a triple to be constant. -/
namespace Ternary.Kea
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


variable {a b c : Box (d+1)}

theorem equal_sides (p : Equation a b c i) (z : axis b i=axis c i) :
    axis a i=axis c i := by
  obtain ⟨x,e,_⟩ := Goldcrest.meet_self (shrink a i)
  apply force_side (Goldcrest.hit01 (shrink b i) x) (Goldcrest.hit01 (shrink c i) x)
  intro v
  simpa only [z,e,Nat.mul_one] using p x v

theorem no_missing (p : Equation a b c i) (z : axis a i≠axis b i)
    {x : Point d} (u : hit (shrink a i) x=1) (v : hit (shrink b i) x=0) : False := by
  have e : axis a i=axis c i := by
    apply force_side (Or.inl rfl : (0:Nat)=0 ∨ 0=1) (Goldcrest.hit01 (shrink c i) x)
    intro w
    simpa only [u,v,Nat.mul_one,Nat.mul_zero,Nat.add_zero] using p x w
  exact z (e.trans (equal_sides (swap_left p) e).symm)

theorem equal_off (p : Equation a b c i) (z : axis a i≠axis b i) :
    shrink a i=shrink b i := by
  apply box_ext
  intro x
  rcases Goldcrest.hit01 (shrink a i) x with r|r <;>
    rcases Goldcrest.hit01 (shrink b i) x with s|s
  · exact r.trans s.symm
  · exact (no_missing (swap_left p) z.symm s r).elim
  · exact (no_missing p z r s).elim
  exact r.trans s.symm

theorem fixed_off (p : Equation a b c i) (z : axis a i≠axis b i)
    {y : Fin (d+1)} (e : y≠i) :
    axis a y=axis b y ∧ axis a y=axis c y := by
  have ne : axis a i≠axis c i := fun g => z (g.trans (equal_sides (swap_left p) g).symm)
  obtain ⟨x,rfl⟩ := old_onto i y e
  rw [←old_box,←old_box,←old_box,←equal_off p z,←equal_off (swap_right p) ne]
  exact ⟨rfl,rfl⟩

end Ternary.Kea
