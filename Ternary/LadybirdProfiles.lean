import Ternary.LadybirdTwelve

/-! Induction in steps of twelve. -/
namespace Ternary.Ladybird
open Cycle Lift
set_option maxHeartbeats 6700000
set_option maxRecDepth 6706

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad Cloudwing Blossomwing Dodo
open Stonebird Goldwing

theorem step {d : Nat} (g : 6≤d) (u : Quad d) : Quad (d+12) := by
  obtain ⟨p,q,r,s⟩ := u
  have m : a (d+12) = a d + 4 := by unfold a; omega
  have n : b (d+12) = b d + 4 := by unfold b a; omega
  have l : c (d+12) = c d + 4 := by unfold c b a; omega
  have t : h (d+12) = h d + 6 := by unfold h; omega
  have v : j (d+12) = j d + 6 := by unfold j h; omega
  have w : e (d+12) = e d + 2 := by unfold e h a; omega
  have z : f (d+12) = f d + 2 := by unfold f j h a; omega
  unfold Quad
  rw [m,n,l,t,v,w,z]
  exact ⟨even_step p,even_step q,split_step r,split_step s⟩

theorem profiles (d : Nat) (g : 6≤d) : Quad d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases u : d<18
    · exact first_twelve ⟨d,u⟩ g
    have z := step (d:=d-12) (by omega) (ih (d-12) (by omega) (by omega))
    rw [show d-12+12=d by omega] at z
    exact z

end Ternary.Ladybird
