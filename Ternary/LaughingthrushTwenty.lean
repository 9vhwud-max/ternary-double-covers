import Ternary.LaughingthrushVanish

/-! Twenty ordinary boxes suffice as an upper bound at cost 34. -/
namespace Ternary.Laughingthrush
open Lower Chart
set_option maxHeartbeats 2570000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 5)}

theorem arithmetic (t g v w x y : Nat)
    (s : 21≤t+g) (n : t+g+v+w+x+y=32)
    (m : 4*t+8*g+2*v+4*w+8*x+16*y=210)
    (l : 80≤3*t+8*v+4*w) (k : g+9*y≤45) : False := by
  have p : 2*t+3*v+2*w=23+4*y := by omega
  have q : 34+t≤2*v+8*y := by omega
  have r : 14≤v+2*y := by omega
  have a : 3≤y := by omega
  have b : 14*y+3*v≤71 := by omega
  have z : y≤3 := by omega
  have d : v=8 := by omega
  omega

theorem full (h : Mixed A U) (n : A.length+U.length=34) (z : C U 5≠0) :
    A.length≤20 := by
  apply Nat.le_of_not_gt
  intro s
  obtain ⟨j,a,k⟩ := vanish h n s z
  have b := Kokako.size5 A
  have c := Kokako.size5 U
  apply arithmetic (C A 3) (C A 4) (C U 1) (C U 2) (C U 3) (C U 4)
  · omega
  · omega
  · have := Kokako.mass5 h
    omega
  · have := Brambling.short5 h
    omega
  · have := Aracari.cap5 h
    omega

theorem twenty (h : Mixed A U) (n : A.length+U.length=34) :
    A.length≤20 := by
  by_cases z : C U 5=0
  · exact Frigatebird.no_full h n z
  · exact full h n z

end Ternary.Laughingthrush
