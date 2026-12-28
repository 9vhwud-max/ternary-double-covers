import Ternary.BramblingLock

/-! The cost-thirty-three rank vector with seventeen ordinary boxes. -/
namespace Ternary.Brambling
open Lower Chart
set_option maxHeartbeats 2520000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 5)}

theorem seventeen (h : Mixed A U) (n : A.length+U.length=33) (s : A.length=17) :
    C A 0=0 ∧ C A 1=0 ∧ C A 2=0 ∧ C A 3=0 ∧ C A 4=10 ∧ C A 5=7 ∧
    C U 0=1 ∧ C U 1=5 ∧ C U 2=10 ∧ C U 3=0 ∧ C U 4=0 ∧ C U 5=0 := by
  obtain ⟨a,b,c,t,y,z⟩ := (level33 h n).2 s
  have v := Kokako.mass5 h
  have u := Kokako.size5 A
  have m := Kokako.size5 U
  have p := price5 h
  have l := short5 h
  have q := tri5 h
  have k := triangle h
  omega

end Ternary.Brambling
