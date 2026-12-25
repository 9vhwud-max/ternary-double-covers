import Ternary.DunlinRate

/-! Reading off the first seven ranks of a transported price. -/
namespace Ternary.Dunlin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Larch
open Wigeon

open Falcon

def wide (a b c t e u v k : Nat) :=
  tariff a b c t e k+u*(if k=5 then 1 else 0)+v*(if k=6 then 1 else 0)

theorem wide_quote {d : Nat} {L : List (Box d)} (h : Double L) (q : Quote d)
    {a b c t e u v m : Nat} (lo : m=q.rhs)
    (w : ∀ i : Fin (d+1), q.fee i.val=wide a b c t e u v i.val) :
    m≤a*C L 0+b*C L 1+c*C L 2+t*C L 3+e*C L 4+u*C L 5+v*C L 6 := by
  have g : (fun b' : Box d => q.fee (pairs b')) =
      fun b' => wide a b c t e u v (pairs b') := by
    funext b'; exact w ⟨pairs b',Nat.lt_succ_of_le (pairs_le b')⟩
  have z := q.valid L h
  rw [g,←lo] at z
  simp only [wide,tariff,total_plus,total_scale] at z
  exact z

def ex7 : Quote 7 := short 231 174 92 24 0 2394 (fun _ h => by have := extra7 h; omega)

end Ternary.Dunlin
