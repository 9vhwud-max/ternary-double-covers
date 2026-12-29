import Ternary.WhipbirdDual

/-! Uniform degree tests obtained by checking depths zero through seven. -/
namespace Ternary.Whipbird
open Lower Chart
set_option maxHeartbeats 4260000
set_option maxRecDepth 4266

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}
open Mangotree Turnstone Chart.Step
variable {r : Layout d}
open Crestedlark
variable {k : Nat}
variable {p q : Nat}
open Coppersmith
open Broadwing
open Striatedfinch Swamphen
variable {A B D : Nat}
theorem ticket_of_fin {n : Nat}
    (z : ∀ i : Fin (n+1), rateAt k p q i.val≤A+B*2^i.val) :
    Ticket n k p q A B := fun i m => z ⟨i,by omega⟩

theorem six (h : Double L) (a : MaxDegree L 6) (u : 88*CometInd.edges L≤225*L.length) :
    2^d≤L.length := by
  apply from_degree (D:=4) (k:=3) (p:=7) (q:=0) (A:=6) (B:=2) h (by decide) a
  · apply ticket_of_fin;decide +kernel
  unfold Low cap
  omega

theorem seven (h : Double L) (a : MaxDegree L 7) (u : 653*CometInd.edges L≤1664*L.length) :
    2^d≤L.length := by
  apply from_degree (D:=5) (k:=3) (p:=20) (q:=64) (A:=84) (B:=21) h (by decide) a
  · apply ticket_of_fin;decide +kernel
  unfold Low cap
  omega

theorem eight (h : Double L) (a : MaxDegree L 8) (u : 83*CometInd.edges L≤211*L.length) :
    2^d≤L.length := by
  apply from_degree (D:=6) (k:=4) (p:=19) (q:=9) (A:=28) (B:=7) h (by decide) a
  · apply ticket_of_fin;decide +kernel
  unfold Low cap
  omega

end Ternary.Whipbird
