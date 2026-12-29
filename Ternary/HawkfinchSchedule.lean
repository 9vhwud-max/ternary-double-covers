import Ternary.AntpittaCount

/-! Adaptive orders for actual cuts of an arbitrary list of boxes. -/
namespace Ternary.Hawkfinch
open Lower Chart
set_option maxHeartbeats 3460000
set_option maxRecDepth 4096

open Greylag Cisticola
variable {a d : Nat} {A : List (Box d)} {L : List (Box (d+1))}
variable {i : Fin (d+1)}
/-- An order can branch on the symbol just seen. Indices at a node are
the remaining indices, in their original relative order. -/
inductive Schedule : Nat → Type where
  | done : Schedule 0
  | step {r : Nat} (i : Fin (r+1)) (next : Cut → Schedule r) : Schedule (r+1)

/-- Always query the first remaining coordinate. -/
def forward : (r : Nat) → Schedule r
  | 0 => .done
  | r+1 => .step 0 (fun _ => forward r)

def gap (A : List (Box d)) := 2^d-A.length

theorem balance (L : List (Box (d+1))) (i : Fin (d+1)) :
    Greylag.four (fun u => (takeCut L i u).length)=2*L.length := by
  have h (u : Cut) : (takeCut L i u).length=mass id L [(i,u)] := by
    rw [←mass_empty,←mass_cut]
    rfl
  simp only [h]
  rw [Cisticola.mass_sum,mass_empty]

theorem growth (L : List (Box (d+1))) (i : Fin (d+1)) :
    2*gap L≤Greylag.four (fun u => gap (takeCut L i u)) := by
  have y := balance L i
  simp only [Greylag.four,gap,Nat.pow_succ] at *
  omega

end Ternary.Hawkfinch
