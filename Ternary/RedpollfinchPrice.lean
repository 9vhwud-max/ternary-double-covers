import Ternary.RedpollfinchNarrow

/-! Two linked restrictions along a width-seventeen axis. -/
namespace Ternary.Redpollfinch
open Lower Chart
set_option maxHeartbeats 5590000
set_option maxRecDepth 5596

open Meadowlark Copperbird
open Joint hiding row
variable {d : Nat} {A L : List (Box d)} {B : List (Box (d+1))}
open Xenicus
open Sapayoa
open Brushtail

theorem narrow_price {L : List (Box 3)} (h : StarLit L) {i : Fin 3} (w : width L i=17) :
    2*(sum3 (fun v => C (restrictList L i v) 2))≤12+C L 0+2*Xi L i := by
  have p (v) := cheap (letters h i v)
  have d := Wren.empty_faces L i
  rw [width_sum,sum3] at w
  rw [sum3] at d ⊢
  have x := p 0
  have y := p 1
  have z := p 2
  by_cases a : (restrictList L i 0).length=5
  · rw [ite_eq_left a] at x; omega
  by_cases b : (restrictList L i 1).length=5
  · rw [ite_eq_left b] at y; omega
  have u := two (letters h i 0)
  have v := two (letters h i 1)
  have t := two (letters h i 2)
  rw [ite_eq_left (show (restrictList L i 2).length=5 from by omega)] at z
  omega

theorem thin_pair {L : List (Box 3)} (h : StarLit L) (m : L.length=11)
    {i : Fin 3} (w : width L i=17) :
    4*C L 3≤2+3*C L 0+2*C L 1 ∧ C L 3+2*Xi L i≤C L 1+1 := by
  have u := narrow_price h w
  have a := width_three L i
  have b : sum3 (fun v => C (restrictList L i v) 2)+through L i 2=C L 2+2*C L 3 := by
    rw [← show through L i 3=C L 3 from through_full L i]
    exact across L i 2
  have c := count_three L
  obtain ⟨v,t⟩ := thin h w
  have r := (two_fixed (letters h i v) t).1
  have p : C (restrictList L i v) 1+Xi L i≤C L 1+through L i 2 :=
    single_cap L i v 1
  omega

end Ternary.Redpollfinch
