import Ternary.LyrebirdfinchFork

/-! The residual charge on the only surviving direction. -/
namespace Ternary.Blacktop
open Lower Chart
set_option maxHeartbeats 5620000
set_option maxRecDepth 5626

open Meadowlark Copperbird
open Joint hiding row
variable {d : Nat} {A L : List (Box d)} {B : List (Box (d+1))}
open Xenicus
open Sapayoa
open Brushtail
open Redpollfinch
open Buntingbird
open Lyrebirdfinch

theorem unpaid {L : List (Box 3)} (h : StarLit L) {i j k : Fin 3}
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (p : Xi L j+Xij L i j≤2) :
    6≤C L 0+2*Xi L i ∨
      (3≤Xi L k+Xij L i k ∧
        18≤3*(C L 0+2*Xi L i)+2*(Xi L k+2*Xij L i k)) := by
  have l (v : Fin 3) : 2≤C (restrictList L i v) 0 ∨ 3≤Y L i k v := by
    have a := point_even (letters h i v)
    have b := Y_cap L i j ij v
    by_cases z : C (restrictList L i v) 0=0
    · have := fork h ij ik jk v z; omega
    omega
  have a := Wren.empty_faces L i
  have b := Y_sum L i k ik
  rw [sum3] at a b
  have r := l 0
  have s := l 1
  have t := l 2
  by_cases e : 3≤Xi L k+Xij L i k
  · exact Or.inr ⟨e,by omega⟩
  have u := Y_cap L i k ik 0
  have v := Y_cap L i k ik 1
  have w := Y_cap L i k ik 2
  exact Or.inl (by omega)

end Ternary.Blacktop
