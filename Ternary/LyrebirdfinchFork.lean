import Ternary.LyrebirdfinchCap

/-! A letter with no points forces three actual parallel lines. -/
namespace Ternary.Lyrebirdfinch
open Lower Chart
set_option maxHeartbeats 5610000
set_option maxRecDepth 5616

open Meadowlark Copperbird
open Joint hiding row
variable {d : Nat} {A L : List (Box d)} {B : List (Box (d+1))}
open Xenicus
open Sapayoa
open Brushtail
open Redpollfinch
open Buntingbird

theorem fork_sum (L : List (Box 3)) {i j k : Fin 3} (ij : i≠j) (ik : i≠k)
    (jk : j≠k) (v : Fin 3) :
    Y L i j v+Y L i k v=Xi (restrictList L i v) 0+Xi (restrictList L i v) 1 := by
  have p := sumY L i v
  rw [triple _ ij ik jk,←sum_Xi] at p
  have e : Y L i i v=0 := by simp [Y,total_const]
  change Y L i i v+Y L i j v+Y L i k v=
    Xi (restrictList L i v) 0+(Xi (restrictList L i v) 1+0) at p
  omega

theorem fork {L : List (Box 3)} (h : StarLit L) {i j k : Fin 3}
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (v : Fin 3)
    (z : C (restrictList L i v) 0=0) :
    3≤Y L i j v ∨ 3≤Y L i k v := by
  obtain ⟨q,f,_⟩ := urgent (letters h i v) z
  obtain ⟨u,g⟩ := two_cut L i j ij v
  obtain ⟨w,r⟩ := two_cut L i k ik v
  have e := fork_sum L ij ik jk v
  have s : ∀ q : Fin 2, q=0 ∨ q=1 := by decide
  rcases s q with a|a <;> rcases s u with b|b <;> rcases s w with c|c <;>
    rw [a] at f <;> rw [b] at g <;> rw [c] at r <;> omega

end Ternary.Lyrebirdfinch
