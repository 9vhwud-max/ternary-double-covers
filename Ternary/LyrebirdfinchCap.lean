import Ternary.BuntingbirdOrientation

/-! A parent identity linking a two-axis cap to the complementary width. -/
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

theorem complement (L : List (Box 3)) {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    Xij L i j+through L k 2=C L 2 := by
  simp only [Xij,ij,ite_false,through,C,←total_plus]
  apply congrArg (total L)
  funext x
  have h := sumI_pairs x
  rw [triple _ ij ik jk] at h
  by_cases e : pairs x=2
  · simp only [e,ite_true] at h ⊢
    have u : ∀ l, isPair (axis x l)≤1 := by
      intro l
      cases axis x l <;> simp [isPair]
    have a := u i
    have b := u j
    have c := u k
    by_cases q : isPair (axis x i)=0
    · rw [q,Nat.zero_mul]; omega
    rw [show isPair (axis x i)=1 from by omega,Nat.one_mul]
    omega
  simp [e]

theorem cap_identity {L : List (Box 3)} (m : L.length=11) (a : C L 0=2)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    Xi L j+Xij L i j+Xi L i+width L k=20 := by
  have e := complement L ij ik jk
  have y := sum_Xi L
  rw [triple _ ij ik jk] at y
  have := count_three L
  have := width_three L k
  omega

end Ternary.Lyrebirdfinch
