import Ternary.LeafjayTransport

/-! A nonrecursive certificate and an explicit obstruction on one pair. -/
namespace Ternary.Leafjay
open Cycle Lift
set_option maxHeartbeats 7000000
set_option maxRecDepth 7006

open Rustywing (Hue)
open Amberwing Dawnfinch Emberjay
variable {d k : Nat}
open Treejay
open Nightsun
open Firelark
open Nightjay
open Thistlejay
open Archwing
open Waterjay

theorem admissible {A : Chart d} {P : Family d} (f : Fits A P) (h : Local P) :
    Admissible A P := by
  induction d with
  | zero => trivial
  | succ d ih =>
    refine ⟨?_,first_links f h,ih (fits_tail f) (local_tail h)⟩
    intro s b u
    have k := (f 0).1 (s,b) u
    exact k

theorem bound (P : Family d) (h : Local P) {L : List (Box d)}
    (u : ∀ b∈L, P b) (hk : 1≤k) (c : ∀ x, tally L x=k) :
    2^d+(k-1) ≤ L.length := by
  obtain ⟨A,f⟩ := choose_chart P
  have s := lower A P (admissible f h) u hk c
  have t : 1 ≤ 2^(missing A) := Nat.pow_pos (by decide)
  have p := Nat.mul_le_mul_left (k-1) t
  omega

theorem double {L : List (Box d)} (h : Local (d:=d) (fun b => b∈L)) (c : Double L) :
    2^d < L.length := by
  obtain ⟨A,f⟩ := choose_chart (d:=d) (fun b => b∈L)
  exact exact_list c ⟨A,admissible f h⟩

theorem failure {L : List (Box d)} (c : Double L) (s : L.length≤2^d) :
    ∃ i j : Fin d, i<j ∧ Full (fun b => b∈L) i ∧ Full (fun b => b∈L) j ∧
      ¬MatrixAt (fun b => b∈L) i j := by
  have f : ¬Local (d:=d) (fun b => b∈L) := fun h => (Nat.not_lt_of_ge s) (double h c)
  obtain ⟨i,p⟩ := Classical.not_forall.mp f
  obtain ⟨j,q⟩ := Classical.not_forall.mp p
  exact ⟨i,j,by grind⟩

end Ternary.Leafjay
