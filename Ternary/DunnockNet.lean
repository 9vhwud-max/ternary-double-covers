import Ternary.DunnockVacancy

/-! Remove every vacancy and retain the resulting two squares. -/
namespace Ternary.Dunnock
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary Skua Hoatzin

variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}
/-- The error subtracted at a vacancy; no choice of a fork witness is required. -/
def defect (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  3750*stripes L J v*separation (7*stripes L J v) (2*J.length)+
    7350*total J (tallySquare L J v)

theorem vacancy_sum (L : List (Box d)) (J : List (Fin d)) (v : Window d) :
    tripleTotal J (emptyBid L v)+defect L J v=J.length^3*base := by
  have h := congrArg (total J) (funext (tally_balance L J v))
  simp only [total_plus,total_const,total_scale,scale_back] at h
  have b := congrArg (fun x => 3750*stripes L J v*x)
    (square (7*stripes L J v) (2*J.length))
  rw [rotate_total]
  change total J (vacancy L J v)+_ = _
  change total J (vacancy L J v)+7350*total J (tallySquare L J v)+
      183750*stripes L J v*stripes L J v^2+_=_ at h
  unfold defect
  grind

theorem empty_parity (h : Cell L J v) (hp : halfAt L v=0) (hk : k∈J) :
    live L v k=0 := by
  have hm := h.parity hk
  apply Classical.byContradiction; intro ne
  have he := endpoint_nonzero h.exactCover (i:=k) (v:=v) (by omega)
  rw [twice h.exactCover] at he
  omega

theorem vacancy_exact (h : Cell L J v) (hp : halfAt L v=0) :
    prices L J v+defect L J v=J.length^3*base ∧ degreeAt L J v=0 := by
  constructor
  · rw [←vacancy_sum]
    apply congrArg (·+defect L J v)
    refine equal_on J fun i _ => equal_on J fun j _ => equal_on J fun k hk => ?_
    simp only [bid,Blackcap.fee,hp,←h.parity hk,empty_parity h hp hk,
      Nat.mul_zero,Nat.zero_add,Nat.sub_zero,ite_true]
  have t : degreeAt L J v=total J (fun _ => 0) :=
    equal_on J (fun _ hk => empty_parity h hp hk)
  rw [t,total_const]; simp

def unpaid (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  if halfAt L v=0 then defect L J v else 0

noncomputable def balanceSheet (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  if halfAt L v=0 then J.length^3*base else prices L J v

theorem marked (P : Field L J) :
    J.length^3*P.sum (asking L)+P.sum (unpaid L J)≤
      P.sum (balanceSheet L J)+1545378*J.length^2*P.sum (halfAt L) := by
  have h : P.sum (fun w => prices L J w+unpaid L J w)=P.sum (balanceSheet L J) := by
    apply P.eqSum
    intro w hw
    by_cases e : halfAt L w=0
    · simpa only [balanceSheet,unpaid,e,ite_true] using (vacancy_exact hw e).1
    simp [balanceSheet,unpaid,e]
  rw [P.add] at h
  have := aggregate P
  omega

end Ternary.Dunnock
