import Ternary.EremomelaBand

/-! Count a column of the directed distance sum by its three physical sections. -/
namespace Ternary.Redwing
open Lower Chart
set_option maxHeartbeats 4960000
set_option maxRecDepth 4966

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch
open Jackalhawk
open Crestedhawk
open Yellowcrown
variable {i : Fin (d+1)} {l m n r : Box (d+1)}

open Tuftbill
variable {w : Side} {f : Box d}
open Leaflove
open Halfcollar
open Rivertern
open Blackbun
open Yellowfront
open Oriolefinch
open Woodshrike
variable {j o : Fin 3} {N : List (Box d)}
open Malimbe
variable {D : Nat} {F : Box d → Box D}
open Brushfinch
open Helmetshrike Saltator Redhead Turnstone Weka
open Cisticola Forktail Stoneturner Frogmouth
open Active.Refine SupportCode Beacon Scaup
open Active.Refine.Foot.Offset.Carrier
open Mangotree Coppersmith Crestedlark
open Bronzemannikin
open Eremomela

def seen (v : Fin 3) (b : Box (d+1)) := val b.1 (some v)
def missed (v : Fin 3) (b : Box (d+1)) := 1-seen v b

theorem one_side (s t : Side) (p : port s none=false) (q : port t none=false) :
    Stoneturner.drop s t=
      val t (some 0)*(1-val s (some 0))+
      val t (some 1)*(1-val s (some 1))+
      val t (some 2)*(1-val s (some 2)) := by
  cases s <;> cases t <;> rename_i a b <;> revert a b <;> decide +kernel

theorem seen_sum (G : List (Box (d+1))) (v : Fin 3) :
    total G (seen v)=orders G (some v) := by
  induction G with
  | nil => rfl
  | cons b G ih => rw [next_order,total_cons,ih];rfl

theorem missed_sum (G : List (Box (d+1))) (v : Fin 3) :
    total G (missed v)=G.length-orders G (some v) := by
  have t (b : Box (d+1)) (_ : b∈G) : missed v b+seen v b=1 := by
    unfold missed seen val
    split <;> rfl
  have k := Sittella.sum_eq t
  rw [total_plus,total_const,seen_sum] at k
  omega

def give (m n : Nat) := n*(m-n)

theorem column_count (e : orders G none=0) :
    columnSum G 0=give G.length (orders G (some 0))+
      give G.length (orders G (some 1))+give G.length (orders G (some 2)) := by
  have r (b : Box (d+1)) (u : b∈G) :
      total G (fun c => Stoneturner.drop (axis b 0) (axis c 0))=
        orders G (some 0)*missed 0 b+orders G (some 1)*missed 1 b+
        orders G (some 2)*missed 2 b := by
    have k (c : Box (d+1)) (v : c∈G) :
        Stoneturner.drop (axis b 0) (axis c 0)=
          missed 0 b*seen 0 c+missed 1 b*seen 1 c+missed 2 b*seen 2 c := by
      rw [Nat.mul_comm (missed 0 b),Nat.mul_comm (missed 1 b),Nat.mul_comm (missed 2 b)]
      exact one_side _ _ (void_at e u) (void_at e v)
    rw [Sittella.sum_eq k,total_plus,total_plus,total_scale,total_scale,total_scale,
      seen_sum,seen_sum,seen_sum,Nat.mul_comm (missed 0 b),Nat.mul_comm (missed 1 b),
      Nat.mul_comm (missed 2 b)]
  unfold columnSum give
  rw [Sittella.sum_eq r,total_plus,total_plus,total_scale,total_scale,total_scale,
    missed_sum,missed_sum,missed_sum]

end Ternary.Redwing
