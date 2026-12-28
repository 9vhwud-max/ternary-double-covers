import Ternary.ShoebillLow

/-! An exact formula for the private price after an arbitrary run of stars. -/
namespace Ternary.Shoebill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}
open Bowerbird
variable {α : Type} {S : List α} {f : α → Signal d} {g : α → Signal (d+1)}

variable {k : Nat} {C : List (Box (d+k))}

theorem front_bound (p : Panel C) :
    front d k (variesAt C)≤front d k (wide C) :=
  front_order (fun i => (bounds p i).1)

theorem head_pair (p : Panel L) (t : Twice L) (q : DoubleSide L) :
    save (firstBit (Row L))=variesAt L 0 := by
  rw [←star_pair q,star_fee p t,oneStar,pin,ite_eq_left (show PairsAt L 0 from q),
    Nat.zero_mul,Nat.zero_add]

/-- The multi-star value needs only three integers, not the entire cut tree. -/
theorem star_table (p : Panel C) (t : Twice C) :
    save (rest d k (bit C))=
      deal (fee C) (front d k (wide C)) (front d k (variesAt C)) := by
  induction k with
  | zero =>
    change save (bit C)=fee C
    have := exact_save p t
    unfold fee;omega
  | succ k ih =>
    have z : Panel (Row C) := panel_sub p (fun _ m => m)
    rw [rest,front,front]
    change save (rest d k (cut (bit C) none))=deal (fee C)
      (wide C 0+front d k (fun i => wide C i.succ)) (variesAt C 0+front d k (fun i => variesAt C i.succ))
    simp only [←tail_wide,←tail_moves]
    by_cases q : DoubleSide C
    · have w : wide C 0=1 := by rw [wide,pin,ite_eq_left (show PairsAt C 0 from q)]
      rw [star_pair q,low_rest z,w,deal_pair _ _ (front_bound z),head_pair p t q]
    obtain ⟨w,f,v,g⟩ := narrow p q
    have y := project_twice t v
    rw [singleton_row g] at y
    have e : fee (Row C)=fee C := by simp [fee,Greylag.live,Row]
    rw [star_single g,singleton_row g,ih z y,w,f,Nat.zero_add,Nat.zero_add,e]

end Ternary.Shoebill
