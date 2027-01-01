import Ternary.SorrelScalarFourth

/-! A finite rational sum over positions. -/
namespace Ternary.SorrelSum
open Cycle Lift
set_option maxHeartbeats 13730000
set_option maxRecDepth 13736

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
def tot (L : List ι) (f : ι → Rat) : Rat := (L.map f).sum

theorem empty (f : ι → Rat) : tot [] f=0 := rfl

theorem cons (x : ι) (L : List ι) (f : ι → Rat) :
    tot (x::L) f=f x+tot L f := rfl

theorem same {L : List ι} {f g : ι → Rat}
    (h : ∀ x∈L, f x=g x) : tot L f=tot L g := by
  unfold tot
  rw [List.map_congr_left h]

theorem plus (L : List ι) (f g : ι → Rat) :
    tot L (fun x => f x+g x)=tot L f+tot L g := by
  induction L with
  | nil => simp only [empty,Rat.add_zero]
  | cons x L ih => rw [cons,cons,cons,ih]; grind

theorem minus (L : List ι) (f g : ι → Rat) :
    tot L (fun x => f x-g x)=tot L f-tot L g := by
  induction L with
  | nil => simp only [empty,Rat.sub_self]
  | cons x L ih => rw [cons,cons,cons,ih]; grind

theorem scale (L : List ι) (a : Rat) (f : ι → Rat) :
    tot L (fun x => a*f x)=a*tot L f := by
  induction L with
  | nil => simp only [empty,Rat.mul_zero]
  | cons x L ih => rw [cons,cons,ih,Rat.mul_add]

theorem right (L : List ι) (f : ι → Rat) (a : Rat) :
    tot L (fun x => f x*a)=tot L f*a := by
  induction L with
  | nil => simp only [empty,Rat.zero_mul]
  | cons x L ih => rw [cons,cons,ih,Rat.add_mul]

theorem constant (L : List ι) (r : Rat) :
    tot L (fun _ => r)=L.length*r := by
  induction L with
  | nil => simp [empty]
  | cons x L ih =>
    rw [cons,ih,List.length_cons,Rat.natCast_add]
    simp only [Rat.natCast_ofNat]
    grind

theorem zero (L : List ι) : tot L (fun _ => 0)=0 := by
  rw [constant,Rat.mul_zero]

end Ternary.SorrelSum
