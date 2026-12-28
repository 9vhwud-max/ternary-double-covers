import Ternary.RavenInterpolate

/-! Convert the interpolation to the physical incidence volume. -/
namespace Ternary.Raven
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

def volume (A : List (Box d)) := total A (vol (Fruitcrow.fullStar d))

theorem full_volume (a : Box d) :
    vol (Fruitcrow.fullStar d) a=2^pairs a := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change overlap none a.1*vol (Fruitcrow.fullStar d) a.2=_
    have y : ∀ i, overlap none (.one i)=1 := by decide
    have z : ∀ i, overlap none (.omitOne i)=2 := by decide
    rw [ih,pairs]
    cases a.1 <;> simp [y,z,Nat.pow_succ,Nat.mul_comm]

theorem rank_equal (p : Panel A) (m : a∈A) (n : b∈A) :
    pairs a=pairs b := by
  rw [←sumI_pairs,←sumI_pairs]
  apply congrArg sumI
  funext i
  have t := Waxwing.aligned p m n i
  cases v : axis a i <;> cases w : axis b i <;>
    simp [zed,isPair,v,w] at t ⊢

theorem panel_volume (p : Panel A) (m : a∈A) :
    volume A=2^pairs a*A.length := by
  unfold volume;rw [←total_const]
  apply congrArg List.sum;apply List.map_congr_left
  intro b n;rw [full_volume,rank_equal p n m]

theorem priced (p : Panel A) (t : Twice A) :
    34*arcs A≤3*volume A+12*(A.length-Greylag.live A) := by
  cases A with
  | nil =>
    rw [short_zero (by simp : ([] : List (Box d)).length<6)]
    exact Nat.zero_le _
  | cons a A =>
    rw [panel_volume p List.mem_cons_self,show Greylag.live (a::A)=1 by simp [Greylag.live]]
    exact individual p t

end Ternary.Raven
