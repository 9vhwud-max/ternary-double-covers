import Ternary.BowerbirdPacked

/-! Define single-star prices directly on the original sides. -/
namespace Ternary.Bowerbird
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

/-- Coordinate data in the original table. -/
def Changes (C : List (Box d)) (i : Fin d) :=
  ∃ b∈C, ∃ c∈C, axis b i≠axis c i
def PairsAt (C : List (Box d)) (i : Fin d) := ∀ b∈C, zed (axis b i)=0

noncomputable def variesAt (C : List (Box d)) (i : Fin d) : Nat :=
  if Changes C i then 1 else 0
noncomputable def pin (C : List (Box d)) (i : Fin d) : Nat :=
  if PairsAt C i then 0 else 1
noncomputable def oneStar (C : List (Box d)) (i : Fin d) : Nat :=
  pin C i * fee C + variesAt C i

noncomputable def sidePrice (V : List (List (Box d))) (i : Fin d) :=
  total V (fun C => oneStar C i)

theorem pin_value (p : Panel A) (m : a∈A) (i : Fin d) :
    pin A i=zed (axis a i) := by
  rcases p i with q|⟨v,q⟩
  · rw [pin,ite_eq_left (show PairsAt A i from q),q a m]
  have y : ¬PairsAt A i := by
    intro t;have := t a m;rw [q a m] at this;contradiction
  rw [pin,ite_eq_right y,q a m];rfl

theorem single_fixed {v} (k : Single L v) : ¬Changes L 0 := by
  rintro ⟨b,m,c,n,g⟩
  exact g ((k b m).trans (k c n).symm)

theorem pair_bill (p : Panel L) (t : Twice L) (q : DoubleSide L) :
    save (cut (bit L) none)=oneStar L 0 := by
  rw [oneStar,pin,ite_eq_left (show PairsAt L 0 from q),Nat.zero_mul,Nat.zero_add,variesAt]
  by_cases m : Changes L 0
  · rw [ite_eq_left m];exact earn p t q m
  rw [ite_eq_right m]
  have e := equal_star p t q
  have y := fixed_le (L:=L) m
  omega

end Ternary.Bowerbird
