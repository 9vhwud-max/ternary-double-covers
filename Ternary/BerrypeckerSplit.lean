import Ternary.GyrfalconTransfer

/-! Split all marked edges into paid and spared incidences. -/
namespace Ternary.Berrypecker
open Lower Chart
set_option maxHeartbeats 3950000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}
noncomputable def paid (L : List (Box d)) (x : Window d) (a b : Box d) :=
  ind (Charge L a b) x

noncomputable def spared (L : List (Box d)) (x : Window d) (a b : Box d) :=
  lit x a b-paid L x a b

theorem symmetry (L : List (Box d)) (x : Window d) (a b : Box d) :
    paid L x a b=paid L x b a := by
  have n : Charge L a b x ↔ Charge L b a x :=
    ⟨fun ⟨i,j,k⟩ => ⟨mark_rev i,j,fun v => (k v).rev⟩,
      fun ⟨i,j,k⟩ => ⟨mark_rev i,j,fun v => (k v).rev⟩⟩
  simp [paid,ind,n]

theorem bound_entry (L : List (Box d)) (x : Window d) (a b : Box d) :
    paid L x a b≤lit x a b := by
  unfold paid ind
  split
  next h => exact Nat.le_of_eq h.1.symm
  exact Nat.zero_le _

theorem split_bill (L A : List (Box d)) (x : Window d) :
    duos A (lit x)=duos A (paid L x)+duos A (spared L x) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have e (b) : lit x a b=paid L x a b+spared L x a b :=
      (Nat.add_sub_of_le (bound_entry L x a b)).symm
    have q := congrArg (total A) (funext e)
    rw [total_plus] at q
    rw [duos,duos,duos]
    omega

theorem any (L : List (Box d)) (x : Window d) :
    Gyrfalcon.cost L x≤duos L (lit x) :=
  duo_le (fun a _ b _ => bound_entry L x a b)

end Ternary.Berrypecker
