import Ternary.GreenletRebate

/-! Relabelling and pointwise comparison of sums over occurrence pairs. -/
namespace Ternary.Sittella
open Lower Chart
set_option maxHeartbeats 4040000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
theorem pairs_perm {D : List (Box d)} (v : L.Perm D) (f : Box d → Box d → Nat)
    (s : ∀ a b, f a b=f b a) : duos L f=duos D f := by
  induction v with
  | nil => rfl
  | cons a r ih => rw [duos,duos,total_perm r,ih]
  | swap a b V => simp only [duos,total_cons,s a b];omega
  | trans _ _ ih ij => exact ih.trans ij

theorem pairs_eq {f g : Box d → Box d → Nat}
    (h : ∀ a∈L, ∀ b∈L, f a b=g a b) : duos L f=duos L g :=
  Nat.le_antisymm (duo_le fun a i b j => Nat.le_of_eq (h a i b j))
    (duo_le fun a i b j => Nat.le_of_eq (h a i b j).symm)

theorem sum_eq {f g : Box d → Nat} (h : ∀ a∈L, f a=g a) : total L f=total L g :=
  Nat.le_antisymm (total_le L f g fun a i => Nat.le_of_eq (h a i))
    (total_le L g f fun a i => Nat.le_of_eq (h a i).symm)

end Ternary.Sittella
