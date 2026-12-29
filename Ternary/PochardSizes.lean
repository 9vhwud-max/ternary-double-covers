import Ternary.MountainjayClass

/-! Count classes by occurrences without choosing representatives. -/
namespace Ternary.Pochard
open Lower Chart
set_option maxHeartbeats 4400000
set_option maxRecDepth 4406

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
open Velvetwing
open Mountainjay
noncomputable def size (L : List (Box d)) (b : Box d) :=
  total L (memberOf b)

noncomputable def cost (L : List (Box d)) (w : Nat → Nat) (b : Box d) :=
  if OpenClass L b then w (size L b) else 0

theorem eq_size (L : List (Box d)) (e : key b=key c) : size L b=size L c := by
  unfold size memberOf
  rw [e]

theorem flip (b c : Box d) : memberOf b c=memberOf c b := by
  unfold memberOf
  by_cases e : key b=key c
  · rw [ite_eq_left e,ite_eq_left e.symm]
  rw [ite_eq_right e,ite_eq_right (Ne.symm e)]

theorem switchSums (A B : List (Box d)) (f : Box d → Box d → Nat) :
    total A (fun b => total B (f b))=total B (fun c => total A (fun b => f b c)) := by
  induction A with
  | nil => simp [total_const]
  | cons a A ih => simp only [total_cons,total_plus,ih]

theorem distribute (L : List (Box d)) (w : Nat → Nat) (b c : Box d) :
    w (size L b)*(memberOf b c*runoff L c)=
      (w (size L c)*runoff L c)*memberOf c b := by
  by_cases e : key b=key c
  · rw [eq_size L e,flip b c]
    ac_rfl
  simp [memberOf,e,Ne.symm e]

end Ternary.Pochard
