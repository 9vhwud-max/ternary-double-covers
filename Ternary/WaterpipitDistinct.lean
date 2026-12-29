import Ternary.WaterpipitTwins

/-! All ordinary occurrences in a reduced mixed cover are distinct. -/
namespace Ternary.Waterpipit
open Lower Chart
set_option maxHeartbeats 4620000
set_option maxRecDepth 4626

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
open Pochard
open Redshank
open Heronbill
variable {M : List (Box d)}
open Quailthrush
open Ploverling
variable {C N : List (Box d)}
open Coucal
open Barnowl
open Whitecap
open Longclaw
open Weaverbird
theorem far_in_part (h : DawnMix.Mixed L M) (z : Reduced L M)
    (s : Ploverling.Split L A C) (u : A.Perm (b::c::B)) (e : key b=key c) :
    2≤depth b c :=
  far h z (s.perm.trans (u.append_right C)) e

theorem no_copy (h : DawnMix.Mixed L M) (z : Reduced L M)
    (t : L.Perm (b::c::B)) : b≠c := by
  rintro rfl
  have := far h z t rfl
  rw [Whipbird.loop_depth] at this
  contradiction

theorem no_repetitions (h : DawnMix.Mixed L M) (z : Reduced L M) : L.Nodup := by
  have aux (A B : List (Box d)) (w : L.Perm (A++B)) : A.Nodup := by
    induction A generalizing B with
    | nil => exact List.nodup_nil
    | cons b A ih =>
      refine List.nodup_cons.mpr ⟨?_,?_⟩
      · intro u
        have g := (List.perm_cons_erase u).append_right B
        exact no_copy h z (w.trans (g.cons b)) rfl
      exact ih (b::B) (w.trans (List.perm_middle.symm))
  exact aux L [] (by simp)

end Ternary.Waterpipit
