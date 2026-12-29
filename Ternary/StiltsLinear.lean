import Ternary.StiltsHole

/-! Every homogeneous binary relation on pressure directions extends from the holes. -/
namespace Ternary.Stilts
open Lower Chart
set_option maxHeartbeats 3270000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
variable {i : Fin d} {N : List (Box d)} {Y : Path (Fin d)}
open Songlark Treepie
open Tinkerbird
open Trogon Elepaio
open Redstart
/-- All binary linear combinations, with repeated directions allowed. -/
def mix (A : List (Box d)) (J : List (Fin d)) := J.flatMap (shadow A)

noncomputable def hits (A : List (Box d)) (J : List (Fin d)) (w : Window d) :=
  total J fun i => unit (Weka.Pressure A i w)

def Within (X : Path (Fin d)) (J : List (Fin d)) :=
  ∀ i, i∈J → (i,none)∈X

variable {J K : List (Fin d)}

theorem append (A B : List (Box d)) (w : Window d) :
    Active.count (A++B) w=Active.count A w+Active.count B w := by
  simp [Active.count,total]

theorem encode (p : FlareCut.Balanced A) (z : mass id A X=0)
    {w : Window d} (a : Along X w) (t : Within X J) :
    bit (mix A J) w=hits A J w%2 := by
  induction J with
  | nil => rfl
  | cons i J ih =>
    have e := active p (t i List.mem_cons_self) z a
    have m := ih (fun _ v => t _ (List.mem_cons_of_mem _ v))
    unfold bit mix hits at m ⊢
    unfold bit at e
    rw [List.flatMap_cons,append,total_cons]
    omega

theorem dark (r : Weka.Guard A X) (z : mass id A X=0)
    {w : Window d} (a : Along X w) (b : External X w) (t : Within X J) :
    bit (mix A J) w=0 := by
  induction J with
  | nil => rfl
  | cons i J ih =>
    have e := clear r (t i List.mem_cons_self) z a b
    have m := ih (fun _ v => t _ (List.mem_cons_of_mem _ v))
    unfold bit mix at m ⊢
    unfold bit at e
    rw [List.flatMap_cons,append]
    omega

theorem linear (r : Weka.Guard A X) (z : mass id A X=0)
    (h : Short M X) (g : Matched A M X) (j : Within X J) (k : Within X K)
    (e : ∀ w, Signal A M X w → hits A J w%2=hits A K w%2) :
    ∀ w, Along X w → hits A J w%2=hits A K w%2 := by
  intro w a
  rw [←encode r.even z a j,←encode r.even z a k]
  apply Tinkerbird.unique h _ _ w a
  · exact fun x t y => (dark r z t y j).trans (dark r z t y k).symm
  intro x t v
  rw [encode r.even z t j,encode r.even z t k]
  exact e x (signal h z g t v)

end Ternary.Stilts
