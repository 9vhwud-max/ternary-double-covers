import Ternary.WhistlerPins

/-! A common entering pivot at every mixture in one price region. -/
namespace Ternary.Whistler
open Lower Chart
set_option maxHeartbeats 3680000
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
open Weka
variable {i : Fin d} {x : Window d}
open Browncreeper
variable {D Q : List (Box d)} {J K : List (Fin d)} {q r : Nat}
variable {W : List (Window d)} {Y : List (Window (d+1))}
open Hornedowl
variable {b c e k : Nat}
open Mistletoebird Meadowlark
open Rosyfinch
variable {m w s : Nat}
open Bristlebird
variable {E H : Fin d → Fin d → Prop}
open Cardinal
variable {n a t v : Nat} {P L₁ : Window d → Prop} {F : Fin d → Window d → Prop}
open Gumleaf
variable {S T : Window d → Prop} {R : Window (d+1) → Prop}
open Longspur
open Bluefinch
/-- Test a proposed total weighted fee against the two leaf prices. -/
def Toll (d r m c s : Nat) :=
  let k := d-r
  let b := Treepipit.value r
  let e := Treepipit.extra r
  (c=2 ∧ 2^k*m+s<b*4^k+e*3^k) ∨
  (c=1 ∧ 2^k*m+s<(b-1)*4^k+(e+1)*3^k)

instance (d r m c s : Nat) : Decidable (Toll d r m c s) := by unfold Toll;infer_instance

theorem cash (y : Toll d r m c s) (z : 2^(d-r)*q+c*w≤s) : Cash d r m q w := by
  simp only [Cash,Room,Toll,Nat.mul_zero,Nat.add_zero,Nat.mul_add] at y ⊢
  rcases y with ⟨rfl,g⟩|⟨rfl,g⟩ <;> omega

theorem pivot (p : Double A) (f : ChoiceRows A F) (h : J.Nodup)
    (l : 1≤J.length) (b : J.length≤8)
    (g : Toll d J.length A.length c ((d-J.length)*s)) :
    ∃ i, i∉J ∧ ¬Bought (2^(d-J.length)) c s (Entry A F J i) := by
  apply Classical.byContradiction
  intro u
  have a (i x) (y : Entry A F J i x) : i∉J ∧ axis x i=none := by
    have e := f.valid i x y.1
    exact ⟨fun z => y.2.2 i z e,e.1⟩
  obtain ⟨K,r,z⟩ := Pintail.remainder h
  have y (i) (_ : i∈K) : Bought (2^(d-J.length)) c s (Entry A F J i) := by
    apply Classical.byContradiction
    intro w
    apply u
    refine ⟨i,?_,w⟩
    intro m
    apply w
    exact ⟨[],[],by simp,fun x v => False.elim ((a _ x v).1 m)⟩
  obtain ⟨q,W,e,t⟩ := gather_pins K y a
  rw [r] at e
  apply excludes p h rfl l b t _ (cash g e)
  intro x o
  by_cases v : x∈W
  · exact .inr v
  obtain ⟨i,w⟩ := f.total x o.1
  have m : Entry A F J i x := ⟨w,o.2⟩
  exact .inl ⟨⟨i,z i (a i x m).1,m⟩,v⟩

end Ternary.Whistler
