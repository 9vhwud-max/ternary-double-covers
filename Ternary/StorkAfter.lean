import Ternary.StorkPacking

/-! Adaptive selection of nine columns, and the number of rows missed by any eight. -/
namespace Ternary.Stork
open Lower Chart
set_option maxHeartbeats 3580000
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
open Mistletoebird
variable {R : Nat → Nat → Prop} {Z : List (Window d)}
open Flyeater
variable {q₀ w₀ w s m a : Nat}
open Thrush
variable {n t : Nat}
open Whiteeye
variable {g : Nat}
def adaptive (d : Nat) := if d=10 then 15 else if d=11 then 14 else 3

theorem after (p : Double A) (t : A.length≤2^d) (a : 10≤d) (b : d≤12)
    (h : D.length≤adaptive d) :
    ∃ J : List (Fin d), J.Nodup ∧ J.length=9 ∧
      Stair A D [] (fun q w => q=0 ∧ w=0) J := by
  rcases (show d=10 ∨ d=11 ∨ d=12 by omega) with y|y|y
  · apply nine (e:=30) (k:=2) (g:=126) p t y (by decide) (single eight_lit)
      eight_exact (by decide) (by decide) (by decide) ⟨rfl,rfl⟩
    rintro _ _ ⟨rfl,rfl⟩
    simp [adaptive,y,Thrush.bill,Thrush.price] at h ⊢
    omega
  · apply nine (e:=30) (k:=3) (g:=234) p t y (by decide) (single eight_lit)
      eight_exact (by decide) (by decide) (by decide) ⟨rfl,rfl⟩
    rintro _ _ ⟨rfl,rfl⟩
    simp [adaptive,y,Thrush.bill,Thrush.price] at h ⊢
    omega
  apply twelves p t y ⟨rfl,rfl⟩
  rintro _ _ ⟨rfl,rfl⟩
  simp [adaptive,y,Thrush.bill,Thrush.price] at h ⊢
  omega

def missed (d : Nat) := if d=10 then 119 else if d=11 then 197 else 63

theorem escapes (p : Double A) (t : A.length≤2^d) (a : 10≤d) (b : d≤12)
    (v : J.length≤8) (l : Blocked A [] J W) :
    missed d≤W.length := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 8≤d by omega)
  have y := both (e:=30) (k:=k) eight_lit eight_exact (by decide) v p l
  rcases (show k=2 ∨ k=3 ∨ k=4 by omega) with rfl|rfl|rfl <;>
    simp [missed] at t y ⊢ <;> omega

end Ternary.Stork
