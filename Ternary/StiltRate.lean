import Ternary.StiltSheet

/-! Sharp elementary letter prices; one extra unit buys at most one exception. -/
namespace Ternary.Stilt
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora
variable {B : List (Box 5)}
variable {b c j p K : Nat} {x y z : Z → Nat} {u v w : Z}

def tune (x y z : Nat) := 7*x+6*y+4*z

def basic (x y z : Nat) : Prop :=
  (x=0 ∧ y=3 ∧ z=8) ∨ (x=2 ∧ y=6 ∧ z=0) ∨ (x=4 ∧ y=3 ∧ z=1)

theorem Tile.low {r s t : Nat} (f : Tile r s t) (a : r≤5) :
    (tune r s t=50 ∧ basic r s t) ∨ 58≤tune r s t := by
  have m := f.par
  unfold tune basic
  rcases show r=0 ∨ r=2 ∨ r=4 by omega with rfl|rfl|rfl
  · have := f.zero rfl; omega
  · have := f.two rfl; omega
  have := f.four rfl; omega

theorem Tile.even {r s t : Nat} (f : Tile r s t) : r%2=0 := by
  have := f.par; omega

theorem Tile.all {r s t : Nat} (f : Tile r s t) : 42≤tune r s t := by
  by_cases h : r≤5
  · have := f.low h; omega
  unfold tune; omega

def mark (x y z : Z → Nat) (v : Z) := tune (x v) (y v) (z v)

theorem Sheet.total (f : Sheet b c j p K x y z) :
    sum3 (mark x y z) = 8*(j+K)+6*b+4*c := by
  have := f.xs; have := f.ys; have := f.zs
  unfold sum3 mark tune; omega

theorem Sheet.bounds (f : Sheet b c j p K x y z) (h : j≤5) (v : Z) :
    50≤mark x y z v ∧ (mark x y z v<58 → basic (x v) (y v) (z v)) := by
  have q := (f.get v).low (Nat.le_trans (f.cap v).1 h)
  unfold mark
  rcases q with ⟨p,r⟩|q
  · exact ⟨by omega,fun _ => r⟩
  exact ⟨by omega,fun _ => by omega⟩

theorem Sheet.low (f : Sheet b c j p K x y z) (h : j≤5) :
    150≤8*(j+K)+6*b+4*c := by
  have q := f.total
  have := (f.bounds h 0).1; have := (f.bounds h 1).1; have := (f.bounds h 2).1
  unfold sum3 at q; omega

theorem Sheet.one (f : Sheet b c j p K x y z) (h : j≤5) (e : 8*(j+K)+6*b+4*c≤158) :
    ∃ v w u, w≠v ∧ u≠v ∧ w≠u ∧ basic (x w) (y w) (z w) ∧ basic (x u) (y u) (z u) := by
  have q := f.total
  have t := f.bounds h 0; have r := f.bounds h 1; have s := f.bounds h 2
  unfold sum3 at q
  by_cases a : 58≤mark x y z 0
  · exact ⟨0,1,2,by decide,by decide,by decide,r.2 (by omega),s.2 (by omega)⟩
  by_cases m : 58≤mark x y z 1
  · exact ⟨1,0,2,by decide,by decide,by decide,t.2 (by omega),s.2 (by omega)⟩
  exact ⟨2,0,1,by decide,by decide,by decide,t.2 (by omega),r.2 (by omega)⟩

theorem Sheet.tight (f : Sheet b c j p K x y z) (h : j≤5) (e : 8*(j+K)+6*b+4*c≤150)
    (v : Z) : basic (x v) (y v) (z v) := by
  have q := f.total
  have := (f.bounds h 0).1; have := (f.bounds h 1).1; have := (f.bounds h 2).1
  apply (f.bounds h v).2
  unfold sum3 at q; rcases three v with rfl|rfl|rfl <;> omega

end Ternary.Stilt
