import Ternary.RushjayCap

/-! A second occupied position of a row forces a unique word in the first. -/
namespace Ternary.Rushjay
open Cycle Lift
set_option maxHeartbeats 7580000
set_option maxRecDepth 7586

open Rustywing (Hue)
open Amberwing (tag)
open Waterjay (coord MatrixAt)
open Rainjay (alt away alternatives)
open Limetail (distinct banned)
open Swiftjay (spot cell)
open Snowjay (word)
variable {d k : Nat}
open Clayjay (Thin Block Avoid)
open Stonjay (projection)
open Birchjay (Sparse Distinguished)
open Marshjay (Colors)

theorem different {L : List (Box d)} {i j : Fin d} {x y p q : Hue}
    {c e : Box d} (u : cell L i j x y c) (v : cell L i j p q e)
    (n : (x,y)≠(p,q)) : word c≠word e := by
  intro t
  apply n
  have m : spot i j c=spot i j e := by
    change (word c i,word c j)=(word e i,word e j)
    rw [t]
  exact u.2.symm.trans (m.trans v.2)

theorem nonempty {L : List (Box d)} {i j : Fin d} {x y : Hue}
    (p : projection L i j x y) : ∃ c, cell L i j x y c := by
  obtain ⟨c,m,u,v⟩ := p
  exact ⟨c,m,Prod.ext u v⟩

theorem unique {L : List (Box d)} (h : Cap L) {i j : Fin d} {x y p : Hue}
    {c e : Box d} (u : cell L i j x y c) (v : cell L i j x y e)
    (m : projection L i j x p) (n : y≠p) : word c=word e := by
  obtain ⟨f,w⟩ := nonempty m
  have a : word c i=x := congrArg Prod.fst u.2
  have b : word e i=x := congrArg Prod.fst v.2
  have g : word f i=x := congrArg Prod.fst w.2
  have t := pigeon h u.1 v.1 w.1 i (a.trans b.symm) (a.trans g.symm)
  have r : (x,y)≠(x,p) := fun eq => n (congrArg Prod.snd eq)
  exact t.resolve_right (fun l => l.elim (different u w r) (different v w r))

end Ternary.Rushjay
