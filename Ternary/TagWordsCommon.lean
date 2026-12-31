import Ternary.TagWordsCorner

/-! Without separation all four opposite cells share an exterior label. -/
namespace Ternary.TagWords
open Cycle Lift
set_option maxHeartbeats 7730000
set_option maxRecDepth 7736

open Rustywing (Hue)
open Snowjay (word)
open Swiftjay (cell)
open Wrenjay (Sees Separates)
open Clayjay (Thin Block)
open Stonjay (projection)
open Birchjay (Sparse)
open Darkjay (Lock)
variable {d : Nat}

theorem propagate {L : List (Box d)} {i j l : Fin d} {a b x y t : Hue}
    (h : Sparse L) (s : Block (projection L i j) a b)
    (r : Controls L i j a b l t)
    (p : x≠a) (w : Appears L i j x y l t) :
    Common L i j a b l t := by
  obtain ⟨c,f,k⟩ := w
  obtain ⟨g,n⟩ := (h i l).1 x
  have e : t≠g := fun a => n ⟨c,f.1,congrArg Prod.fst f.2,k.trans a⟩
  intro u v d1 d2
  obtain ⟨b1,z,q⟩ := enter s p d2 r e
    (fun b1 m j1 => n ⟨b1,m.1,congrArg Prod.fst m.2,j1⟩)
  obtain ⟨g1,n1⟩ := (h j l).1 v
  have e1 : t≠g1 := fun a => n1 ⟨b1,z.1,congrArg Prod.snd z.2,q.trans a⟩
  exact enter s d1 d2 r e1 (fun b1 m j1 => n1 ⟨b1,m.1,congrArg Prod.snd m.2,j1⟩)

theorem common {L : List (Box d)} {i j l : Fin d} {a b : Hue}
    (h : Sparse L) (s : Block (projection L i j) a b) (r : Flat L i j a b l) :
    ∃ t, Common L i j a b l t := by
  obtain ⟨x,p⟩ := show ∃ x, x≠a from ⟨_,Rainjay.away a false⟩
  obtain ⟨y,q⟩ := show ∃ y, y≠b from ⟨_,Rainjay.away b false⟩
  by_cases w : ∃ t, Fixed L i j a b l t
  · obtain ⟨t,v⟩ := w
    have e : Controls L i j a b l t := fun u f => r u t (sees f) (sees v)
    obtain ⟨x1,y1,p1,q1,m⟩ := v
    obtain ⟨c,d1⟩ := Rushjay.nonempty (s _ _ p1 q1)
    exact ⟨t,propagate h s e p1 (y:=y1) ⟨c,d1,m c d1⟩⟩
  obtain ⟨c,m⟩ := Rushjay.nonempty (s _ _ p q)
  exact ⟨word c l,propagate h s (fun _ f => (w ⟨_,f⟩).elim) p (y:=y) ⟨c,m,rfl⟩⟩

end Ternary.TagWords
