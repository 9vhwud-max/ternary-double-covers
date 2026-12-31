import Ternary.BirchjaySparse

/-! A putative small sparse cover has an unseparated synchronized projection. -/
namespace Ternary.Birchjay
open Cycle Lift
set_option maxHeartbeats 7570000
set_option maxRecDepth 7576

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

def Distinguished (L : List (Box d)) :=
  ∀ i j, i<j → ∀ a b, Block (projection L i j) a b → Wrenjay.Separates L i j a b

theorem use_square {L : List (Box d)} (t : Sparse L) (f : Distinguished L) :
    Cedarjay.Fits L := by
  intro i j r
  rcases Clayjay.alternative (t i j) with p|⟨a,b,p⟩
  · exact Or.inl (matrix p)
  exact Or.inr ⟨a,b,sync (t i j) p,f i j r a b p,gap t i j⟩

theorem strict {L : List (Box d)} (t : Sparse L) (f : Distinguished L)
    (h : Double L) : 2^d<L.length :=
  Cedarjay.strict (use_square t f) h

theorem witness {L : List (Box d)} (t : Sparse L)
    (h : Double L) (n : L.length≤2^d) :
    ∃ i j, i<j ∧ ¬Reedfin.Vanishes L i j ∧
      ∃ a b, Block (projection L i j) a b ∧ Darkjay.Lock L i j a b ∧
        ¬Wrenjay.Separates L i j a b := by
  obtain ⟨i,j,p,r,v,q⟩ := Cedarjay.obstruction h n
  rcases Clayjay.alternative (t i j) with b|⟨a,b,m⟩
  · exact (r (matrix b)).elim
  have u := sync (t i j) m
  exact ⟨i,j,p,v,a,b,m,u,fun w => q a b ⟨u,w,gap t i j⟩⟩

end Ternary.Birchjay
