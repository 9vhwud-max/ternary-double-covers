import Ternary.TagProfileReading

/-! Pricing occupied squares with a fully determined column. -/
namespace Ternary.TagProfile
open Cycle Lift
set_option maxHeartbeats 7740000
set_option maxRecDepth 7746

open Rustywing (Hue)
open Snowjay (word)
open Swiftjay (cell)
open Wrenjay (Sees Separates)
open Clayjay (Thin Block)
open Stonjay (projection)
open Birchjay (Sparse)
open Darkjay (Lock)
variable {d : Nat}
open TagWords (Flat Fixed Common)

theorem bound {L : List (Box d)} {i j k : Fin d} {a b : Hue} {r : Nat}
    (h : Sparse L) (s : Block (projection L i j) a b) (w : Reads L i j a b k)
    (m : ∀ x, tally L x=r) (p : i≠j) :
    Reedfin.Vanishes L i j ∨ 5*2^d≤4*L.length :=
  Flowjay.test (a:=a) (b:=b) m p
    ⟨Birchjay.sync (h i j) s,distinct h s w,Birchjay.gap h i j⟩

theorem stable {L : List (Box d)} (h : Sparse L) (m : Double L)
    (f : ∀ i j, i<j → ∀ a b, Block (projection L i j) a b →
         ∃ k, Reads L i j a b k) :
    2^d<L.length := by
  apply Birchjay.strict h _ m
  intro i j e a b p
  obtain ⟨_,u⟩ := f i j e a b p
  exact distinct h p u

end Ternary.TagProfile
