import Ternary.MyrrhMixParameters

/-! Uniform candidates throughout a full branching tree. -/
namespace Ternary.MyrrhMix
open Cycle Lift
set_option maxHeartbeats 12480000
set_option maxRecDepth 12486

open ForkBoard (Floor tensor)
open ForkCells (rect)
open ForkSeat (Seat boxes)
open ForkChart (Trade)
open GrovePath (Entry Sound Move)
open GroveSeed (Slice)
open GroveSum (embed)
open DeltaRoots (add layer)
variable {P Q : Floor} {k r h R j i : Nat}
variable {x y z : P.Key}
open MyrrhSeed (Packet)
open MyrrhPlace (route push)
open MyrrhCrown (node fork steps)
variable {d F : Nat}
open MyrrhSignal (Dial Issue Range Law Clue meter)
variable {D : Dial P} {T : Issue P k} {A : Packet P k x} {B : Packet P k y}
variable {E : Dial Q} {U : Issue Q k} {w v u : Q.Key}
open MyrrhWidth (west east wRoute eRoute wRange eRange wChange eChange join)
variable {S : P.Key → Bool}
open MyrrhCake (choose casesOf westEq eastEq)
open MyrrhStack (Flag Block cross)
open MyrrhCode (candidate)
open MyrrhChain (put)
open GroveReady (sumAt)
variable {α β : Type}
open MyrrhShelf (val score pair rows)
open MyrrhTraceback (count putSize)
open MyrrhPrefix (Audit series)
variable {a b c m n L H : Nat}
open MyrrhRead (loss mass)
theorem height (h R : Nat) (p : 0<R) :
    ∃ P : Floor, ∃ D : Dial P, ∃ T : Issue P (2^h),
      Law D T (h*R) ∧ P.d+1≤(3*R)^h ∧
      2^R*P.keys.length≤2^R*score T+(2^h-1)*P.keys.length := by
  induction h with
  | zero =>
    refine ⟨_,MyrrhSignal.start,MyrrhSignal.single,?_,Nat.le_refl 1,?_⟩
    · rw [Nat.zero_mul]; exact MyrrhSignal.base
    change 2^R*1≤2^R*1+(1-1)*1
    exact Nat.le_refl _
  | succ h ih =>
    obtain ⟨P,D,T,a,d,r⟩ := ih
    obtain ⟨Q,E,U,b,g⟩ := series a R R (Nat.le_refl _)
    rw [Nat.pow_succ 2 h,Nat.mul_comm (2^h) 2,Nat.succ_mul h R,Nat.add_comm (h*R) R]
    refine ⟨Q,E,U,b.law,?_,?_⟩
    · rw [g.1]
      exact space p d
    have w := loss g r
    rw [rate,Nat.pow_succ 2 h,Nat.mul_comm (2^h) 2] at w
    exact w

end Ternary.MyrrhMix
