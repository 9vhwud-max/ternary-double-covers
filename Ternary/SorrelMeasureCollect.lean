import Ternary.SorrelHiddenRadius

/-! One narrow representative per positive profile and a sentinel. -/
namespace Ternary.SorrelMeasure
open Cycle Lift
set_option maxHeartbeats 15280000
set_option maxRecDepth 15286

variable {α ι : Type} {n m j k r : Nat} {a b : Rat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter)
open SorrelRestrict (third thirds)
open SorrelStep (leak)
open SorrelError (Face count)
open SorrelUnion (singletons vol span)
open SorrelVolume (tail low)
open SorrelOpener (stages band)
variable {A : List (Box n)}
open SorrelProfile (avg)
open SorrelVisual (patch)
open SorrelExtreme (bad charge)
open SorrelCore (Safe)
open SorrelSparse (toll Preserves)

open SorrelRank (loose singles relabel covers)
variable {x : Face n} {u v : Box n}
open SorrelCounted (poor checkBox)
open SorrelPanel (half halves)
open SorrelUnion (thin)
open SorrelMany (energy priceTag)
open SorrelRare (LowCost)
open SorrelBroad (heavy)
open SorrelDemandSet (fresh joint)
open SorrelShiftLoss (pairs)
open SorrelAllFace (Escape)
open SorrelSmallBody (own)
variable {P : List (Point n)} {y : Point n}
open SorrelPatchWord (past)
open SorrelTotals (Trail)
open SorrelBridgeSet (limit)
open HemlockWidth (profile)
open HemlockTeller (census occurs)
open HemlockMaps (patterns)
open SorrelTwinBlock (blank)
open SorrelHidden (Shields)
theorem collect (A : List (Box n)) (l : 0<m) (t : Nat) :
    ∃ L : List (Box n), L.length≤census A t+1 ∧
      (∀ b∈L, singles b<m) ∧
      ∀ b∈A, singles b<m → profile b≤t → ∃ u∈L, profile u=profile b := by
  induction t with
  | zero =>
    exact ⟨[blank n],Nat.le_refl _,
      fun b p => by rw [List.mem_singleton.mp p,(SorrelTwinBlock.zero n).2]; exact l,
      fun b _ _ p => ⟨blank n,List.mem_singleton_self _,
        by rw [(SorrelTwinBlock.zero n).1]; omega⟩⟩
  | succ t ih =>
    obtain ⟨L,z,q,f⟩ := ih
    rw [census]
    by_cases e : ∃ b∈A, singles b<m ∧ profile b=t+1
    · obtain ⟨a,d,u,v⟩ := e
      rw [HemlockTeller.member.mpr ⟨a,d,v⟩]
      refine ⟨a::L,?_,?_,?_⟩
      · rw [List.length_cons]; change L.length+1≤census A t+1+1; omega
      · intro b p; rcases List.mem_cons.mp p with r|r
        · rw [r]; exact u
        exact q b r
      intro b p w h
      by_cases g : profile b=t+1
      · exact ⟨a,List.mem_cons_self,v.trans g.symm⟩
      obtain ⟨c,s,r⟩ := f b p w (by omega)
      exact ⟨c,List.mem_cons_of_mem _ s,r⟩
    refine ⟨L,by omega,q,fun b p w h => f b p w ?_⟩
    have v : profile b≠t+1 := fun g => e ⟨b,p,w,g⟩
    omega

end Ternary.SorrelMeasure
