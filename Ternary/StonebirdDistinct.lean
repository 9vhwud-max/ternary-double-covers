import Ternary.StonebirdWords

/-! No duplicates within a profile.  -/
namespace Ternary.Stonebird
open Cycle Lift
set_option maxHeartbeats 6680000
set_option maxRecDepth 6686

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad Cloudwing Blossomwing Dodo

theorem nodup_branch (a : Hue) (r : Nat) {X : List Pt} (p : X.Nodup) :
    (branch a r X).Nodup := by
  unfold branch
  split
  · unfold List.Nodup at *
    rw [List.pairwise_map]
    simpa using p
  · simp

theorem disjoint {a b : Hue} {r s : Nat} {X Y : List Pt} {x y : Pt} (f : a≠b)
    (u : x∈branch a r X) (v : y∈branch b s Y) : x≠y := by
  obtain ⟨_,x,_,rfl⟩ := pick u
  obtain ⟨_,y,_,rfl⟩ := pick v
  exact fun h => f (List.cons.inj h).1

theorem unique_words (d i j k : Nat) : (words d i j k).Nodup := by
  induction d generalizing i j k with
  | zero => simp [words]
  | succ d ih =>
    rw [words,List.nodup_append,List.nodup_append]
    refine ⟨⟨nodup_branch _ _ (ih _ _ _),nodup_branch _ _ (ih _ _ _),?_⟩,
      nodup_branch _ _ (ih _ _ _),?_⟩
    · exact fun _ u _ v => disjoint (by decide) u v
    intro x u y v
    rcases List.mem_append.mp u with g|g
    · exact disjoint (by decide) g v
    · exact disjoint (by decide) g v

theorem equation {d i j k : Nat} {L : List Tile}
    (v : LowCorners d L) (e : i+j+k=d) (u : Rich i j k)
    (c : (L.map Nightbird.specialCost).sum < ways d i j k) : value d L i j k = 2 := by
  exact rich_eq v e u (unique_words d i j k) (histogram e) (by rw [total]; exact c)

end Ternary.Stonebird
