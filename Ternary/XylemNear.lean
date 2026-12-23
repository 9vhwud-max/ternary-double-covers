import Ternary.XylemSurvey
import Ternary.XylemOrbit

/-!
# One more box than the four-dimensional optimum
The 33 representatives and twelve rank profiles are upper lists. No
sufficiency of the row constraints is assumed, even for the rank profiles.
-/
namespace Ternary.Xylem
open Lower Chart Support Wren
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

theorem near {L : List (Box 4)} (h : Double L) (hlen : L.length = 22) :
    table L ∈ candidates :=
  by_order (fun x => x ∈ candidates) (fun _ e o => listed (canonical_short e o))
    closed0 closed1 closed2 L ⟨h,hlen⟩

abbrev Band := Nat × Nat × Nat × Nat × Nat

def rank (x : P4) : Band := (c40 x,c41 x,c42 x,c43 x,c44 x)

def rankList : List Band := [
  (0,3,7,8,4),
  (0,3,9,5,5),
  (0,5,4,9,4),
  (0,5,6,6,5),
  (0,7,3,7,5),
  (0,9,0,8,5),
  (0,9,2,5,6),
  (2,0,8,8,4),
  (2,0,10,5,5),
  (2,2,7,6,5),
  (2,4,6,4,6),
  (2,8,0,6,6)]

theorem rank_count : rankList.length = 12 := rfl

theorem rank_swap0 (X : P4) : rank (swap0 X) = rank X := by
  simp only [rank,swap0,c40,c41,c42,c43,c44,Prod.mk.injEq]
  refine ⟨trivial,?_,?_,?_,trivial⟩ <;> ac_rfl

theorem rank_swap1 (X : P4) : rank (swap1 X) = rank X := by
  simp only [rank,swap1,c40,c41,c42,c43,c44,Prod.mk.injEq]
  refine ⟨trivial,?_,?_,?_,trivial⟩ <;> ac_rfl

theorem rank_swap2 (X : P4) : rank (swap2 X) = rank X := by
  simp only [rank,swap2,c40,c41,c42,c43,c44,Prod.mk.injEq]
  refine ⟨trivial,?_,?_,?_,trivial⟩ <;> ac_rfl

theorem histograms {L : List (Box 4)} (h : Double L) (hlen : L.length = 22) :
    rank (table L) ∈ rankList := by
  have ok : shortlist.all (fun u => rankList.contains (rank u)) = true := by
    decide +kernel
  apply by_order (fun x => rank x ∈ rankList) _ _ _ _ L ⟨h,hlen⟩
  · exact fun _ e o => List.contains_iff_mem.mp
      (List.all_eq_true.mp ok _ (canonical_short e o))
  · intro x; rw [rank_swap0]; exact id
  · intro x; rw [rank_swap1]; exact id
  · intro x; rw [rank_swap2]; exact id

/-- Every row is a separate price valid for every size. -/
def Rates (a b c t : Nat) : Prop :=
  108 ≤ 9*a+8*b+6*c+6*t ∧
  58 ≤ 13*a+10*b+4*c+0*t ∧
  354 ≤ 27*a+26*b+20*c+20*t ∧
  282 ≤ 29*a+26*b+20*c+8*t ∧
  1590 ≤ 115*a+118*b+92*c+88*t ∧
  3378 ≤ 297*a+306*b+244*c+104*t ∧
  4290 ≤ 305*a+354*b+276*c+184*t ∧
  5742 ≤ 423*a+494*b+396*c+216*t

private theorem cheap_rates {a b c t z : Nat} (h : (a,b,c,t,z) ∈ rankList) :
    Rates a b c t := by
  simp only [rankList,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  rcases h with
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ <;>
    unfold Rates <;> decide

set_option maxHeartbeats 12000000 in
private theorem large_rates (a b c t z : Nat)
    (size : 23 ≤ a+b+c+t+z) (vol : a+2*b+4*c+8*t+16*z = 162)
    (top : 6 ≤ 3*a+2*b) (pen : 12 ≤ 2*a+2*b+c) : Rates a b c t := by
  unfold Rates
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals lia

theorem rates {L : List (Box 4)} (h : Double L) :
    Rates (c40 (table L)) (c41 (table L)) (c42 (table L)) (c43 (table L)) := by
  by_cases h1 : L.length = 21
  · obtain ⟨a,b,c,d,_⟩ := Support.optimal _ (valid4 h h1)
    rw [table_prof,a,b,c,d]
    unfold Rates
    decide
  by_cases h2 : L.length = 22
  · exact cheap_rates (z := c44 (table L)) (histograms h h2)
  have test (f g : List Nat) := layer_sum h f g
  simp only [rank_table L (costs 4 0 _ _)] at test
  have a : 1440 ≤ c40 (table L)*240+c41 (table L)*240+c42 (table L)*120+
      c43 (table L)*0+c44 (table L)*0 := test [0,0,0,2] [0,0,5]
  have b : 60 ≤ c40 (table L)*30+c41 (table L)*20+c42 (table L)*0+
      c43 (table L)*0+c44 (table L)*0 := test [0,0,0,0,1] []
  refine large_rates _ _ _ _ (c44 (table L)) ?_ (volume_table h) ?_ ?_
  · change 23 ≤ mass4 (table L)
    rw [mass_table]
    have := four h
    omega
  · simp only [P0] at b ⊢; omega
  · simp only [P0] at a ⊢; omega

end Ternary.Xylem
