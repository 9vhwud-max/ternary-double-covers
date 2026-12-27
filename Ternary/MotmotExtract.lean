import Ternary.MotmotCarry

/-! An original-coordinate witness with simultaneous degree and price constraints. -/
namespace Ternary.Motmot
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem account_of_located (h : Located A) :
    ∃ R E, Account A R E := by
  obtain ⟨n,B,N,f,r,p,g⟩ := h
  obtain ⟨T,a⟩ := axes B
  refine ⟨T.map f,Flow B N T f,count_map p a,four_orig g a,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact rich_frame p (g.rich ((a.2 _).mp hj))
  · rintro _ _ ⟨x,hx,y,hy,rfl,rfl,z⟩
    exact ⟨List.mem_map.mpr ⟨_,hx,rfl⟩,List.mem_map.mpr ⟨_,hy,rfl⟩,
      joint_frame p (Lyrebird.arrow g.even (g.signal z))⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact in_orig p g a j hj
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact out_orig p g a j hj
  rw [move_total,move_total]
  have t := global g a
  apply Nat.le_trans _ (Nat.le_trans t _)
  · apply total_le;intro i _;exact price_frame p g a i
  · apply total_le;intro i _;exact capacity_frame p i

theorem account (h : Mixed A M) (hp : A≠[]) (hn : A.length+M.length≤2^d) :
    ∃ R E, Account A R E := account_of_located (locate h hp hn)

theorem strict_cost (h : Mixed A M) (hp : A≠[]) (n : ¬∃ R E, Account A R E) :
    2^d<A.length+M.length :=
  Nat.lt_of_not_ge (fun e => n (account h hp e))

end Ternary.Motmot
