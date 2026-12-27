import Ternary.MynahTotal

/-! Return both estimates to the original axes. -/
namespace Ternary.Mynah
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird Motmot
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem strong_account (h : Located A) :
    ∃ R E, Account A R E ∧ total R (due A R)≤total R (fun i => purse (singlesAt A i)) := by
  obtain ⟨n,B,N,f,r,p,g⟩ := h
  obtain ⟨T,a⟩ := axes B
  refine ⟨T.map f,Flow B N T f,⟨count_map p a,four_orig g a,?_,?_,?_,?_,?_⟩,?_⟩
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
  · rw [move_total,move_total]
    apply Nat.le_trans _ (Nat.le_trans (global g a) _)
    · apply total_le;intro i _;exact price_frame p g a i
    · apply total_le;intro i _;exact capacity_frame p i
  rw [move_total,move_total]
  apply Nat.le_trans _ (Nat.le_trans (total_cost g a) _)
  · apply total_le;intro i _;exact price_frame p g a i
  · apply total_le;intro i _;exact purse_mono (singles_frame p i)

end Ternary.Mynah
