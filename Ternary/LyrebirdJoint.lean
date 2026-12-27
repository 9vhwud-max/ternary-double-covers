import Ternary.LyrebirdSum

/-! A joint bound for actual losses of every order and its equality case. -/
namespace Ternary.Lyrebird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea DawnDim CometCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


variable {S T : List (Fin d)}

theorem joint_bound (p : FlareCut.Balanced A) (e : S.Nodup) (n : T.Nodup)
    (u : ∀ j∈T, Common A S j) (a : T≠[] ∨ pool A S≠[]) :
    T.length+2≤(pool A S).length := by
  obtain ⟨m,B,f,r,s⟩ := strip p S e
  have len : B.length=(pool A S).length := by rw [s.list,List.length_map]
  have b : 0<B.length := by
    rcases a with a|a
    · obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ a
      obtain ⟨k,rfl⟩ := (s.rest j).mp (u j hj).1
      obtain ⟨x,_,_,q⟩ := lift_signal s _ (u _ hj)
      apply List.length_pos_iff.mpr
      intro z
      rw [z] at q
      contradiction
    rw [len];exact List.length_pos_iff.mpr a
  have := budget s.even b
  have := joint_score s u n
  omega

theorem joint_flat (p : FlareCut.Balanced A) (e : S.Nodup) (n : T.Nodup)
    (u : ∀ j∈T, Common A S j) (a : (pool A S).length≤T.length+2)
    (y : Fin d) (h : y∉S) (z : Solo (pool A S) y) : Flat (pool A S) y := by
  obtain ⟨m,B,f,r,s⟩ := strip p S e
  obtain ⟨j,rfl⟩ := (s.rest _).mp h
  have mem (b) (hb : b∈pool A S) : r b∈B := by
    rw [s.list];exact List.mem_map.mpr ⟨_,hb,rfl⟩
  have len : B.length=(pool A S).length := by rw [s.list,List.length_map]
  obtain ⟨x,hx,v,hv⟩ := z
  have g : Solo B j := ⟨_,mem x hx,v,(s.frame.read _ _).trans hv⟩
  have := joint_score s u n
  have k := rigid s.even (List.length_pos_iff.mpr (List.ne_nil_of_mem (mem _ hx))) (by omega) g
  intro b hb c hc
  rw [←s.frame.read,←s.frame.read]
  exact k _ (mem _ hb) _ (mem _ hc)

theorem six_silent (d : Nat) (i : Fin d) : ¬Signal (Kea.six d) i := by
  rintro ⟨w,_,_,h⟩
  unfold Kea.six at h
  simp only [total_cons] at h
  change (_+(_+(_+(_+(_+(_+0))))))%2=1 at h
  omega

end Ternary.Lyrebird
