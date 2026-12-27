import Ternary.MynahSkew

/-! An expensive input at indegree four forces three other prices to be skew. -/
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


theorem hot_pair (p : FlareCut.Balanced A) (r : A.length≤score A+2)
    (t : Tri A j) : Paired A j := by
  intro b hb
  cases e : axis b j with
  | omitOne v => exact ⟨v,rfl⟩
  | one v =>
    have q := List.length_pos_iff.mpr (List.ne_nil_of_mem hb)
    exact (not_flat t (rigid p q r ⟨b,hb,v,e⟩)).elim

theorem four_skew {a b c t : Fin d}
    (p : FlareCut.Balanced A) (s : singlesAt A j≤6)
    (ga : Sends A a j) (gb : Sends A b j) (gc : Sends A c j) (gt : Sends A t j)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (at' : a≠t) (bt : b≠t) (ct : c≠t)
    (g : 2≤fee A a j) : ∃ v, 4≤tickets A j b v := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    have h : [a,b,c,t].Nodup := by simp [ab,ac,bc,at',bt,ct]
    have u := prevs_le (i:=j) h (fun x hx => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> assumption)
    change 4≤score (singles A j) at u
    obtain ⟨x,rfl⟩ := old_onto j a ga.1
    obtain ⟨y,rfl⟩ := old_onto j b gb.1
    obtain ⟨z,rfl⟩ := old_onto j c gc.1
    obtain ⟨l,rfl⟩ := old_onto j t gt.1
    have n : (singles A j).length≤6 := by rw [LimeProfile.singles];exact s
    have q := LimeFree.evenSingles p j
    have m : Big (singles A j) x := by
      intro v
      rw [←ticket_free]
      unfold fee at g
      have w : v=0 ∨ v=1 ∨ v=2 := (by decide : ∀ v : Fin 3, v=0 ∨ v=1 ∨ v=2) v
      rcases w with rfl|rfl|rfl <;> omega
    have av := Lyrebird.tri q (signal_free gb)
    have bv := Lyrebird.tri q (signal_free gc)
    have cv := Lyrebird.tri q (signal_free gt)
    have r : (singles A j).length≤score (singles A j)+2 := by omega
    cases d
    · exact Fin.elim0 x
    obtain ⟨y',ey⟩ := old_onto x y (fun e => ab (by rw [e]))
    obtain ⟨z',ez⟩ := old_onto x z (fun e => ac (by rw [e]))
    obtain ⟨l',el⟩ := old_onto x l (fun e => at' (by rw [e]))
    subst y;subst z;subst l
    have f : Fan (singles A j) x y' z' l' :=
      ⟨q,n,m,signal_free ga,av,bv,cv,fun e => bc (by rw [e]),
        fun e => bt (by rw [e]),fun e => ct (by rw [e])⟩
    obtain ⟨v,vh⟩ := f.skew (hot_pair q r av) (hot_pair q r bv) (hot_pair q r cv)
    exact ⟨v,by rw [ticket_free];exact vh⟩

end Ternary.Mynah
