import Ternary.IcterineExample

/-! Exact counts for a pure list under a letter cut. -/
namespace Ternary.Jay
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def Pairs (A : List (Box d)) := ∀ j, ¬Solo A j

theorem pass_pairs (c : Child L i A) (q : Pairs L) : Pairs A :=
  fun _ s => q _ (solo_old c s)

theorem no_free (q : Pairs L) (i : Fin (d+1)) : (singles L i).length=0 := by
  rw [LimeProfile.singles]
  have g (a : Box (d+1)) (ha : a∈L) : HaloAxis.flag i a=0 := by
    unfold HaloAxis.flag
    cases e : axis a i with
    | one v => exact (q i ⟨a,ha,v,e⟩).elim
    | omitOne v => rw [show DawnMix.size (.omitOne v)=2 from side_mass _]
  have z : total L (HaloAxis.flag i) ≤ total L (fun _ => 0) :=
    by apply total_le;intro a ha;exact Nat.le_of_eq (g a ha)
  rw [total_const] at z
  omega

theorem add_count (q : Pairs L) (i : Fin (d+1)) (v : Fin 3) :
    (restrictList L i v).length+pop L i v=L.length := by
  have e : (restrictList L i v).length=total L (fun b => (axis b i).hit v) := by
    simpa only [total_const,Nat.one_mul,Nat.mul_one] using
      restrict_total L i v (fun _ => 1)
  rw [e,pop,←total_plus]
  clear e
  induction L with
  | nil => rfl
  | cons b L ih =>
    have hb : (axis b i).hit v+(if axis b i=.omitOne v then 1 else 0)=1 := by
      cases g : axis b i with
      | one t => exact (q i ⟨b,List.mem_cons_self,t,g⟩).elim
      | omitOne t => simp [Side.hit];split <;> grind
    have q' : Pairs L := by
      rintro j ⟨a,ha,f⟩
      exact q j ⟨a,List.mem_cons_of_mem _ ha,f⟩
    rw [total_cons,hb,ih q',List.length_cons,Nat.add_comm]

theorem child_small (t : Tri L i) (v : Fin 3) :
    2≤(restrictList L i v).length := by
  obtain ⟨u,_,a⟩ := Quartz.minimum L i
  have h : 0 < (hue L i u).length := (LimeProfile.general i t).1 u
  have e : 2*(hue L i u).length ≤ (restrictList L i v).length := (a v).1
  omega

end Ternary.Jay
