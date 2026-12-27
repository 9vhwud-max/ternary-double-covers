import Ternary.LyrebirdStrip

/-! One rank budget over all distinct sources using the target set. -/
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


variable {n : Nat} {S T : List (Fin d)} {B : List (Box n)}
  {f : Fin n → Fin d} {r : Box d → Box n}

theorem lift_signal (s : Strip A S B f r) (a : Fin n) (e : Common A S (f a)) :
    Signal B a := by
  obtain ⟨_,w,p,h⟩ := e
  obtain ⟨x,_,q⟩ := s.windows w h
  exact ⟨x,q _ p⟩

theorem charge_sum (s : Strip A S B f r) (u : ∀ j∈T, Common A S j) :
    sumI (fun i => total T (fun t => if f i=t then 1 else 0))=T.length := by
  induction T with
  | nil => exact sumI_zero _
  | cons a T ih =>
    obtain ⟨k,hk⟩ := (s.rest a).mp (u _ List.mem_cons_self).1
    have e (j) : f j=a ↔ j=k := ⟨fun t => s.frame.inj (t.trans hk.symm),
      fun t => by rw [t,hk]⟩
    simp only [total_cons,e,sumI_add,sumI_delta,
      ih (fun t ht => u _ (List.mem_cons_of_mem _ ht)),List.length_cons,Nat.add_comm]

theorem joint_score (s : Strip A S B f r)
    (u : ∀ j∈T, Common A S j) (n : T.Nodup) : T.length≤score B := by
  rw [←charge_sum s u]
  apply sumI_mono
  intro k
  have z (V : List (Fin d)) (e : f k∉V) : total V (fun t => if f k=t then 1 else 0)=0 := by
    induction V with
    | nil => rfl
    | cons b V ih =>
      simp only [List.mem_cons,not_or] at e
      rw [total_cons,ite_eq_right e.1,ih e.2,Nat.zero_add]
  induction T with
  | nil => exact Nat.zero_le _
  | cons a T ih =>
    obtain ⟨ne,g⟩ := List.nodup_cons.mp n
    rw [total_cons]
    by_cases h : f k=a
    · subst a
      have e := lift_signal s _ (u _ List.mem_cons_self)
      rw [ite_eq_left rfl,z T ne,lamp,ite_eq_left e]
      omega
    rw [ite_eq_right h,Nat.zero_add]
    exact ih (fun t ht => u _ (List.mem_cons_of_mem _ ht)) g

end Ternary.Lyrebird
