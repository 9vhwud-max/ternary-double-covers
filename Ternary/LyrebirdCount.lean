import Ternary.LyrebirdRigid

/-! Count distinct parents without double-counting a retained coordinate. -/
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


def prevs (i : Fin (d+1)) (T : List (Fin (d+1))) (j : Fin d) :=
  total T (fun t => if old i j=t then 1 else 0)

theorem prevs_total {T : List (Fin (d+1))} (u : ∀ t∈T, t≠i) :
    sumI (prevs i T)=T.length := by
  induction T with
  | nil =>
    change sumI (fun _ : Fin d => 0)=0
    exact sumI_zero _
  | cons a T ih =>
    obtain ⟨k,hk⟩ := old_onto i a (u _ List.mem_cons_self)
    have eq : prevs i (a::T) = fun j => (if j=k then 1 else 0)+prevs i T j := by
      funext j
      have t : old i j=a ↔ j=k := ⟨fun e => old_inj _ _ _ (e.trans hk.symm),by
        intro e;rw [e,hk]⟩
      simp only [prevs,total_cons,t]
    rw [eq,sumI_add,sumI_delta,ih (fun t ht => u _ (List.mem_cons_of_mem _ ht)),
      List.length_cons,Nat.add_comm]

theorem prevs_le {T : List (Fin (d+1))} (n : T.Nodup)
    (h : ∀ t∈T, Sends L t i) :
    T.length≤score (singles L i) := by
  rw [←prevs_total (i:=i) (T:=T) (fun t ht => (h t ht).1)]
  apply sumI_mono
  intro k
  have z (V : List (Fin (d+1))) (e : old i k∉V) : prevs i V k=0 := by
    unfold prevs
    induction V with
    | nil => rfl
    | cons b V ih =>
      simp only [List.mem_cons,not_or] at e
      rw [total_cons,ite_eq_right e.1,ih e.2,Nat.zero_add]
  induction T with
  | nil => exact Nat.zero_le _
  | cons a T ih =>
    obtain ⟨ne,g⟩ := List.nodup_cons.mp n
    change (if old i k=a then 1 else 0)+prevs i T k≤_
    by_cases f : old i k=a
    · subst a
      have q := signal_free (h _ List.mem_cons_self)
      rw [ite_eq_left rfl,z T ne,lamp,ite_eq_left q]
      omega
    rw [ite_eq_right f,Nat.zero_add]
    exact ih g (fun t ht => h _ (List.mem_cons_of_mem _ ht))

end Ternary.Lyrebird
