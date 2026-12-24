import Ternary.HarrierThin

/-! Transfer of the actual pairs and three-axis marginals through suspension. -/
namespace Ternary.Harrier
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

variable {f : Fin d → Fin d}

open Hazel Ibis
variable {x : Box d} {R : List (Box d)}

def Parts (L : List (Box d)) (x : Box d) (R : List (Box d)) :=
  ∀ F : Box d → Nat, total L F = 2*F x + total R F

theorem with_parts (h : Double L) (a : C L 0 = 2) (b : C L 1 = 0) :
    ∃ (x : Box d) (R : List (Box d)), pairs x = 0 ∧ Parts L x R ∧ C R 3 = C L 3 ∧
      let A := rise x R
      Double A ∧ C A 0 = 0 ∧ C A 1 = 3 ∧
      Xi A 0 = 3 ∧ (∀ i, Xij A 0 i = 0) ∧
      ∀ k, 0 < k → C A (k+1) = C L (k+1) + C L k := by
  obtain ⟨x,R,hx,_,g⟩ := twins h a b
  have same (k : Nat) (hk : 0 < k) : C L k = C R k := by
    unfold C
    rw [g,hx,ite_eq_right (show 0 ≠ k by omega)]
    omega
  have u : C R 0 = 0 := by
    unfold C at a ⊢; rw [g,hx,ite_eq_left rfl] at a; omega
  have r : C R 1 = 0 := (same 1 (by decide)).symm.trans b
  refine ⟨x,R,hx,g,(same 3 (by decide)).symm,?_,(rise_zero x R).trans u,?_,rise_X x R hx u,rise_Xij x R hx r,?_⟩
  · intro p
    rw [rise_hits]
    have t := h p.2
    change total L (fun y => hit y p.2) = 2 at t
    rwa [g] at t
  · rw [rise_next x R 0 hx,r,u]; rfl
  · intro k hk
    rw [rise_next x R k hx,ite_eq_right (Nat.ne_of_gt hk),Nat.zero_add,same k hk,
        same (k+1) (by omega)]

theorem wide_succ (u : Side) (y : Box d) (i : Fin d) :
    wide (atop u y) i.succ = wide y i := rfl

theorem pair_up (hx : pairs x = 0) (p : Parts L x R) (ij : i ≠ j) :
    Xij (rise x R) i.succ j.succ = Xij L i j := by
  rw [← pair_total _ (show i.succ ≠ j.succ from fun e => ij (Fin.succ_inj.mp e)),
    ← pair_total _ ij,p,rise,total_cons,total_cons,total_cons,doublet_sum]
  have z (v : Z) : pair i.succ j.succ (atop (.omitOne v) x) = 0 := by
    simp [pair,atop_pair,hx]
  rw [z,z,z,show pair i j x = 0 by simp [pair,hx]]
  simp only [Nat.zero_add,Nat.mul_zero]
  apply same; intro y _
  have t := wide2 y ij
  simp only [pair,atop_pair,atop_one,wide_succ]
  have z' : ¬(pairs y + 1 = 2 ∧ wide y i = 1 ∧ wide y j = 1) := by omega
  simp only [z',ite_false,Nat.add_zero]
  rfl

theorem cube_up (D : Distinct i j k) (y : Box d) :
    cube i.succ j.succ k.succ (atop (.omitOne 0) y) = 0 := by
  have t := wide3 y D.1 D.2.1 D.2.2
  simp only [cube,atop_pair,wide_succ]
  have z' : ¬(pairs y + 1 = 3 ∧ wide y i = 1 ∧ wide y j = 1 ∧ wide y k = 1) := by omega
  simp only [z',ite_false]

theorem counts_old (hx : pairs x = 0) (p : Parts L x R) (i j k : Fin d) :
    count (R.map (atop (.one 0))) i.succ j.succ k.succ = count L i j k := by
  unfold count
  rw [p,show cube i j k x = 0 by simp [cube,hx],Nat.mul_zero,Nat.zero_add]
  simp only [total,List.map_map,Function.comp_def,cube,atop_one,wide_succ]
  rfl

theorem packet_up (hx : pairs x = 0) (p : Parts L x R) (D : Distinct i j k) (v : Z) :
    packet (rise x R) i.succ j.succ k.succ v = packet L i j k v := by
  unfold packet freqAt
  rw [p,rise,total_cons,total_cons,total_cons,doublet_sum]
  have z (u : Z) : cube i.succ j.succ k.succ (atop (.omitOne u) x) = 0 := by
    simp [cube,atop_pair,hx]
  rw [z,z,z,show cube i j k x = 0 by simp [cube,hx]]
  simp only [Nat.zero_mul,Nat.zero_add,Nat.mul_zero]
  apply same; intro y _
  rw [cube_up D y,Nat.zero_mul,Nat.add_zero]
  rfl

end Ternary.Harrier
