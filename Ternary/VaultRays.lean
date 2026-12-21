import Ternary.VaultTable
import Ternary.VaultField

namespace Ternary.VaultEx
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open scoped Classical
set_option maxHeartbeats 4000000


open Active.Wheel

theorem watch (i : Fin 5) (u : Cut) : field L 0 (arm i u) % 2 = 0 := by
  unfold arm FoldEx.arm;rw [external]
  cases u with
  | none => revert i;decide +kernel
  | some v => revert i v;decide +kernel

theorem beam (i j : Fin 5) : field L j.succ (arm i none) % 2 = if j=i then 1 else 0 :=
  (trace none _ _).trans (tileRays i j)

theorem center (j : Fin 5) : field L j.succ x % 2 = 1 :=
  (trace none _ _).trans (tileCenter j)

theorem edges (i j : Fin 5) (ne : i≠j) : changes L i.succ j.succ := by
  refine ⟨x,none,center i,?_⟩
  change field L j.succ (arm i none) % 2 ≠ _
  rw [center,beam,ite_eq_right ne.symm];decide

theorem paths (i j : Fin 5) : Path L i.succ j.succ := by
  by_cases e : i=j
  · subst j;exact .nil _
  exact .step (.nil _) (edges _ _ e)

theorem masses (i : Fin 5) (u : Cut) : count L (arm i u) = if u=none then 0 else 2 :=
  (sync _).trans (atMass i u)

theorem central (i : Fin 5) : arm i (some 0) = x := by
  have z : axis origin i = some 0 := by revert i; decide +kernel
  unfold arm FoldEx.arm atCut;rw [←z,put_back]; rfl

theorem dead (i : Fin 5) (u : Cut) : ¬serves L 0 (arm i u) := by
  intro h;have := h.1.1;rw [watch] at this;contradiction

theorem lightRay (i j : Fin 5) (u : Cut) (h : field seed j (atCut i u) % 2 = 1) :
    count L (put (arm i u) j.succ none) = 0 :=
  (sync (put (atCut i u) j none)).trans (atStar i j u h)

theorem service5 (i j : Fin 5) (u : Cut) :
    serves L j.succ (arm i u) ↔ field seed j (atCut i u) % 2 = 1 := by
  have eq : field L j.succ (arm i u) % 2 = _ := (trace none (atCut i u) j).trans (tilt i j u)
  refine ⟨fun h => eq.symm.trans h.1.1,fun h => ⟨⟨eq.trans h,?_⟩,none,lightRay i j u h⟩⟩
  intro k
  cases k using Fin.cases with
  | zero => intro e;exfalso;exact Nat.zero_ne_one ((watch i u).symm.trans e)
  | succ k =>
    intro _
    by_cases e : j=k
    · subst k;exact Nat.le_refl _
    exact ordered _ _ (edges j k e)

theorem centerService (i : Fin 5) : serves L i.succ x := by
  rw [←central i,service5,←tilt]
  have z := center i
  rw [←central i] at z
  exact (trace none (atCut i (some 0)) i).symm.trans z

theorem degrees (i : Fin 5) (u : Cut) : crowd L (arm i u) =
    if u=none then 1 else if u=some 0 then 5 else 3 := by
  have z : vote L (arm i u) 0 = 0 := ite_eq_right (dead i u)
  have v : (fun j : Fin 5 => vote L (arm i u) j.succ) =
      fun j => field seed j (atCut i u) % 2 := by
    funext j
    by_cases e : field seed j (atCut i u) % 2 = 1
    · rw [e];exact ite_eq_left ((service5 i j u).mpr e)
    have q : ¬serves L j.succ (arm i u) := mt (service5 i j u).mp e
    rw [show vote L (arm i u) j.succ = 0 from ite_eq_right q];omega
  change vote L (arm i u) 0 + sumI (fun j : Fin 5 => vote L (arm i u) j.succ) = _
  rw [z,Nat.zero_add,v,nService]

end Ternary.VaultEx
