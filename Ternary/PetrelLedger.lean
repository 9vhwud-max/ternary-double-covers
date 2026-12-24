import Ternary.HarrierDepth

/-! Recover every row and unordered edge of a tight allocation. -/
namespace Ternary.Petrel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {s r i j k : Fin d} {v w : Z}


theorem each_eq {F G : Fin d → Nat} (h : ∀ i, F i ≤ G i)
    (e : sumI G ≤ sumI F) (i : Fin d) : F i=G i := by
  let R j := G j-F j
  have a (j) : R j+F j=G j := Nat.sub_add_cancel (h j)
  have g := congrArg sumI (funext a)
  rw [sumI_add] at g
  have := sumI_ge R i
  have := a i; omega

theorem fund (L : List (Box d)) (g : Fin d → Nat) (F : Fin d → Fin d → Nat)
    (rows : ∀ i, g i ≤ sumI (F i))
    (edge : ∀ i j, F i j+F j i ≤ Xij L i j) :
    sumI g ≤ C L 2 ∧ (C L 2≤sumI g →
      (∀ i, sumI (F i)=g i) ∧ (∀ i j, Xij L i j=F i j+F j i)) := by
  let K (i j) := F i j + F j i
  have le (i) : sumI (K i)≤sumI (Xij L i) := sumI_mono (edge i)
  have r := sumI_mono rows
  have s := sumI_mono le
  have u : sumI (fun i => sumI (K i)) =
      sumI (fun i => sumI (F i)) + sumI (fun i => sumI (F i)) := by
    simp only [K,sumI_add,← transpose F]
  have p := sum_Xij L
  constructor
  · omega
  intro q
  refine ⟨fun i => (each_eq rows (by omega) i).symm,?_⟩
  have t := each_eq le (by omega)
  exact fun i j => (each_eq (edge i) (Nat.le_of_eq (t i).symm) j).symm

theorem call_edge (c : shout L i j) : i≠j ∧ 3≤Xi L j+Xij L i j := by
  obtain ⟨v,_,e⟩ := c
  by_cases ij : i=j
  · subst j; rw [y_self] at e; omega
  exact ⟨ij,Nat.le_trans e (Y_cap L i j ij v)⟩

theorem call_exists (h : Double L) (a : C L 0≤2) (u : Xi L i≤1) :
    ∃ j, shout L i j := by
  obtain ⟨v,hv⟩ := Avocet.point_free h a u
  obtain ⟨j,_,p⟩ := Avocet.shout_at h hv
  exact ⟨j,v,hv,p⟩

theorem lone_cost (h : Double L) (a : C L 0≤2) (u : Xi L i=0) (ij : i≠j)
    (e : ∀ k, shout L i k → k=j) : 6≤Xi L j+2*Xij L i j := by
  have p (v : Z) : 6≤3*sources L i v + 2*Y L i j v := by
    by_cases z : sources L i v=0
    · obtain ⟨k,_,r⟩ := Avocet.shout_at h z
      rw [e k ⟨v,z,r⟩] at r; omega
    have := (child_cost h i v).2.1; omega
  have r := source_sum L i
  have t := Y_sum L i j ij
  have := p 0; have := p 1; have := p 2
  unfold sum3 at r t; omega

end Ternary.Petrel
