import Ternary.HoopoeChild

/-! Joint witnesses from three colours. -/
namespace Ternary.Hoopoe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

def Solo (A : List (Box d)) (i : Fin d) :=
  ∃ b∈A, ∃ v, axis b i=.one v

def Tri (A : List (Box d)) (i : Fin d) :=
  ∀ v, ∃ b∈A, axis b i=.omitOne v

/-- A colour at i can have its own witness at j. -/
def Joint (A : List (Box d)) (i j : Fin d) :=
  ∀ v, ∃ b∈A, axis b i=.omitOne v ∧ ∃ t, axis b j=.one t

def Thin (A : List (Box d)) (i : Fin d) :=
  ∀ j k, Joint A i j → Joint A i k → j=k

def Narrow (A : List (Box d)) := ∀ i, Solo A i → Thin A i

def pop (A : List (Box d)) (i : Fin d) (v : Fin 3) :=
  total A (fun a => if axis a i=.omitOne v then 1 else 0)

def Rich (A : List (Box d)) (i : Fin d) :=
  Solo A i ∧ ∀ v, 4 ≤ pop A i v

/-- Outdegree at most one in the graph induced by the rich coordinates. -/
def Fine (A : List (Box d)) :=
  ∀ i j k, Rich A i → Rich A j → Rich A k → Joint A i j → Joint A i k → j=k

theorem joint_solo {i j : Fin d} (h : Joint A i j) : Solo A j := by
  obtain ⟨b,hb,_,p⟩ := h 0
  exact ⟨b,hb,p⟩

theorem joint_ne {i j : Fin d} (h : Joint A i j) : i≠j := by
  intro e; subst j
  obtain ⟨b,hb,g,t,p⟩ := h 0
  rw [g] at p;contradiction

theorem pure_thin {i : Fin d} (h : ∀ j, ¬Solo A j) : Thin A i := by
  intro j k hj _
  exact (h j (joint_solo hj)).elim

theorem pop_hue (L : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) :
    pop L i v = (hue L i v).length := by
  rw [←LimeFree.hueSize]
  have ht := KiteCore.bucketSum L i (.omitOne v) (fun _ => 1)
  simpa only [pop,total_const,Nat.one_mul] using ht.symm

end Ternary.Hoopoe
