import Ternary.OuzelDimer

/-! One gate per queried or forgotten coordinate. -/
namespace Ternary.Ouzel
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit Rail

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

abbrev Trace (d : Nat) := List (Fin d × Z)

def tailHits (b : Box d) (i j : Fin d) : Trace d → Nat
  | [] => 1
  | (x,v)::t => if i=x ∨ j=x then tailHits b i j t
                  else tailHits b i j t*touch b x v

def probe (t : Trace d) (i : Fin d) :=
  match t.find? (fun p => p.1==i) with
  | none => none
  | some p => some p.2

theorem probe_cons (t : Trace d) (i l : Fin d) (v : Z) :
    probe ((l,v)::t) i = if i=l then some v else probe t i := by
  by_cases e : i=l
  · simp [e,probe,List.find?]
  · simp [probe,List.find?,e,show (l==i)=false from beq_eq_false_iff_ne.mpr (Ne.symm e)]

theorem probe_none (t : Trace d) (i : Fin d) (e : i∉t.map Prod.fst) : probe t i=none := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨x,v⟩
    simp only [List.map,List.mem_cons,not_or] at e
    rw [probe_cons,ite_eq_right e.1,ih e.2]

theorem Dimer.trace (H : Dimer L F i j) (t : Trace d) :
    Dimer L (fun b => F b*tailHits b i j t) i j := by
  induction t with
  | nil => simpa only [tailHits,Nat.mul_one] using H
  | cons p t ih =>
    rcases p with ⟨x,v⟩
    by_cases e : i=x ∨ j=x
    · simpa only [tailHits,ite_eq_left e] using ih
    have a : i≠x := fun r => e (.inl r)
    have b : j≠x := fun r => e (.inr r)
    simp only [tailHits,ite_eq_right e,←Nat.mul_assoc]
    exact ih.cut a b v

def lost (b : Box d) (i : Fin d) (q : Option Z) : Nat :=
  match q with
  | none => wide b i
  | some _ => 0

def pick (b : Box d) (i : Fin d) (q : Option Z) : Nat :=
  match q with
  | none => 1
  | some x => touch b i x

def gate (b : Box d) (i : Fin d) (q : Option Z) : Nat :=
  if lost b i q=0 then pick b i q else 0

theorem gate_even (L : List (Box d)) (F : Box d → Nat) (i : Fin d) (q : Option Z)
    (e : ∀ v, freqAt L F i v%2=0) :
    total L (fun b => F b*gate b i q)%2=0 := by
  cases q with
  | some v => exact e v
  | none =>
    have p : sum3 (freqAt L F i)+total L (fun b => F b*gate b i none)=2*total L F := by
      unfold freqAt
      rw [sum3tot,←total_plus,←total_scale]
      apply same; intro b _
      unfold sum3
      rw [←Nat.left_distrib,←Nat.left_distrib,←Nat.left_distrib]
      have z : touch b i 0+touch b i 1+touch b i 2=1+wide b i := side_mass (axis b i)
      rw [z]; rcases wide_bit b i with s|s <;> simp [gate,lost,pick,s,Nat.mul_comm]
    have := e 0; have := e 1; have := e 2
    unfold sum3 at p; omega

theorem Dimer.two (H : Dimer L F i j) (a c : Option Z) :
    total L (fun b => F b*gate b i a*gate b j c)%2=0 := by
  apply gate_even L (fun b => F b*gate b i a) j c
  intro w
  have z : freqAt L (fun b => F b*gate b i a) j w =
      total L (fun b => tap F j w b*gate b i a) := by
    apply same; intro b _; exact Nat.mul_right_comm (F b) _ _
  rw [z]
  apply gate_even L (tap F j w) i a
  intro v
  change face L F j i w v%2=0
  rw [face_flip]; exact H.even v w

end Ternary.Ouzel
