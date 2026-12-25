import Ternary.OuzelSplit

/-! A test for old parity on all partial assignments. -/
namespace Ternary.Ouzel
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit Rail

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

def Clean (L : List (Box d)) (F : Box d → Nat) : Prop :=
  ∀ t : Trace d, (t.map Prod.fst).Nodup →
    total L (fun b => F b*footprint b t)%2=0

theorem Dimer.clean (H : Dimer L F i j) (ij : i≠j)
    (s : ∀ b ∈ L, F b≠0 → pairs b=wide b i+wide b j) : Clean L F := by
  intro t a
  have r : total L (fun b => F b*footprint b t) =
      total L (fun b => F b*tailHits b i j t * gate b i (probe t i) * gate b j (probe t j)) := by
    apply same; intro b hb
    by_cases e : F b=0
    · simp [e]
    rw [(within_pair ij (s b hb e)).fact ij t a]; simp only [Nat.mul_assoc]
  rw [r]
  exact (H.trace t).two _ _

theorem Clean.add (H : Clean L F) (K : Clean L G) :
    Clean L (fun b => F b+G b) := by
  intro t a; simp only [Nat.add_mul,total_plus]
  have := H t a; have := K t a; omega

theorem Clean.cast (H : Clean L F) (e : ∀ b ∈ L, F b=G b) : Clean L G := by
  intro t a
  have p : total L (fun b => F b*footprint b t)=total L (fun b => G b*footprint b t) := by
    apply same; intro b hb; rw [e b hb]
  rw [←p]; exact H t a

def prior (b : Box d) := if pairs b≤2 then 1 else 0

theorem Clean.old (H : Clean L prior) : Early L := by
  constructor
  · intro i j k a v w u
    let t : Trace d := [(i,v),(j,w),(k,u)]
    have p : cells L (low3 i j k) i j k v w u =
        total L (fun b => prior b*footprint b t) := by
      apply same; intro b _
      simp only [tap,t,prior,footprint,spanSum,prodHits,low3,planar,width,Nat.zero_add,Nat.one_mul]
      grind
    rw [p]; apply H
    simp [t,a.1,a.2.1,a.2.2]
  · intro i j k l a v w u x
    let t : Trace d := [(i,v),(j,w),(k,u),(l,x)]
    have p : hit4 L (low4 i j k l) i j k l v w u x =
        total L (fun b => prior b*footprint b t) := by
      apply same; intro b _
      simp only [tap,t,prior,footprint,spanSum,prodHits,low4,planar4,width,Nat.zero_add,Nat.one_mul]
      rw [Nat.mul_right_comm _ (touch b l x), Nat.mul_right_comm _ (touch b l x),
        Nat.mul_right_comm _ (touch b l x)]
      grind
    rw [p]; apply H
    simp [t,a.ij,a.ik,a.il,a.jk,a.jl,a.kl]

end Ternary.Ouzel
