import Ternary.HarrierCore

/-! The point letter and the two outer letters at any old coordinate. -/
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
open Myrtle
variable {n : Nat} {A : List (Box (n+1))} {r t u' : Fin (n+1)} {p q : Fin n}


theorem Core.blank (H : Core L) (i : Fin d) : Xi L i=0 := by
  have u := sumI_ge (Xi L) i
  rw [sum_Xi,H.b] at u; omega

theorem Core.single (H : Core L) (mn : Xij L i j=4) (k : Fin d) (kj : k≠j)
    (v : Z) : Y L i k v=0 := by
  by_cases e : i=k
  · subst k; exact y_self L i v
  obtain ⟨t,_,_,rest⟩ := H.mate i
  have tj : t=j := by
    by_cases h : t=j
    · exact h
    have := rest j (Ne.symm h); omega
  subst t
  have := Y_cap L i k e v; rw [H.blank,rest k kj] at this
  omega

theorem Core.only (H : Core L) (mn : Xij L i j=4) (v : Z) :
    first L i v=Y L i j v := by
  have e (k) : Y L i k v=Y L i j v*(if k=j then 1 else 0) := by
    by_cases h : k=j
    · simp [h]
    simp [h,H.single mn k h v]
  unfold first
  rw [funext e,sumI_mul,sumI_delta,Nat.mul_one]

theorem Core.letters (H : Core L) (i : Fin d) (v : Z) :
    (sources L i v=0 ∧ first L i v=3) ∨ (sources L i v=2 ∧ first L i v=2) := by
  obtain ⟨j,ij,mn,_⟩ := H.mate i
  have r := source_sum L i
  rw [H.a,H.blank] at r
  have s : sum3 (first L i)=8 := by
    have eq : first L i = Y L i j := funext (H.only mn)
    rw [eq,Y_sum _ _ _ ij,H.blank,mn]
  have cut (w : Z) : (sources L i w=0 ∧ first L i w=3) ∨
      sources L i w=2 := by
    have t := sum3ge (sources L i) w
    have k := child_cost H.double i w
    have p := Y_cap L i j ij w
    rw [H.blank,mn,← H.only mn] at p
    by_cases z : sources L i w=0
    · have := zero_odd H.double z; omega
    omega
  obtain ⟨w,z,wv,zv,nz⟩ := other v
  rw [perm3 _ wv zv nz] at r s
  have := cut v; have := cut w; have := cut z
  omega

theorem src (A : List (Box (n+1))) (r : Fin (n+1)) (v : Z) :
    sources A r v = C (restrictList A r v) 0 := by
  unfold sources C
  rw [restrict_total]
  apply same; intro b _
  rw [pairs_shrink b r]
  unfold wide touch
  grind

theorem Core.cut (H : Core A) (r : Fin (n+1)) (v : Z) :
    let B := restrictList A r v
    (C B 0=0 ∧ C B 1=3) ∨ (C B 0=2 ∧ C B 1=2) := by
  have h := H.letters r v
  rw [src,show first A r v=C (restrictList A r v) 1 from sumY A r v] at h
  exact h

end Ternary.Harrier
