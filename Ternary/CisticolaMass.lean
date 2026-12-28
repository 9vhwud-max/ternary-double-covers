import Ternary.CisticolaCut

/-! Conservation of the number of surviving occurrences. -/
namespace Ternary.Cisticola
open Lower Chart
set_option maxHeartbeats 2790000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {I J : Type} {X Y : Path I} {i : I} {u : Cut} {f : I → Fin d}
theorem multiply (x : I → Side) (X : Path I) (i : I) (u : Cut) :
    unit (Rosella.Test ((i,u)::X) x)=shows u (x i)*unit (Rosella.Test X x) := by
  rw [first_test]
  have r : shows u (x i)=0 ∨ shows u (x i)=1 := by unfold shows;omega
  rcases r with e|e <;> simp [e,unit]

theorem mass_cut (L : List (Box (d+1))) (i : Fin (d+1)) (u : Cut) (X : Path (Fin d)) :
    mass id L ((i,u)::relabel (old i) X) = mass id (takeCut L i u) X := by
  unfold mass
  rw [take_price]
  apply congrArg (total L)
  funext b
  rw [multiply,reindex]
  have t : (read id b) ∘ old i=read id (shrink b i) := by
    funext j;exact (old_box _ _ _).symm
  rw [t];rfl

theorem mass_empty (A : List (Box d)) : mass id A []=A.length := by
  simp [mass,Rosella.Test,unit,total_const]

theorem mass_perm (f : I → Fin d) (A : List (Box d)) (r : X.Perm Y) :
    mass f A X=mass f A Y := by
  unfold mass
  apply congrArg (total A)
  funext b
  simp only [Rosella.Test,r.mem_iff]

theorem mass_sum (f : I → Fin d) (A : List (Box d)) (X : Path I) (i : I) :
    Greylag.four (fun u => mass f A ((i,u)::X))=2*mass f A X := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    have z (u : Cut) : mass f (b::A) ((i,u)::X) =
        unit (Rosella.Test X (read f b))*shows u (read f b i) + mass f A ((i,u)::X) := by
      simp only [mass,total_cons,multiply,Nat.mul_comm]
    simp only [z,four_add,four_mul,edge_card,ih]
    simp [mass,total_cons,Nat.mul_add,Nat.mul_comm]

theorem visible (m : Live (At (family f A) X)) : 0<mass f A X := by
  obtain ⟨x,⟨b,hb,rfl⟩,t⟩ := m
  induction A with
  | nil => contradiction
  | cons c A ih =>
    unfold mass
    rw [total_cons]
    rcases List.mem_cons.mp hb with rfl|y
    · rw [yes t];omega
    have := ih y
    unfold mass at this;omega

end Ternary.Cisticola
