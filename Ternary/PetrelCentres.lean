import Ternary.PetrelReverse

/-! At the two line centres the three cuts have a single common parameter. -/
namespace Ternary.Petrel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {s r i j k : Fin d} {v w : Z}


theorem Fork.cell (F : Fork L r s) (i : Fin d) (v : Z) :
    sources L i v≤Xi L i ∧ (sources L i v + 2*first L i v)%4=2 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [Harrier.src,show first L i v=C (restrictList L i v) 1 from sumY L i v]
    have a := one_cut L i v; rw [F.a,Nat.zero_add] at a
    exact ⟨a,low_mod (restrict_double F.double i v)⟩

theorem Fork.upper (F : Fork L r s) :
    (∀ v, sources L s v=2 ∧ first L s v%2=0) ∧ sum3 (first L s)=2 := by
  have q (v) : sources L s v≤2 :=
    by have := F.cell s v; have := F.three; omega
  have e (v) : first L s v=Y L s r v := by
    unfold first
    have h (j) (jr : j≠r) (js : j≠s) : Y L s j v=0 := by
      have p := Y_cap L s j js.symm v
      rw [F.blank j jr js,Xij_symm L s j,(F.classes (F.blank j jr js)).1] at p
      omega
    rw [two_terms F.rs h,y_self,Nat.add_zero]
  constructor
  · intro v
    obtain ⟨x,y,a,b,c⟩ := other v
    have z := source_sum L s; rw [perm3 _ a b c,F.a,F.three] at z
    have := q x; have := q y; have := q v; have := F.cell s v
    omega
  rw [funext e,Y_sum _ _ _ F.rs.symm,Xij_symm L s r,F.zero,F.two]

def spoke (L : List (Box d)) (r : Fin d) := sumI (Xij L r)

theorem Fork.middle (F : Fork L r s) (v : Z) :
    (sources L r v=0 ∧ first L r v=spoke L r+Y L r s v) ∨
    (sources L r v=2 ∧ 2*first L r v=spoke L r+2*Y L r s v) := by
  let k := if sources L r v=0 then 1 else 2
  have y := F.cell r v; have b := F.two
  have p (i) : k*Y L r i v=Xij L r i+(if i=s then 1 else 0)*(k*Y L r s v) := by
    by_cases is' : i=s
    · simp [is',F.zero]
    by_cases ir : i=r
    · simp [ir,F.rs,y_self,Xij]
    have t := F.reverse (F.blank i ir is') v
    rw [Xij_symm L r i,ite_eq_right is',Nat.zero_mul,Nat.add_zero]
    unfold k; split <;> omega
  have g := congrArg sumI (funext p)
  have z (t : Nat) : sumI (fun i => (if i=s then 1 else 0)*t)=t := by
    simp only [Nat.mul_comm _ t,sumI_mul,sumI_delta,Nat.mul_one]
  rw [sumI_mul,sumI_add,z] at g
  change k*first L r v=spoke L r+k*Y L r s v at g
  unfold k at g; split at g <;> omega

theorem Fork.lower (F : Fork L r s) : ∃ v w u : Z, w≠v ∧ u≠v ∧ w≠u ∧
    sources L r v=0 ∧ sources L r w=2 ∧ sources L r u=2 ∧
    first L r v=3+2*first L r w ∧ first L r u=first L r w ∧
    first L r w%2=0 ∧ Y L r s w=0 ∧ Y L r s u=0 := by
  have p := source_sum L r
  rw [F.a,F.two] at p
  have z : ∃ v, sources L r v=0 := by
    have := F.middle 0; have := F.middle 1; have := F.middle 2
    rw [sum3] at p
    by_cases a : sources L r 0=0
    · exact ⟨0,a⟩
    by_cases b : sources L r 1=0
    · exact ⟨1,b⟩
    exact ⟨2,by omega⟩
  obtain ⟨v,hv⟩ := z
  obtain ⟨w,u,a,b,c⟩ := other v
  have q := Y_sum L r s F.rs
  rw [F.three,F.zero,perm3 _ a b c] at q
  rw [perm3 _ a b c] at p
  have odd := zero_odd F.double hv
  have nn := (child_cost F.double r v).2.2 hv s
  have := F.middle v; have := F.middle w; have := F.middle u
  have := F.cell r w
  refine ⟨v,w,u,a,b,c,hv,?_⟩
  omega

end Ternary.Petrel
