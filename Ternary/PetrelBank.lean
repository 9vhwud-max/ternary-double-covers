import Ternary.PetrelWeak

/-! Keep the edge between line centres in reserve instead of charging it to a blank. -/
namespace Ternary.Petrel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {s r i j k : Fin d} {v w : Z}

open Ibis

variable {A : List (Box 6)} {B : List (Box 5)}
variable {u₀ r₀ s₀ : Fin 6}


theorem two_bank (h : Double L) (rs : r≠s) (hr : 0<Xi L r) (hs : 0<Xi L s) :
    sumI (fun i => sumI (tax L i)) + Xij L r s ≤ C L 2 := by
  let p i j := (if i=r then 1 else 0) * (Xij L r s*(if j=s then 1 else 0))
  let G i j := tax L i j+p i j
  have e (i j) : G i j+G j i ≤ Xij L i j := by
    unfold G p
    by_cases x : i=r ∧ j=s
    · rcases x with ⟨rfl,rfl⟩
      simp [tax,rs,rs.symm,Nat.ne_of_gt hr,Nat.ne_of_gt hs]
    by_cases y : j=r ∧ i=s
    · rcases y with ⟨rfl,rfl⟩
      simp [tax,rs,rs.symm,Nat.ne_of_gt hr,Nat.ne_of_gt hs,Xij_symm L i j]
    have := tax_pair h i j
    have off (a b : Fin d) (ne : ¬(a=r ∧ b=s)) :
        (if a=r then 1 else 0) * (Xij L r s*(if b=s then 1 else 0))=0 := by
      by_cases t : a=r
      · simp [show b≠s from fun q => ne ⟨t,q⟩]
      simp [t]
    rw [off i j x,off j i y,Nat.add_zero,Nat.add_zero]
    exact this
  have a := (fund L (fun i => sumI (G i)) G (fun _ => Nat.le_refl _) e).1
  simp only [G,p,sumI_add,sumI_mul,sumI_delta,Nat.mul_one] at a
  have z (x : Nat) : sumI (fun i => (if i=r then 1 else 0)*x)=x := by
    simp only [Nat.mul_comm _ x,sumI_mul,sumI_delta,Nat.mul_one]
  rw [z] at a; exact a

theorem pay_row (h : Double L) (a : C L 0=0) (b : C L 1=5)
    (z : Xi L i=0) : 2≤sumI (tax L i) := by
  have := tax_row h z; omega

structure Twin (A : List (Box 6)) (r s : Fin 6) : Prop where
  double : Double A
  a : C A 0=0
  b : C A 1=5
  c : C A 2=10
  rs : r≠s
  two : Xi A r=2
  three : Xi A s=3
  blank : ∀ i, i≠r → i≠s → Xi A i=0

end Ternary.Petrel
