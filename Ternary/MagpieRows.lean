import Ternary.MagpieSupply

/-! Factor the total ordered charges at a vertex into products of degrees. -/
namespace Ternary.Magpie
open Lower Chart
set_option maxHeartbeats 930000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}

open Wagtail

def degree (L : List (Box d)) (w : Nat → Nat) (i : Fin d) :=
  sumI fun j => w (Xij L i j)

def mass (L : List (Box d)) (w : Nat → Nat) := sumI (degree L w)

def slice (F : Fin d → Fin d → Fin d → Nat) (i : Fin d) := sumI fun j => sumI (F i j)

theorem sumI_right' (g : Fin d → Nat) (t : Nat) : sumI (fun j => g j*t)=sumI g*t := by
  simp only [Nat.mul_comm _ t,sumI_mul]

theorem due_all (L : List (Box d)) (i : Fin d) :
    slice (due L) i + 2*degree L four i =
      degree L two i*degree L heavy i + 2*degree L unit i*degree L four i +
      2*degree L tri i*degree L high i + 2*degree L four i*degree L high i := by
  let P := Xij L i
  have k (j k : Fin d) :
      due L i j k+2*four (P j)*(if k=j then 1 else 0)=charge (P j) (P k) := by
    by_cases e : k=j
    · subst k; rw [(diagonal (P j)).1]; simp [due]
    by_cases g : i=j
    · subst j; simp [P,due,Xij,(charge_zero _).2.1,e]
    by_cases f : i=k
    · subst k; simp [P,due,Xij,(charge_zero _).1,g]
    rw [due,ite_eq_left ⟨g,f,Ne.symm e⟩,ite_eq_right e,Nat.mul_zero,Nat.add_zero]
  have r := congrArg (fun f => sumI (fun j => sumI (f j))) (funext (fun j => funext (k j)))
  dsimp only at r
  simp only [charge,sumI_add,sumI_mul,sumI_delta,Nat.mul_one] at r
  simp only [sumI_right',sumI_mul] at r
  exact r

theorem credit_all (L : List (Box d)) (i : Fin d) :
    slice (credit L) i=degree L unit i*degree L two i := by
  have t (j k : Fin d) : credit L i j k=offset (Xij L i j) (Xij L i k) := by
    by_cases e : j=k
    · subst k; rw [(diagonal _).2]; simp [credit]
    by_cases g : i=j
    · subst j; simp [credit,Xij,(charge_zero _).2.2.2]
    by_cases f : i=k
    · subst k; simp [credit,Xij,(charge_zero _).2.2.1]
    rw [credit,ite_eq_left ⟨g,f,e⟩]
  have x (j) : credit L i j=(fun k => offset (Xij L i j) (Xij L i k)) := funext (t j)
  simp only [slice,x,offset,sumI_mul,sumI_right',degree]

end Ternary.Magpie
