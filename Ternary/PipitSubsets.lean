import Ternary.PipitFunding

/-! Sums over subsets of a list of named coordinates. -/
namespace Ternary.Pipit
open Lower Chart FiberPair Junco Tilia Oriole
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K E H : Ax} {L A B : Fam} {M N : Cargo} {i : Nat} {x y t : W} {b : Crate}

def parts : Ax → List Ax
  | [] => [[]]
  | i::I => parts I ++ (parts I).map (i :: ·)

theorem part_sub (h : E ∈ parts I) : E.Sublist I := by
  induction I generalizing E with
  | nil => simp [parts] at h;subst E;exact .slnil
  | cons i I ih =>
    rcases List.mem_append.mp h with u|u
    · exact .cons _ (ih u)
    obtain ⟨A,p,rfl⟩ := List.mem_map.mp u
    exact .cons_cons _ (ih p)

theorem in_parts (I : Ax) : I ∈ parts I := by
  induction I with
  | nil => simp [parts]
  | cons i I ih => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))

theorem parts_cons (i : Nat) (I : Ax) (f : Ax → Nat) :
    total (parts (i::I)) f = total (parts I) f + total (parts I) (fun E => f (i::E)) := by
  simp [parts,total,List.map_map,Function.comp_def]

theorem parts_append (J K : Ax) (f : Ax → Nat) :
    total (parts (J++K)) f =
      total (parts J) (fun E => total (parts K) fun H => f (E++H)) := by
  induction J generalizing f with
  | nil => simp [parts,total_cons]
  | cons i J ih =>
    rw [List.cons_append,parts_cons,parts_cons i J,ih,ih];rfl

theorem total_swap {α β : Type} (S : List α) (T : List β) (f : α → β → Nat) :
    total S (fun x => total T (f x)) =
    total T (fun y => total S fun x => f x y) := by
  induction S with
  | nil => simp [total_const]
  | cons a S ih => simp only [total_cons,ih,total_plus]

theorem term {α : Type} {S : List α} {x : α} (hx : x ∈ S) (f : α → Nat) :
    f x ≤ total S f := by
  obtain ⟨K,p⟩ := (List.singleton_sublist.mpr hx).exists_perm_append
  rw [total_perm p,List.singleton_append,total_cons];omega

theorem parts_empty (I : Ax) (v : Nat) :
    total (parts I) (fun E => if E=[] then v else 0) = v := by
  induction I with
  | nil => simp [parts]
  | cons i I ih =>
    rw [parts_cons]
    simpa [total_const] using ih

theorem parts_front (I : Ax) (f : Ax → Nat) :
    total (parts I) f = f [] + total (parts I) (fun E => if E=[] then 0 else f E) := by
  rw [←parts_empty I (f []),←total_plus]
  apply total_eq
  intro E _;split <;> simp_all

end Ternary.Pipit
