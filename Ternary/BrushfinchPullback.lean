import Ternary.SpurfowlVacant

/-! A common restriction transfers arbitrary masks and preserves the symmetric difference obstruction. -/
namespace Ternary.Brushfinch
open Lower Chart
set_option maxHeartbeats 4920000
set_option maxRecDepth 4926

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch
open Jackalhawk
open Crestedhawk
open Yellowcrown
variable {i : Fin (d+1)} {l m n r : Box (d+1)}

open Tuftbill
variable {w : Side} {f : Box d}
open Leaflove
open Halfcollar
open Rivertern
open Blackbun
open Yellowfront
open Oriolefinch
open Woodshrike
variable {j o : Fin 3} {N : List (Box d)}
open Malimbe
variable {D : Nat} {F : Box d → Box D}

/-- Restricting arbitrary masks gives the same restricted hits as the ordinary entries. -/
def Pullback (L : List (Box d)) (F : Box d → Box D) :=
  ∀ Y : List (Box D), ∃ X : List (Box d), X.length≤Y.length ∧ ∀ p,
    (tally X p=0 ∧ ∀ a∈L, hit a p=0) ∨
    (∃ q, tally X p=tally Y q ∧ ∀ a∈L, hit a p=hit (F a) q)

theorem before {u v : Box D} {V : List (Box D)} (e : (L.map F).Perm (u::v::V)) :
    ∃ a b R, L.Perm (a::b::R) ∧ F a=u ∧ F b=v := by
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp (e.mem_iff.mpr (.head _))
  have t := List.perm_cons_erase m
  have k : (List.map F (L.erase a)).Perm (v::V) :=
    List.Perm.cons_inv (((t.map F).symm.trans e))
  obtain ⟨b,g,rfl⟩ := List.mem_map.mp (k.mem_iff.mpr (.head _))
  exact ⟨a,b,_,t.trans ((List.perm_cons_erase g).cons a),rfl,rfl⟩

theorem Pullback.solid (u : Pullback L F) (z : Solid L) : Solid (L.map F) := by
  intro l m B e Y g
  obtain ⟨a,b,R,w,rfl,rfl⟩ := before e
  obtain ⟨X,v,r⟩ := u Y
  have i : a∈L := w.mem_iff.mpr (.head _)
  have j : b∈L := w.mem_iff.mpr (.tail _ (.head _))
  apply Nat.le_trans _ v
  apply z a b R w X
  intro p
  rcases r p with ⟨f,h⟩|⟨q,f,h⟩
  · rw [f,h a i,h b j]
  rw [f,h a i,h b j,g]

theorem mapped (L : List (Box d)) (F : Box d → Box D) (p : Point d) (q : Point D)
    (h : ∀ a∈L, hit a p=hit (F a) q) : tally L p=tally (L.map F) q := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change hit a p+tally L p=hit (F a) q+tally (L.map F) q
    rw [h a (.head _),ih (fun b g => h b (.tail _ g))]

theorem Pullback.pay (u : Pullback L F) (e : Pay (L.map F) k) : Pay L k := by
  obtain ⟨Y,w,f⟩ := e
  obtain ⟨X,t,r⟩ := u Y
  refine ⟨X,Nat.le_trans t w,fun p => ?_⟩
  rcases r p with ⟨g,h⟩|⟨q,g,h⟩
  · have z : tally L p=0 := by change total L (fun a => hit a p)=0;rw [Sittella.sum_eq h,total_const,Nat.zero_mul]
    rw [z,g,Nat.mul_zero]
  rw [g,f,mapped L F p q h]

end Ternary.Brushfinch
