import Ternary.DipperFees

/-! Twenty-seven or twenty-eight across the three letters. All slack is on the stem. -/
namespace Ternary.Dipper
open Lower Chart
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding gap
open Myrtle hiding premium
open Hazel Ibis Harrier Petrel

variable {A : List (Box 6)} {B : List (Box 5)} {s r i j k l : Fin 6} {o : Fin 6 → Z}
variable {v w : Z}

def scale (r s i : Fin 6) :=
  27+(if i=r then 1 else 0)+(if i=s then 1 else 0)

theorem Peak.budget (H : Peak A s o) (E : C A 4=18) (i : Fin 6) : lineSum A gap i≤1 := by
  have t : sumI (lineSum A gap)=1 := (H.sums E).2.1
  exact Nat.le_trans (sumI_ge _ _) (Nat.le_of_eq t)

theorem Arms.bill (H : Arms A s r o) (E : C A 4=18) (i : Fin 6) : scale r s i≤row2 A i := by
  have p := H.stem
  have g := H.budget E i
  by_cases ir : i=r
  · subst i; rw [scale,ite_eq_left rfl,ite_eq_right H.rs]
    have := H.row_fee H.rs (show 0<Xij A r s by omega); omega
  by_cases is' : i=s
  · subst i
    obtain ⟨u,ur,us,_⟩ := outside r s r s
    obtain ⟨j,k,l,D,x,y⟩ := H.layout ur us
    have t := D.rotate.flip.round H
    rw [x,y] at t
    rw [scale,ite_eq_left rfl,ite_eq_right ir]
    have := H.upper; omega
  obtain ⟨j,k,l,D,x,y⟩ := H.layout ir is'
  have t := D.round H
  rw [y,p] at t
  have := H.row_fee is' D.cut
  simp only [scale,ite_eq_right ir,ite_eq_right is']; omega

theorem Arms.tight (H : Arms A s r o) (E : C A 4=18) (i : Fin 6) : row2 A i=scale r s i := by
  have t : sumI (row2 A)=164 := (H.sums E).2.2
  have q : sumI (scale r s)=164 := by
    unfold scale; rw [sumI_add,sumI_add,sumI_delta,sumI_delta,Wagtail.p_one]
  exact (each_eq (H.bill E) (by omega) i).symm

theorem Arms.no_gap (H : Arms A s r o) (E : C A 4=18) (ir : i≠r) : lineSum A gap i=0 := by
  have f := H.row_fee H.rs (show 0<Xij A r s by rw [H.stem]; decide)
  rw [H.tight E,H.stem,scale,ite_eq_left rfl,ite_eq_right H.rs] at f
  have g := sum_two_le (lineSum A gap) ir
  have t : sumI (lineSum A gap)=1 := (H.sums E).2.1
  omega

theorem Arms.cuts (H : Arms A s r o) (E : C A 4=18) (ir : i≠r) (is' : i≠s) (v : Z) :
    let B := restrictList A i v
    C B 0=0 ∧ ((C B 1=3 ∧ C B 2=10) ∨ (C B 1=5 ∧ C B 2=7)) := by
  obtain ⟨j,_,_,_,x,_⟩ := H.pair _ ir is'
  have b := H.lines_sum (show 0<Xij A i j by omega)
  rw [x,H.rest i is'] at b
  have t := H.tight E i; rw [scale,ite_eq_right ir,ite_eq_right is'] at t
  have g := H.no_gap E ir
  obtain ⟨w,z,m,n,p⟩ := other v
  unfold row2 at t; unfold lineSum at t b g
  rw [perm3 _ m n p] at t b g
  have q := H.free_cut is' v
  have y := H.free_cut is' w
  have u := H.free_cut is' z
  dsimp only at q y u b t ⊢
  omega

end Ternary.Dipper
