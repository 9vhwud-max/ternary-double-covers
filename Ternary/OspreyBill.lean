import Ternary.OspreyOrder

/-! Two units at every noncentral direction rule out the final depth-22 row. -/
namespace Ternary.Osprey
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding gap
open Myrtle hiding premium
open Hazel Ibis Harrier Petrel

variable {A : List (Box 6)} {B : List (Box 5)} {s r i j k l : Fin 6} {o : Fin 6 → Z}
variable {v w : Z}

open Dipper
open Wagtail hiding packet

theorem clash (H : Arms A s r o) (D : Layout A i j k l r s)
    (x : Xij A k l=4) (E : Ends A i (o i) v w)
    (m : edge A i k l v=0)
    (e : edge A i k r v=4 ∧ edge A i k s v=0 ∧ edge A i l r v=0 ∧ edge A i l s v=4) :
    False := by
  obtain ⟨f,g,h,t⟩ := D.fresh H
  obtain ⟨ku,kw⟩ := after_four f E.vu E.wu E.vw e.1
  obtain ⟨lu,lw⟩ := after_four t E.vu E.wu E.vw e.2.2.2
  obtain ⟨a,c,x',y,z,F⟩ := picture H D (o i)
  rw [ite_eq_left rfl,stop g e.2.1 _,stop h e.2.2.1 _] at F
  obtain ⟨pu,kr,ls,_⟩ := read_seven F (restrict_double H.double i _) (H.free_cut D.is' _).1
    E.pin E.seven ku lu
  have p := H.fixed ⟨D.ik,D.il,D.kl⟩ D.left
  rw [x,perm3 _ E.vu E.wu E.vw,m,pu] at p
  have pw : edge A i k l w=4 := by omega
  have q := H.fixed ⟨D.ir,D.is',D.rs⟩ D.right
  rw [H.stem] at q
  obtain ⟨a',c',x'',y',z',G⟩ := picture H D w
  rw [ite_eq_right E.wu,pw,stop g e.2.1 w,stop h e.2.2.1 w] at G
  exact read_twelve G (restrict_double H.double i w) (H.free_cut D.is' w).1 E.right E.twelve
    E.clear (Nat.le_trans (sum3ge _ w) (Nat.le_of_eq q)) (by omega) (by omega)

theorem paired (H : Arms A s r o) (ir : i≠r) (is' : i≠s) :
    2≤lineSum A gap i := by
  obtain ⟨j,k,l,D,x,y⟩ := H.layout ir is'
  apply Nat.le_of_not_lt; intro g
  obtain ⟨v,w,E⟩ := force_order H D x (by omega)
  obtain ⟨p,_,e|e⟩ := before_eight H D E
  · exact clash H D y E p e
  have m : edge A i l k v=0 := by rw [edge_symm]; exact p
  exact clash H D.second ((Xij_symm A l k).trans y) E m ⟨e.2.2.1,e.2.2.2,e.1,e.2.1⟩

theorem stem (H : Arms A s r o) : 2≤lineSum A gap r := by
  have p := H.lines_sum (show 0<Xij A r s by rw [H.stem]; decide)
  rw [H.rest r H.rs,H.stem] at p
  have t := balance H r
  rw [scale,ite_eq_left rfl,ite_eq_right H.rs] at t
  have x := H.free_cut H.rs 0; have y := H.free_cut H.rs 1; have z := H.free_cut H.rs 2
  simp only [row2,lineSum,sum3] at p t ⊢
  dsimp only at x y z
  have := Merlin.three_lines (restrict_double H.double r 0) x.1 (by omega)
  have := Merlin.three_lines (restrict_double H.double r 1) y.1 (by omega)
  have := Merlin.three_lines (restrict_double H.double r 2) z.1 (by omega)
  omega

theorem floor_ten (H : Peak A s o) : 10≤sumI (lineSum A gap) := by
  obtain ⟨r,P⟩ := H.arms (positive H)
  have p (i : Fin 6) : 2≤lineSum A gap i+2*(if i=s then 1 else 0) := by
    by_cases a : i=s
    · rw [ite_eq_left a]; omega
    rw [ite_eq_right a,Nat.mul_zero,Nat.add_zero]
    by_cases e : i=r
    · subst i; exact stem P
    exact paired P e a
  have h := sumI_mono p
  rw [p_one,sumI_add,sumI_mul,sumI_delta] at h; omega

theorem twenty_two (h : Double A) (a : C A 0=0) (b : C A 1=3)
    (c : C A 2=11) (t : C A 3=20) : 22≤C A 4 := by
  obtain ⟨s,u,v⟩ := star h a b
  obtain ⟨o,H⟩ := getHub h a b u v
  have F : Peak A s o := ⟨H,c,t⟩
  have := floor_ten F
  have := credit_sum F
  have := mod32 h
  omega

theorem depth (h : Double A) : Skylark.W A+23≤10*A.length := by
  have x := Dipper.depth h
  by_cases e : Skylark.W A+22=10*A.length
  · obtain ⟨a,b,c,t,z⟩ := (Merlin.last h).mp e
    have := twenty_two h a b c t; omega
  omega

end Ternary.Osprey
