import Ternary.EgretLight

/-! Name the two centres and two pairs of other axes, without a global permutation. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
structure Frame (r s i j a b : Fin 6) : Prop where
  rs : r≠s
  ri : r≠i
  rj : r≠j
  ra : r≠a
  rb : r≠b
  si : s≠i
  sj : s≠j
  sa : s≠a
  sb : s≠b
  ij : i≠j
  ia : i≠a
  ib : i≠b
  ja : j≠a
  jb : j≠b
  ab : a≠b
  all : ∀ t, t=r ∨ t=s ∨ t=i ∨ t=j ∨ t=a ∨ t=b

theorem complete (rs : r≠s) (ri : r≠i) (si : s≠i) (rj : r≠j)
    (sj : s≠j) (ij : i≠j) : ∃ a b, Frame r s i j a b := by
  have extra (x y z u v : Fin 6) : ∃ t : Fin 6, x≠t ∧ y≠t ∧ z≠t ∧ u≠t ∧ v≠t := by
    apply Classical.byContradiction; intro n
    have row (t : Fin 6) : 1 ≤ (if t=x then 1 else 0)+(if t=y then 1 else 0)+
        (if t=z then 1 else 0)+(if t=u then 1 else 0)+(if t=v then 1 else 0) := by
      have : ¬(x≠t ∧ y≠t ∧ z≠t ∧ u≠t ∧ v≠t) := fun h => n ⟨t,h⟩
      grind
    have p := sumI_mono row
    simp only [sumI_add,sumOne,sumI_delta] at p
    omega
  obtain ⟨a,ra,sa,ia,ja,_⟩ := extra r s i j j
  obtain ⟨b,rb,sb,ib,jb,ab⟩ := extra r s i j a
  refine ⟨a,b,rs,ri,rj,ra,rb,si,sj,sa,sb,ij,ia,ib,ja,jb,ab,?_⟩
  have row (t : Fin 6) : (if t=r then 1 else 0)+(if t=s then 1 else 0)+
      (if t=i then 1 else 0)+(if t=j then 1 else 0)+(if t=a then 1 else 0)+
      (if t=b then 1 else 0) ≤ 1 := by grind
  intro t
  have g := each_eq row (by simp only [sumI_add,sumI_delta,sumOne]; decide) t
  grind

theorem Frame.sum (f : Frame r s i j a b) (g : Fin 6 → Nat) :
    sumI g = g r+g s+g i+g j+g a+g b := by
  have h (x) : g x =
      g r*(if x=r then 1 else 0)+
      g s*(if x=s then 1 else 0)+
      g i*(if x=i then 1 else 0)+
      g j*(if x=j then 1 else 0)+
      g a*(if x=a then 1 else 0)+
      g b*(if x=b then 1 else 0) := by
    rcases f.all x with e|e|e|e|e|e <;> subst x <;>
      simp [f.rs,f.ri,f.rj,f.ra,f.rb,f.si,f.sj,f.sa,f.sb,f.ij,f.ia,f.ib,f.ja,f.jb,f.ab,f.rs.symm,f.ri.symm,f.rj.symm,f.ra.symm,f.rb.symm,f.si.symm,f.sj.symm,f.sa.symm,f.sb.symm,f.ij.symm,f.ia.symm,f.ib.symm,f.ja.symm,f.jb.symm,f.ab.symm]
  calc
    _ = _ := congrArg sumI (funext h)
    _ = _ := by simp only [sumI_add,sumI_mul,sumI_delta,Nat.mul_one]

theorem Frame.ijFlip (f : Frame r s i j a b) : Frame r s j i a b := by
  obtain ⟨rs,ri,rj,ra,rb,si,sj,sa,sb,ij,ia,ib,ja,jb,ab,all⟩ := f
  refine ⟨rs,rj,ri,ra,rb,sj,si,sa,sb,ij.symm,ja,jb,ia,ib,ab,?_⟩
  intro t; have := all t; grind
theorem Frame.abFlip (f : Frame r s i j a b) : Frame r s i j b a := by
  obtain ⟨rs,ri,rj,ra,rb,si,sj,sa,sb,ij,ia,ib,ja,jb,ab,all⟩ := f
  refine ⟨rs,ri,rj,rb,ra,si,sj,sb,sa,ij,ib,ia,jb,ja,ab.symm,?_⟩
  intro t; have := all t; grind
theorem Frame.swap (f : Frame r s i j a b) : Frame r s a b i j := by
  obtain ⟨rs,ri,rj,ra,rb,si,sj,sa,sb,ij,ia,ib,ja,jb,ab,all⟩ := f
  refine ⟨rs,ra,rb,ri,rj,sa,sb,si,sj,ab,ia.symm,ja.symm,ib.symm,jb.symm,ij,?_⟩
  intro t; have := all t; grind

end Ternary.Egret
