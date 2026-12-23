import Ternary.CedarRows

/-! The five-dimensional table as a pair of complete four-dimensional tables. -/
namespace Ternary.Cedar
open Lower Chart Joint Zinc Birch Support Xylem
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

abbrev Grid := P4 × P4

def grid (L : List (Box 5)) : Grid := (part5 L 4 false, part5 L 4 true)

def project (u : Grid) (i : Fin 5) : Grid :=
  match i.val with
  | 0 => ((l400 u.1,l400 u.2),(l401 u.1,l401 u.2))
  | 1 => ((l410 u.1,l410 u.2),(l411 u.1,l411 u.2))
  | 2 => ((l420 u.1,l420 u.2),(l421 u.1,l421 u.2))
  | 3 => ((l430 u.1,l430 u.2),(l431 u.1,l431 u.2))
  | _ => u

def widthOf (u : Grid) := mass4 (massRow u.1 u.2)

def surface (u : Grid) : Edges :=
  (u.1.1.1.2.2,u.1.1.2.1.2,u.1.2.1.1.2,u.2.1.1.1.2,u.1.1.2.2.1,u.1.2.1.2.1,u.2.1.1.2.1,u.1.2.2.1.1,u.2.1.2.1.1,u.2.2.1.1.1)

def singles5 (u : Grid) := (u.1.1.1.1.2,u.1.1.1.2.1,u.1.1.2.1.1,u.1.2.1.1.1,u.2.1.1.1.1)

def levels (u : Grid) :=
  (c40 u.1,c41 u.1+c40 u.2,c42 u.1+c41 u.2,c43 u.1+c42 u.2,c44 u.1+c43 u.2,c44 u.2)

variable {L : List (Box 5)}

theorem project_grid (L : List (Box 5)) (i : Fin 5) :
    project (grid L) i = (part5 L i false,part5 L i true) := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem singles_eq (L : List (Box 5)) :
    singles5 (grid L) = (Xi L 0,Xi L 1,Xi L 2,Xi L 3,Xi L 4) := by
  exact Prod.ext (freq_one L 0) (Prod.ext (freq_one L 1) (Prod.ext (freq_one L 2)
    (Prod.ext (freq_one L 3) (freq_one L 4))))

theorem surface_eq (L : List (Box 5)) : surface (grid L) = low L := by
  simp only [surface,grid,part5,low,edge,Joint.Xij,Joint.freq,Prod.mk.injEq,
    show (0 : Fin 5)≠1 by decide,
    show (0 : Fin 5)≠2 by decide,
    show (0 : Fin 5)≠3 by decide,
    show (0 : Fin 5)≠4 by decide,
    show (1 : Fin 5)≠2 by decide,
    show (1 : Fin 5)≠3 by decide,
    show (1 : Fin 5)≠4 by decide,
    show (2 : Fin 5)≠3 by decide,
    show (2 : Fin 5)≠4 by decide,
    show (3 : Fin 5)≠4 by decide,ite_false]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply congrArg (total L)
    funext x
    obtain ⟨a,b,c,d,e,_⟩ := x
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

private def full (L : List (Box 5)) : Grid :=
  ((((((Joint.freq L (false,false,false,false,false,())),(Joint.freq L (true,false,false,false,false,()))),
   ((Joint.freq L (false,true,false,false,false,())),(Joint.freq L (true,true,false,false,false,())))),
   (((Joint.freq L (false,false,true,false,false,())),(Joint.freq L (true,false,true,false,false,()))),
   ((Joint.freq L (false,true,true,false,false,())),(Joint.freq L (true,true,true,false,false,()))))),
   ((((Joint.freq L (false,false,false,true,false,())),(Joint.freq L (true,false,false,true,false,()))),
   ((Joint.freq L (false,true,false,true,false,())),(Joint.freq L (true,true,false,true,false,())))),
   (((Joint.freq L (false,false,true,true,false,())),(Joint.freq L (true,false,true,true,false,()))),
   ((Joint.freq L (false,true,true,true,false,())),(Joint.freq L (true,true,true,true,false,())))))),
   (((((Joint.freq L (false,false,false,false,true,())),(Joint.freq L (true,false,false,false,true,()))),
   ((Joint.freq L (false,true,false,false,true,())),(Joint.freq L (true,true,false,false,true,())))),
   (((Joint.freq L (false,false,true,false,true,())),(Joint.freq L (true,false,true,false,true,()))),
   ((Joint.freq L (false,true,true,false,true,())),(Joint.freq L (true,true,true,false,true,()))))),
   ((((Joint.freq L (false,false,false,true,true,())),(Joint.freq L (true,false,false,true,true,()))),
   ((Joint.freq L (false,true,false,true,true,())),(Joint.freq L (true,true,false,true,true,())))),
   (((Joint.freq L (false,false,true,true,true,())),(Joint.freq L (true,false,true,true,true,()))),
   ((Joint.freq L (false,true,true,true,true,())),(Joint.freq L (true,true,true,true,true,())))))))

theorem rank_grid (L : List (Box 5)) (w : Nat → Nat) :
    total L (fun b => w (pairs b)) =
    let u := grid L
    c40 u.1*w 0 + (c41 u.1 + c40 u.2)*w 1 + (c42 u.1 + c41 u.2)*w 2 +
    (c43 u.1 + c42 u.2)*w 3 + (c44 u.1 + c43 u.2)*w 4 + c44 u.2*w 5 := by
  rw [Joint.profile,show grid L = full L by rfl]
  simp [Joint.maskSum,Joint.pop,c40,c41,c42,c43,c44,full,Nat.add_mul]
  omega

theorem levels_eq (L : List (Box 5)) :
    levels (grid L) = (C L 0,C L 1,C L 2,C L 3,C L 4,C L 5) := by
  simp only [levels,Prod.mk.injEq,C]
  constructor
  · simpa using (rank_grid L (fun k => if k=0 then 1 else 0)).symm
  constructor
  · simpa using (rank_grid L (fun k => if k=1 then 1 else 0)).symm
  constructor
  · simpa using (rank_grid L (fun k => if k=2 then 1 else 0)).symm
  constructor
  · simpa using (rank_grid L (fun k => if k=3 then 1 else 0)).symm
  constructor
  · simpa using (rank_grid L (fun k => if k=4 then 1 else 0)).symm
  simpa using (rank_grid L (fun k => if k=5 then 1 else 0)).symm

structure Actual (u : Grid) : Prop where
  face : ∀ i, Present (project u i).1 (project u i).2
  size : mass4 u.1 + mass4 u.2 = 41

theorem actual (h : Double L) (e : Exceptional L) : Actual (grid L) := by
  constructor
  · intro i; rw [project_grid]; exact ⟨_,_,_,rows h e i⟩
  · have r := rank_grid L (fun _ => 1)
    simp only [total_const,Nat.one_mul,Nat.mul_one,e.1] at r
    unfold mass4
    omega

theorem sizes (h : Double L) (e : Exceptional L) (i : Fin 5) :
    widthOf (project (grid L) i) = Birch.size L i := by
  rw [project_grid]
  exact width L h e i

end Ternary.Cedar
