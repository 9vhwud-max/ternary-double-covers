import Ternary.CedarFrame

/-! Joint low and high data for the three actual children of a five-axis cut. -/
namespace Ternary.Cedar
open Lower Chart Joint Zinc Birch Support Xylem Wren
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

def add4 (a b : P4) : P4 := (add a.1 b.1, add a.2 b.2)
def minus4 (a b : P4) : P4 := (minus a.1 b.1, minus a.2 b.2)
def fits4 (a b : P4) := fits a.1 b.1 && fits a.2 b.2
def massRow (a b : P4) := add4 a (add4 b b)

theorem plus_size (a b : P4) : mass4 (add4 a b) = mass4 a + mass4 b := by
  simp only [mass4,c40,c41,c42,c43,c44,add4,add,shape]
  omega

theorem plus_comm (a b : P4) : add4 a b = add4 b a := by
  simp only [add4,add,shape,Nat.add_comm]

theorem plus_assoc (a b c : P4) : add4 (add4 a b) c = add4 a (add4 b c) := by
  simp only [add4,add,shape,Nat.add_assoc]

theorem cancel4 (a b : P4) : minus4 (add4 a b) a = b := by
  simp [minus4,add4,cancel]

theorem fits4_plus (a b : P4) : fits4 a (add4 a b) = true := by
  simp only [fits4,add4,fits_add,Bool.true_and]

def part5 (L : List (Box 5)) (i : Fin 5) (t : Bool) : P4 :=
  (((((Joint.freq L (Joint.insert i t (false,false,false,false,()))),(Joint.freq L (Joint.insert i t (true,false,false,false,())))),
   ((Joint.freq L (Joint.insert i t (false,true,false,false,()))),(Joint.freq L (Joint.insert i t (true,true,false,false,()))))),
   (((Joint.freq L (Joint.insert i t (false,false,true,false,()))),(Joint.freq L (Joint.insert i t (true,false,true,false,())))),
   ((Joint.freq L (Joint.insert i t (false,true,true,false,()))),(Joint.freq L (Joint.insert i t (true,true,true,false,())))))),
   ((((Joint.freq L (Joint.insert i t (false,false,false,true,()))),(Joint.freq L (Joint.insert i t (true,false,false,true,())))),
   ((Joint.freq L (Joint.insert i t (false,true,false,true,()))),(Joint.freq L (Joint.insert i t (true,true,false,true,()))))),
   (((Joint.freq L (Joint.insert i t (false,false,true,true,()))),(Joint.freq L (Joint.insert i t (true,false,true,true,())))),
   ((Joint.freq L (Joint.insert i t (false,true,true,true,()))),(Joint.freq L (Joint.insert i t (true,true,true,true,())))))))

structure Screen (x : P4) : Prop where
  floor : 22 ≤ mass4 x
  near : mass4 x = 22 → x ∈ Aster.tables
  fare : 46 ≤ 7*c40 x + 6*c41 x + 4*c42 x
  first : Xylem.units x = true
  good : scan x = true

theorem screen {A : List (Box 4)} (h : Double A) (m : 22 ≤ A.length) :
    Screen (table A) := by
  rw [← mass_table] at m
  refine ⟨m,fun e => Aster.upper h ((mass_table A).symm.trans e),?_,units_ok h,scan_ok h⟩
  have e := Yarrow.first_three h
  unfold C at e
  rw [rank_table A (fun k => if k=0 then 1 else 0),
    rank_table A (fun k => if k=1 then 1 else 0),
    rank_table A (fun k => if k=2 then 1 else 0)] at e
  simpa using e

structure Row (a b x y z : P4) : Prop where
  p : Screen x
  q : Screen y
  r : Screen z
  total : massRow a b = add4 (add4 x y) z
  px : fits4 x (add4 a b) = true
  py : fits4 y (add4 a b) = true
  pz : fits4 z (add4 a b) = true

def Present (a b : P4) : Prop := ∃ x y z, Row a b x y z

theorem rows {L : List (Box 5)} (h : Double L) (e : Exceptional L) (i : Fin 5) :
    Row (part5 L i false) (part5 L i true) (table (restrictList L i 0))
      (table (restrictList L i 1)) (table (restrictList L i 2)) := by
  have d (v) := screen (restrict_double h i v)
    (all_faces h e.2.1 e.2.2.1 (by have := e.2.2.2; omega) i v)
  have u (m : Word Bool 4) := Joint.together L i m
  simp only [sum3,Nat.two_mul] at u
  have g (v : Fin 3) :
      fits4 (table (restrictList L i v)) (add4 (part5 L i false) (part5 L i true)) = true := by
    simp only [fits4,Xylem.fits,part5,add4,add,shape,table,Bool.and_eq_true]
    repeat' first | exact decide_eq_true (Joint.cap L i _ v) | constructor
  refine ⟨d 0,d 1,d 2,?_,g _,g _,g _⟩
  simp only [massRow,part5,add4,add,shape,table,Prod.mk.injEq]
  exact ⟨⟨⟨⟨u _,u _⟩,⟨u _,u _⟩⟩,⟨⟨u _,u _⟩,⟨u _,u _⟩⟩⟩,⟨⟨⟨u _,u _⟩,⟨u _,u _⟩⟩,⟨⟨u _,u _⟩,⟨u _,u _⟩⟩⟩⟩

theorem width (L : List (Box 5)) (h : Double L) (e : Exceptional L) (i : Fin 5) :
    mass4 (massRow (part5 L i false) (part5 L i true)) = Birch.size L i := by
  rw [(rows h e i).total,plus_size,plus_size,mass_table,mass_table,mass_table]
  rfl

variable {a b x y z : P4}

theorem Row.flip (u : Row a b x y z) : Row a b y x z :=
  ⟨u.q,u.p,u.r,by rw [u.total,plus_comm x y],u.py,u.px,u.pz⟩

theorem Row.back (u : Row a b x y z) : Row a b x z y :=
  ⟨u.p,u.r,u.q,by rw [u.total,plus_assoc,plus_comm y z,← plus_assoc],u.px,u.pz,u.py⟩

theorem Row.weight (u : Row a b x y z) :
    mass4 (massRow a b) = mass4 x + mass4 y + mass4 z := by
  rw [u.total,plus_size,plus_size]

theorem Present.small (h : Present a b) (m : mass4 (massRow a b) ≤ 67) :
    ∃ x ∈ Aster.tables, ∃ y ∈ Aster.tables, ∃ z, Row a b x y z := by
  obtain ⟨x,y,z,u⟩ := h
  have e := u.weight
  have := u.p.floor
  have := u.q.floor
  have := u.r.floor
  by_cases t : mass4 x = 22
  · by_cases s : mass4 y = 22
    · exact ⟨x,u.p.near t,y,u.q.near s,z,u⟩
    exact ⟨x,u.p.near t,z,u.r.near (by omega),y,u.back⟩
  exact ⟨y,u.q.near (by omega),z,u.r.near (by omega),x,u.flip.back⟩

theorem Present.full (h : Present a b) (m : mass4 (massRow a b) = 66) :
    ∃ x ∈ Aster.tables, ∃ y ∈ Aster.tables, ∃ z ∈ Aster.tables, Row a b x y z := by
  obtain ⟨x,hx,y,hy,z,u⟩ := h.small (by omega)
  have := u.weight
  have := u.p.floor
  have := u.q.floor
  have := u.r.floor
  exact ⟨x,hx,y,hy,z,u.r.near (by omega),u⟩

end Ternary.Cedar
